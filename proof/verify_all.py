"""Check the rectangle theorem and the exact characterization of active orders."""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT / "Base"
BASE_SUM = "6d217bc3b0c9f24d529a5e53fde250a1ed5b07372352e27cf401fc74fb78772e"
BASE_DRIVER = "77541d57aca4f5243277d8e4267c9eefcc1a6bf0b317a7314e279d36ed65eb3a"
GOALS = ["PSR.Placed.WorkSite.effective", "PSR.Placed.with_effective_transfers",
         "PSR.rectangle_with_effective_transfers"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def ensure(condition, label):
    if not condition:
        raise ValueError(label)


def inputs():
    ensure(BASE.is_dir() and BASE.resolve().parent == ROOT, "base directory")
    ensure(sha(BASE / "SHA256SUMS") == BASE_SUM, "base manifest")
    ensure(sha(BASE / "verify.py") == BASE_DRIVER, "base verifier")
    extra = ROOT / "SHA256SUMS"
    names = set()
    for line in extra.read_text(encoding="ascii").splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  ([a-zA-Z0-9_.-]+)", line)
        ensure(match is not None, "entry")
        expected, name = match.groups()
        path = ROOT / name
        ensure(path.is_file() and not path.is_symlink() and path.resolve().parent == ROOT,
               "unexpected path")
        ensure(sha(path) == expected and name not in names, name)
        names.add(name)
    ensure(names == {"Effective.lean", "ReplayExtra.lean", "verify_all.py", "Readme.md"},
           "extension inventory")
    ensure({p.name for p in ROOT.glob("*.lean")} == {"Effective.lean", "ReplayExtra.lean"},
           "extra modules")
    return sha(extra)


def load_base():
    inputs()
    spec = importlib.util.spec_from_file_location("base_check", BASE / "verify.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    return driver


def extra(driver, lean, objects, *, checkpoint=lambda: None):
    stamp = inputs()
    order, _, identity = driver.pinned()
    ensure(identity == BASE_SUM, "base changed")
    objects = Path(objects).resolve(strict=True)
    ensure({p.stem for p in objects.glob("*.olean")} == set(order), "object set")
    source = ROOT / "Effective.lean"
    code = re.sub(r"/-.*?-/|--[^\n]*", "", source.read_text(encoding="utf8"), flags=re.S)
    ensure(not driver.BLOCK.search(code), "forbidden directive")
    ensure(re.findall(r"^import\s+(\w+)$", code, re.M) == ["RealRectangle"], "imports")
    dest = ROOT / "extra-objects"
    dest.mkdir()
    env = os.environ.copy()
    env.update(LEAN_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="-1", LEAN_PATH=str(objects),
               TMPDIR=str(dest), TEMP=str(dest), TMP=str(dest))
    cmd = [str(Path(lean).resolve(strict=True)), "-j", "1", "-M", "2600",
           "-DwarningAsError=true", "--root=" + str(ROOT)]
    obj = dest / "Effective.olean"
    print("Checking Effective", sha(source), flush=True)
    msg = driver.execute([*cmd, "-o", str(obj), str(source)], env, checkpoint, 120)
    prints = re.findall(r"^'([^'\n]+)' depends on axioms: \[([^\]]*)\]", msg, re.M)
    ensure([name for name, _ in prints] == GOALS, "theorem reports")
    for name, axes in prints:
        ensure({v.strip() for v in axes.split(",")} <= driver.ALLOWED, name)
    frozen = sha(obj)
    print("Object Effective", frozen, flush=True)
    result = driver.execute([*cmd, "--run", str(ROOT / "ReplayExtra.lean"),
                             str(dest), "Effective", "targets", *GOALS], env, checkpoint, 120)
    ensure(result.splitlines()[-1] == f"ReplayOK files=1 goals={len(GOALS)}", "extra replay")
    ensure(re.findall(r"^Closure (\S+) ", result, re.M) == GOALS, "closure checks")
    ensure(stamp == inputs() and frozen == sha(obj), "extra changed")
    print("Verified extension", stamp, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    what = parser.add_mutually_exclusive_group(required=True)
    what.add_argument("--lean", metavar="EXECUTABLE", help="Lean 4.37.1")
    what.add_argument("--sources", action="store_true", help="check files only")
    args = parser.parse_args()
    driver = load_base()
    print("Extension manifest", inputs(), flush=True)
    if args.sources:
        driver.run()
    else:
        lean = Path(args.lean).resolve(strict=True)
        driver.run(lean)
        extra(driver, lean, BASE / "objects")


if __name__ == "__main__":
    main()
