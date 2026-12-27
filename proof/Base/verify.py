"""Offline verification of the PSR-68 source bundle. Python 3.10+, Lean 4.37.1."""
import argparse
import hashlib
import os
from pathlib import Path
import queue
import re
import subprocess
import sys
import threading
import time

ROOT = Path(__file__).resolve().parent
COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
GOALS = """PSR.Fixed.interior
PSR.Rim.exterior
PSR.perfect_sequential_rectangle
PSR.Placed.moving_shelf
PSR.Placed.WorkSite.throughout
PSR.Placed.WorkSite.measured
PSR.Placed.WorkSite.once
PSR.Placed.WorkSite.passes
PSR.RealCut.complete
PSR.perfect_sequential_rectangle_with_exchange
PSR.rectangle_via_exchange
PSR.rectangle_on_reals""".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUX = {"verify.py", "ReplayProof.lean", "check_rows.py", "cuts.txt", "order.txt", "About.md",
       "UPSTREAM-NOTICE", "UPSTREAM-LICENSE"}
NAME = re.compile(r"[A-Za-z][A-Za-z0-9]*")
BLOCK = re.compile(
    r"\b(?:axiom|axioms_declaration|admit|sorry|sorryAx|mkSorry|native_decide|unsafe|"
    r"partial|extern|implemented_by|run_tac|run_cmd|elab|compilerExtractClosed)\b|"
    r"#(?:eval|exit)\b|^set_option\s+(?:debug|warningAsError|pp\.proofs)", re.M)


def require(condition, why):
    if not condition:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pinned():
    manifest = (ROOT / "SHA256SUMS").read_bytes()
    hashes = {}
    for line in manifest.decode("ascii").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_.-]+)", line)
        require(match, "malformed checksum")
        digest, name = match.groups()
        require(name not in hashes and name not in (".", ".."), "duplicate checksum")
        hashes[name] = digest
    for name, digest in hashes.items():
        file = ROOT / name
        require(file.is_file() and not file.is_symlink() and file.resolve().parent == ROOT,
                "missing or redirected input " + name)
        require(sha(file.read_bytes()) == digest, "checksum mismatch " + name)
    order = (ROOT / "order.txt").read_text(encoding="ascii").splitlines()
    require(len(order) == len(set(order)) and order[-1:] == ["RealRectangle"], "order")
    require(all(NAME.fullmatch(m) for m in order), "module name")
    require(set(hashes) == AUX | {m + ".lean" for m in order}, "inventory")
    require({p.name for p in ROOT.glob("*.lean")} ==
            {"ReplayProof.lean"} | {m + ".lean" for m in order}, "extra Lean module")
    deps = {}
    for m in order:
        source = (ROOT / (m + ".lean")).read_text(encoding="utf-8")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
        require(not BLOCK.search(code), "unapproved directive in " + m)
        ds = [s.strip().removeprefix("import ").strip() for s in code.splitlines()
              if s.strip().startswith("import ")]
        require(ds and all(d == "Std" or d in deps for d in ds), "dependencies of " + m)
        deps[m] = set(ds) - {"Std"}
    seen = {"RealRectangle"}
    for m in reversed(order):
        require(m in seen, "module outside target graph " + m)
        seen.update(deps[m])
    return order, hashes, sha(manifest)


def execute(cmd, env, checkpoint, timeout, *, replay=False):
    """Read progress on both Windows and POSIX without suspending the monitor."""
    started = changed = time.monotonic()
    events = queue.Queue()
    output = []

    def capture(stream):
        try:
            for line in stream:
                events.put(line)
        except Exception as error:
            events.put(error)
        finally:
            events.put(None)

    with subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as child:
        worker = threading.Thread(target=capture, args=(child.stdout,), daemon=True)
        worker.start()
        try:
            eof = False
            while not eof or child.poll() is None:
                checkpoint()
                now = time.monotonic()
                if now - changed >= timeout or (replay and now - started >= 590):
                    raise TimeoutError("verification time limit for " + str(cmd[0]))
                if eof:
                    try:
                        child.wait(.4)
                    except subprocess.TimeoutExpired:
                        pass
                    continue
                try:
                    line = events.get(timeout=.4)
                except queue.Empty:
                    continue
                if line is None:
                    eof = True
                    continue
                if isinstance(line, Exception):
                    raise line
                if replay and line.startswith(b"Replay "):
                    changed = time.monotonic()
                value = line.decode("utf-8").replace("\r\n", "\n")
                print(value, end="", flush=True)
                output.append(value)
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
            worker.join()
    checkpoint()
    msg = "".join(output)
    require(child.returncode == 0, f"subprocess exit {child.returncode}")
    require(not re.search(r"\b(?:warning|error):|\bsorryAx\b", msg), "diagnostic")
    return msg


def run(lean=None, directory="objects", *, checkpoint=lambda: None,
        boundary=lambda phase: None, replay=True):
    boundary("inputs")
    order, hashes, anchor = pinned()
    print(f"Manifest {anchor} modules={len(order)}", flush=True)
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    execute([sys.executable, "-I", "-B", "-S", "-X", "utf8", "check_rows.py"],
            env, checkpoint, 120)
    if lean is None:
        print("Sources checked. No theorem compilation requested.")
        return
    lean = str(Path(lean).resolve(strict=True))
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", directory), "new directory name")
    dest = ROOT / directory
    dest.mkdir()
    require(dest.resolve().parent == ROOT, "redirected destination")
    env["LEAN_PATH"] = str(dest)
    env["TMPDIR"] = env["TMP"] = env["TEMP"] = str(dest)
    version = execute([lean, "--version"], env, checkpoint, 120)
    require("version 4.37.1," in version and COMMIT in version, "Lean release mismatch")
    cmd = [lean, "-j", "1", "-M", "2600", "-DwarningAsError=true"]
    outputs = {}
    reported = set()
    for m in order:
        boundary(m)
        source = m + ".lean"
        obj = dest / (m + ".olean")
        require(not obj.exists() and sha((ROOT / source).read_bytes()) == hashes[source], source)
        print("Checking", m, hashes[source], flush=True)
        msg = execute([*cmd, "-o", str(obj), source], env, checkpoint, 120)
        outputs[m] = sha(obj.read_bytes())
        print("Object", m, outputs[m], flush=True)
        for name, values in re.findall(r"^'([^'\n]+)' depends on axioms: \[([^\]]*)\]", msg, re.M):
            found = {v.strip() for v in values.split(",") if v.strip()}
            require(found <= ALLOWED, "nonstandard assumptions in " + name)
            reported.add(name)
        reported.update(re.findall(r"^'([^'\n]+)' does not depend on any axioms", msg, re.M))
    require(set(GOALS) <= reported, "missing public assumption checks " + str(set(GOALS)-reported))
    require({f.name for f in dest.glob("*.olean")} == {m+".olean" for m in order},
            "compiled object inventory")
    for m in order:
        require(sha((dest / (m + ".olean")).read_bytes()) == outputs[m], "object mismatch " + m)
    require(pinned() == (order, hashes, anchor), "modified sources")
    print(f"BuildOK modules={len(outputs)} distinctReports={len(reported)}", flush=True)
    if replay:
        boundary("replay")
        result = execute([*cmd, "--run", "ReplayProof.lean", str(dest),
                          *order, "targets", *GOALS], env, checkpoint, 120, replay=True)
        require(result.splitlines()[-1] == f"ReplayOK files={len(order)} goals={len(GOALS)}",
                "incomplete replay")
        require(re.findall(r"^KernelChecked (\w+) ", result, re.M) == order, "replay order")
        require(re.findall(r"^Closure (\S+) ", result, re.M) == GOALS, "target closures")
        require(pinned() == (order, hashes, anchor), "source changed during replay")
    print("Verified", anchor, "kernelReplay=" + str(replay), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    how = parser.add_mutually_exclusive_group(required=True)
    how.add_argument("--sources", action="store_true", help="metadata and table check only")
    how.add_argument("--lean", metavar="EXECUTABLE", help="path to a local Lean 4.37.1 binary")
    parser.add_argument("--out", default="objects", help="new local build directory")
    parser.add_argument("--compile-only", action="store_true", help="omit the additional kernel replay")
    args = parser.parse_args()
    if args.sources and args.compile_only:
        parser.error("choose one mode")
    run(args.lean, args.out, replay=not args.compile_only)
