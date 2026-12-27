"""Check the release files, original proof archive and finite calculations. No Lean build."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
ZIP = "archive/PSR-68-complete.zip"
ARCHIVE_DIGEST = "231fb367ecdf189b0c70f530e11f17636fe93a32329ef1a67afe955a4c3329d9"


def require(test, reason):
    if not test:
        raise ValueError(reason)


def inventory():
    expected = {}
    manifest = ROOT / "SHA256SUMS"
    require(manifest.is_file() and not manifest.is_symlink(), "missing release manifest")
    for line in manifest.read_text(encoding="ascii").splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  ([a-zA-Z0-9._/-]+)", line)
        require(match, "invalid manifest row")
        digest, name = match.groups()
        require(not set(name.split("/")) & {"", ".", "..", ".git"}, name)
        require(name not in expected and name != "SHA256SUMS", name)
        expected[name] = digest
    observed = set()
    for first in ROOT.iterdir():
        if first.name in {".git", "SHA256SUMS"}:
            continue
        for path in (first, *first.rglob("*")):
            require(not path.is_symlink(), "unexpected symlink")
            if not path.is_dir():
                observed.add(path.relative_to(ROOT).as_posix())
    require(observed == expected.keys(), f"unexpected file set: {sorted(observed ^ expected.keys())}")
    require(expected.get(ZIP) == ARCHIVE_DIGEST, "wrong proof archive")
    for name, digest in expected.items():
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT) and path.is_file(), name)
        require(sha256(path.read_bytes()).hexdigest() == digest, "digest mismatch: " + name)
    return expected


def check_zip(files):
    proof = {f[6:] for f in files if f.startswith("proof/")}
    require(len(proof) == 215 and sum(f.endswith(".lean") for f in proof) == 204,
            "wrong proof inventory")
    with ZipFile(ROOT / ZIP) as z:
        require(len(z.namelist()) == 215 and set(z.namelist()) == proof, "invalid ZIP inventory")
        for name in sorted(proof):
            require(z.read(name) == (ROOT / "proof" / name).read_bytes(), "ZIP mismatch: " + name)
    print("215 proof files match the archive, including 204 Lean sources.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--integrity-only", action="store_true", help="skip numerical checks")
    args = parser.parse_args()
    files = inventory()
    check_zip(files)
    if not args.integrity_only:
        python = [sys.executable, "-I", "-B", "-S", "-W", "error", "-X", "utf8"]
        for script, argument in [("checks/verify_tables.py", "paper/main.tex"),
                                 ("proof/verify_all.py", "--sources")]:
            subprocess.run([*python, script, argument], cwd=ROOT, check=True, timeout=180)
        require(files == inventory(), "release files changed during checks")
    print("Release integrity checked. Lean has not been run.")


if __name__ == "__main__":
    main()
