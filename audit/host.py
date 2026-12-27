"""Build both lanes from pinned sources, never an ambient Lean environment."""

from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from checks import (bundled, diagnostic_free, digest, ensure, independent, verify_outputs)

TAG = "6be762c4573d467cf3159beda61a8e74cc269a36"
ZIP = ROOT / "archive" / "PSR-68-complete.zip"
INPUT = "231fb367ecdf189b0c70f530e11f17636fe93a32329ef1a67afe955a4c3329d9"
TOOLS = {"ReplayProof", "ReplayExtra"}
PROJECT = ROOT / "proof"
LIMITS = ["-j", "1", "-M", "5300", "-DwarningAsError=true"]


def utc():
    return datetime.now(timezone.utc).isoformat()


def save(path, data):
    with path.open("x", encoding="utf-8") as out:
        json.dump(data, out, ensure_ascii=False, sort_keys=True, indent=2)
        out.write("\n")


def archive(destination=None):
    ensure(digest(ZIP) == INPUT, "incorrect ZIP")
    names = {p.relative_to(PROJECT).as_posix() for p in PROJECT.rglob("*") if p.is_file()}
    ensure(len(names) == 215, "checked-out inventory")
    result = {}
    if destination:
        destination.mkdir()
    with ZipFile(ZIP) as z:
        ensure(len(z.namelist()) == len(names) and set(z.namelist()) == names,
               "extra, missing or repeated archive entry")
        for name in sorted(names):
            path = PROJECT / name
            ensure(not path.is_symlink() and path.resolve() == path, f"redirected {name}")
            ensure(not PurePosixPath(name).is_absolute() and ".." not in PurePosixPath(name).parts
                   and "\\" not in name, f"unsafe path {name}")
            ensure(path.suffix not in {".olean", ".ilean", ".ir", ".so", ".dll", ".pyc"}, name)
            data = z.read(name)
            ensure(path.read_bytes() == data, f"ZIP differs at {name}")
            result[name] = sha256(data).hexdigest()
            if destination:
                dest = destination / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as out:
                    out.write(data)
    ensure(sum(n.endswith(".lean") for n in result) == 204, "Lean census")
    return result


def sources():
    paths = sorted(PROJECT.rglob("*.lean"))
    files = {p.stem: p for p in paths}
    ensure(len(files) == len(paths) == 204 and TOOLS < files.keys(), "ambiguous module")
    ensure(all(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", n) for n in files), "module name")
    return files


def topology(files):
    # Only proof modules, one import per line. No order file or bundled scripts.
    deps = {}
    for name, path in files.items():
        code = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(encoding="utf-8"), flags=re.S)
        imports = [s.strip() for s in code.splitlines() if s.strip().startswith("import")]
        ensure(imports and all(re.fullmatch(r"import\s+\w+", s) for s in imports), name)
        items = [s.split()[1] for s in imports]
        ensure(set(items) <= set(files) | {"Std"} and len(set(items)) == len(items), name)
        deps[name] = set(items) - {"Std"}
        blocked = re.search(r"\b(?:axiom|axioms_declaration|admit|sorry|sorryAx|mkSorry|unsafe|"
                            r"partial|extern|implemented_by|run_tac|run_cmd|native_decide|"
                            r"ofReduceBool|ofReduceNat|trustCompiler|compilerExtractClosed|elab)\b|"
                            r"#(?:eval|exit)\b|^set_option\s+(?:debug|warningAsError)", code, re.M)
        ensure(not blocked, f"unexpected directive in {name}")
    order = []
    while len(order) < len(files):
        ready = [name for name in set(files) - set(order) if deps[name] <= set(order)]
        ensure(ready, "cyclic imports")
        order.append(max(ready))
    return order, {name: sorted(deps[name]) for name in order}


class Run:
    def __init__(self, work, lean):
        self.log = work / "logs"
        self.tmp = work / "fresh"
        self.lean = lean
        self.env = {"PATH": f"{lean.parent}:/usr/bin:/bin", "HOME": str(work / "home"),
                    "TMPDIR": str(self.tmp), "LC_ALL": "C.UTF-8", "LANG": "C.UTF-8",
                    "LEAN_NUM_THREADS": "1", "CUDA_VISIBLE_DEVICES": "-1",
                    "PYTHONDONTWRITEBYTECODE": "1"}
        self.output = self.tmp / "output"
        self.output.mkdir()
        self.built = {}

    def command(self, label, cmd, *, limit=120, cwd=None, local=False):
        env = dict(self.env)
        if local:
            env["LEAN_PATH"] = str(self.output)
        argv = [str(x) for x in cmd]
        here = cwd or self.tmp
        logfile = self.log / (label + ".log")
        record = {"argv": argv, "cwd": str(here), "start": utc(), "id": label,
                  "timeout_s": limit, "LEAN_PATH": env.get("LEAN_PATH"), "exit": None}
        start = time.monotonic()
        try:
            with logfile.open("xb") as out:
                proc = subprocess.run(argv, cwd=here, env=env, stdin=subprocess.DEVNULL,
                                      stdout=out, stderr=subprocess.STDOUT, timeout=limit)
            record["exit"] = proc.returncode
        except subprocess.TimeoutExpired:
            record["timeout"] = True
            raise
        finally:
            record.update(end=utc(), elapsed_s=round(time.monotonic()-start, 3),
                          log_sha256=digest(logfile))
            with (self.log / "commands.jsonl").open("a", encoding="utf-8") as f:
                print(json.dumps(record, sort_keys=True), file=f)
        text = logfile.read_text(encoding="utf-8")
        if record["exit"] != 0:
            print(f"Command {label} returned {record['exit']}. See {logfile.name}", flush=True)
            raise RuntimeError(label)
        diagnostic_free(text, label)
        return text

    def compile(self, src):
        name = src.stem
        dest = self.output / (name + ".olean")
        ensure(name not in self.built and not dest.exists(), f"pre-existing object {name}")
        code = digest(src)
        text = self.command("compile-" + name,
                            [self.lean, *LIMITS, "--root=" + str(src.parent), "-o", dest, src],
                            local=True)
        ensure(dest.is_file() and dest.stat().st_size and digest(src) == code, name)
        self.built[name] = {"source": code, "object": digest(dest)}
        print("Built", name, code, self.built[name]["object"], flush=True)
        return text

    def confirm(self, names):
        ensure(set(self.built) == names == {p.stem for p in self.output.glob("*.olean")},
               "missing or extra objects")
        for name in names:
            ensure(digest(self.output / (name + ".olean")) == self.built[name]["object"], name)
        save(self.log / "objects.json", self.built)



def same_build(text, files, exclude):
    entries = re.findall(r"^Checking (\w+) ([a-f0-9]{64})$", text, re.M)
    ensure(dict(entries) == {name: digest(p) for name, p in files.items() if name not in exclude},
           "compiled source hash mismatch")


def bundle_lane(run, files, dest):
    print("Starting bundled checks on fresh ZIP contents", flush=True)
    receipt = run.log / "limits.jsonl"
    ensure(not receipt.exists(), "unexpected command trace")
    run.env["PSR_RECEIPT"] = str(receipt)
    text = run.command("bundled", [sys.executable, "-I", "-B", "-S", "-W", "error",
                                   "-X", "utf8", HERE / "stages.py", run.lean],
                       cwd=dest, limit=2250)
    project = set(files) - TOOLS
    same_build(text, files, TOOLS)
    details = bundled(text, project)
    calls = [json.loads(line) for line in receipt.read_text(encoding="utf-8").splitlines()]
    ensure(len(calls) == 205 and calls[0]["input"] == ["--version"], "Lean call count")
    compiles, replays = [], []
    binary_hash = digest(run.lean)
    for call in calls:
        ensure(call["sha256"] == binary_hash and call["lean"] == str(run.lean), "wrong binary")
        args = call["input"]
        if args == ["--version"]:
            ensure(call["args"] == args, "version invocation")
            continue
        ensure(args[:5] == ["-j", "1", "-M", "2600", "-DwarningAsError=true"], "input options")
        ensure(call["args"] == [*args[:3], "5300", *args[4:]], "unexpected option change")
        if "--run" in args:
            replays.append(Path(args[args.index("--run") + 1]).name)
        else:
            compiles.append(Path(args[-1]).stem)
    ensure(compiles == details["order"], "compiled inputs")
    ensure(replays == ["ReplayProof.lean", "ReplayExtra.lean"], "wrong replay files")
    objects = dict(re.findall(r"^Object (\w+) ([a-f0-9]{64})$", text, re.M))
    ensure(set(objects) == project, "bundled object inventory")
    for name, value in objects.items():
        folder = dest / "extra-objects" if name == "Effective" else dest / "Base" / "objects"
        ensure(digest(folder / (name + ".olean")) == value, f"changed bundle object {name}")
    for name in sorted(TOOLS):
        run.compile(dest / files[name].relative_to(PROJECT))
    run.confirm(TOOLS)
    ensure(all(digest(dest / p.relative_to(PROJECT)) == digest(p) for p in files.values()),
           "bundled source changed")
    return details


def independent_lane(run, files):
    sources = {name: path for name, path in files.items() if name not in TOOLS}
    sources.update({name: HERE / (name + ".lean") for name in ["Prize", "Targets"]})
    order, edges = topology(sources)
    save(run.log / "imports.json", edges)
    print("Independent import order:", *order, flush=True)
    for unit in order:
        printed = run.compile(sources[unit])
        if unit == "Targets":
            target_text = printed
    checker = HERE / "KernelAudit.lean"
    tool_files = [files[name] for name in sorted(TOOLS)] + [checker]
    for src in tool_files:
        run.compile(src)
    # Do not put any project olean on the search path of the checker process.
    cmd = [run.lean, *LIMITS, "--root=" + str(HERE), "--run", checker]
    drivers = {}
    for src in tool_files:
        name = src.stem
        text = run.command("tool-" + name,
                           [*cmd, "driver", run.output, run.log, name])
        rows, excluded = verify_outputs(text, [name], name)
        ensure(not excluded, "unexpected driver exclusion")
        drivers[name] = rows[name][0]
    print("Starting kernel replay of proof and corollary", flush=True)
    text = run.command("replay", [*cmd, "proof", run.output, run.log, *order], limit=850)
    details = independent(text, target_text, order, run.log)
    run.confirm(set(files) | {"KernelAudit", "Prize", "Targets"})
    return {**details, "driver_logical": drivers}


def main(lane, work, lean):
    ensure(lane in ("bundle", "independent"), "unknown lane")
    ensure(sys.platform == "linux", "wrong operating system")
    binary = "bin/lean"
    ensure(work.is_absolute() and lean.resolve() == (work / "toolchain" / binary).resolve(strict=True),
           "unexpected compiler path")
    for name in ("fresh", "home"):
        ensure(not any((work / name).iterdir()), f"unclean {name}")
    start = utc()
    run = Run(work, lean)
    ver = run.command("version", [lean, "--version"]).strip()
    print(ver, flush=True)
    platform = "x86_64-unknown-linux-gnu"
    ensure("version 4.37.1," in ver and TAG in ver and platform in ver and "Release" in ver, ver)
    executable = "d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490"
    ensure(digest(lean) == executable, "compiler digest")
    dest = run.tmp / "bundle" if lane == "bundle" else None
    entries = archive(dest)
    save(run.log / "sources.json", entries)
    files = sources()
    ensure(digest(files["Effective"]) == "11982936fa37ff9b74f128d976b4ebcfa895f97178b8562899c7850aab09afbc",
           "final source mismatch")
    details = bundle_lane(run, files, dest) if dest else independent_lane(run, files)
    ensure(archive() == entries, "inputs changed")
    report = {
        "lane": lane, "version": ver, "lean_sha256": digest(lean), "source_zip": INPUT,
        "start": start, "end": utc(), "archive_files": len(entries), "lean_sources": len(files),
        "manifest_sha256": digest(ROOT / "SHA256SUMS"), "python": sys.version,
        "host": {k: os.environ[k] for k in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
                 "RUNNER_NAME", "RUNNER_OS", "RUNNER_ARCH", "ImageOS", "ImageVersion")},
        "details": details, "status": "checked",
    }
    save(run.log / "report.json", report)
    print(f"Checked {lane}: {len(files)} sources, {details['logical']} logical declarations,"
          f" {details['runtime']} excluded runtime declarations. See raw logs.", flush=True)


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]))
