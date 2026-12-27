"""Use the published compile-only mode and run the original replay as its own stage."""
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import queue
import re
import subprocess
import sys
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checks import diagnostic_free, digest, ensure


def monitored(cmd, cwd, env, idle=120, limit=1200):
    start = changed = time.monotonic()
    events = queue.Queue()
    lines = []

    def capture(stream):
        try:
            for raw in stream:
                events.put(raw.decode("utf-8").replace("\r\n", "\n"))
        except Exception as exc:
            events.put(exc)
        finally:
            events.put(None)

    with subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
        reader = threading.Thread(target=capture, args=(child.stdout,), daemon=True)
        reader.start()
        try:
            while True:
                remaining = min(start + limit, changed + idle) - time.monotonic()
                if remaining <= 0:
                    raise TimeoutError("kernel replay exceeded its deadline")
                try:
                    line = events.get(timeout=remaining)
                except queue.Empty as exc:
                    raise TimeoutError("no progress before the replay deadline") from exc
                if line is None:
                    break
                if isinstance(line, Exception):
                    raise line
                if line.startswith("Replay "):
                    changed = time.monotonic()
                lines.append(line)
                print(line, end="", flush=True)
            remaining = min(start + limit, changed + idle) - time.monotonic()
            code = child.wait(timeout=max(0, remaining))
            elapsed = time.monotonic() - start
            ensure(code == 0, f"replay exit {code}")
            ensure(elapsed < limit and time.monotonic() - changed < idle, "late completion")
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
            reader.join()
    result = "".join(lines)
    diagnostic_free(result, "separate replay")
    return result, elapsed


def main(lean):
    root = Path.cwd()
    os.environ["PSR_COMPILER"] = str(lean)
    lean = Path(__file__).resolve().with_name("limits.py")
    ensure(lean.is_file() and os.access(lean, os.X_OK), "missing limit launcher")
    spec = spec_from_file_location("extension_check", root / "verify_all.py")
    ext = module_from_spec(spec)
    spec.loader.exec_module(ext)
    driver = ext.load_base()
    extension = ext.inputs()
    order, hashes, anchor = driver.pinned()
    ensure(anchor == ext.BASE_SUM and len(order) == 201 and len(driver.GOALS) == 12, "input manifest")
    objects = ext.BASE / "objects"
    ensure(not objects.exists(), "pre-existing objects")
    print("Stage 1: bundled compilation only. Kernel replay follows in stage 2.", flush=True)
    print("Extension manifest", extension, flush=True)
    driver.run(lean, replay=False)
    inventory = {unit: digest(objects / (unit + ".olean")) for unit in order}

    print("Stage 2: original ReplayProof.lean, 120 s per progress update, 1200 s total.", flush=True)
    env = os.environ.copy()
    env.update(LEAN_PATH=str(objects), LEAN_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="-1",
               TMPDIR=str(objects), TEMP=str(objects), TMP=str(objects))
    cmd = [str(lean), "-j", "1", "-M", "2600", "-DwarningAsError=true",
           "--run", "ReplayProof.lean", str(objects), *order, "targets", *driver.GOALS]
    print("Kernel command", json.dumps(cmd), flush=True)
    result, elapsed = monitored(cmd, ext.BASE, env)
    ensure(result.splitlines()[-1] == f"ReplayOK files={len(order)} goals={len(driver.GOALS)}",
           "incomplete replay")
    ensure(re.findall(r"^KernelChecked (\w+) ", result, re.M) == order, "replay order")
    ensure(re.findall(r"^Closure (\S+) ", result, re.M) == driver.GOALS, "target closures")
    ensure(driver.pinned() == (order, hashes, anchor), "source changed during replay")
    ensure(inventory == {unit: digest(objects / (unit + ".olean")) for unit in order},
           "object changed during replay")
    print("SeparateReplayVerified", anchor, f"exit=0 elapsed_s={elapsed:.3f}", flush=True)

    print("Stage 3: bundled extension and original ReplayExtra.lean.", flush=True)
    ensure(ext.inputs() == extension, "changed extension")
    ext.extra(driver, lean, objects)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
