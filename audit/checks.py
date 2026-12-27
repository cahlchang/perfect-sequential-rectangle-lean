"""Checks shared by the new driver and the offline inspection of its raw output."""

from collections import Counter
from hashlib import sha256
import json
import re

ORIGINAL = "PSR.rectangle_with_effective_transfers"
PRIZE = "Independent.prize"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
DENY = {"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"}
DIAGNOSTIC = re.compile(r"(?im)(?:^|\s)(?:warning|error|fatal|panic)(?:\[[^]]*\])?:|^::warning|\bsorryAx\b")


def ensure(value, message):
    if not value:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def diagnostic_free(text, name):
    hit = DIAGNOSTIC.search(text)
    if hit:
        raise ValueError(f"{name}: diagnostic at offset {hit.start()}")


def read_graph(path, target, modules, excluded):
    nodes = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        row = json.loads(line)
        n = row["name"]
        ensure(n and n not in nodes, f"duplicate graph node {n}")
        ensure(n not in DENY and n not in excluded, f"untrusted name {n}")
        ensure(row["unsafe"] is False and row["partial"] is False, f"nonlogical {n}")
        ensure(row["module"] in modules or row["module"] == "@stdlib", n)
        ensure(isinstance(row["axiom"], bool), n)
        ensure(len(row["refs"]) == len(set(row["refs"])), f"duplicate edge at {n}")
        nodes[n] = row
    seen, pending = set(), [target]
    while pending:
        n = pending.pop()
        if n not in seen:
            ensure(n in nodes, f"unresolved reference {n}")
            seen.add(n)
            pending.extend(nodes[n]["refs"])
    ensure(seen == set(nodes), "orphan nodes or wrong root")
    ensure(ORIGINAL in seen, "missing original theorem")
    axioms = {n for n in seen if nodes[n]["axiom"]}
    ensure(axioms == ALLOW, f"unexpected axioms: {sorted(axioms)}")
    ensure(all(nodes[n]["module"] == "@stdlib" for n in axioms), "local axiom")
    local = Counter(row["module"] for row in nodes.values() if row["module"] != "@stdlib")
    original_files = modules - {"Prize", "Targets"}
    ensure(nodes[ORIGINAL]["module"] == "Effective", "wrong defining module")
    if target == ORIGINAL:
        ensure(set(local) == original_files - {
            "Synthesis", "FinalRectangle", "FullTrace", "RealRectangle"}, "original module closure")
        ensure(sum(local.values()) == 5682, "changed source closure")
        ensure(not (set(local) - original_files), "original depends on an audit module")
    else:
        ensure(nodes[PRIZE]["module"] == "Prize" and "Targets" not in local, "wrong bridge")
        ensure(PRIZE in seen and ORIGINAL in seen, "bridge does not reach the source theorem")
    return {"target": target, "declarations": len(seen),
            "edges": sum(len(v["refs"]) for v in nodes.values()),
            "local": sum(local.values()), "modules": len(local),
            "by_module": dict(sorted(local.items())), "axioms": sorted(axioms),
            "graph_sha256": digest(path)}


def parse_columns(text, pattern, expected):
    rows = re.findall(pattern, text, re.M)
    ensure(len(rows) == len(expected) and [x[0] for x in rows] == expected,
           "missing, duplicated or unordered replay line")
    return {name: (int(a), int(b)) for name, a, b in rows}


def base_counts(rows, project):
    ensure(len(project) == 202 and "Effective" in project, "module inventory")
    base = sum(rows[n][0] for n in project if n != "Effective")
    added = rows["Effective"][0]
    ensure((base, added) == (7326, 37), f"changed kernel totals {base} / {added}")
    return {"base_logical": base, "extension_logical": added,
            "logical": base+added, "runtime": sum(rows[n][1] for n in project)}


def bundled(text, project):
    diagnostic_free(text, "bundle")
    names = re.findall(r"^Checking (\w+) [0-9a-f]{64}$", text, re.M)
    ensure(len(names) == 202 and set(names) == project, "bundled build inventory")
    for token in ["Verified 8103 rows (7833 regular, 270 terminal), 573816 children.",
                  "BuildOK modules=201 ", "ReplayOK files=201 goals=12",
                  "kernelReplay=False", "SeparateReplayVerified ", "ReplayOK files=1 goals=3",
                  "Verified extension "]:
        ensure(text.count(token) == 1, f"missing or repeated {token}")
    stages = ["BuildOK modules=201 ", "kernelReplay=False", "ReplayOK files=201 goals=12",
              "SeparateReplayVerified ", "Checking Effective ", "ReplayOK files=1 goals=3",
              "Verified extension "]
    positions = [text.index(marker) for marker in stages]
    ensure(positions == sorted(positions), "missing or misordered verification stage")
    duration = re.findall(r"^SeparateReplayVerified [a-f0-9]{64} exit=0 elapsed_s=([\d.]+)$", text, re.M)
    ensure(len(duration) == 1 and 0 < float(duration[0]) < 1200, "invalid replay duration")
    ensure(text.rstrip().splitlines()[-1].startswith("Verified extension "), "incomplete driver")
    ensure(re.findall(r"^Replay (\w+)$", text, re.M) == names, "replay order")
    checks = parse_columns(text, r"^KernelChecked (\w+) declarations=(\d+) skipped=(\d+)$", names)
    closures = re.findall(r"^Closure (\S+) local=(\d+) modules=(\d+) axioms=\[([^]]*)\]$", text, re.M)
    ensure(len(closures) == len({c[0] for c in closures}) == 15, "closure count")
    for n, _, _, ax in closures:
        ensure({a.strip() for a in ax.split(",") if a.strip()} <= ALLOW, n)
    final = [x for x in closures if x[0] == ORIGINAL]
    ensure(len(final) == 1 and {v.strip() for v in final[0][3].split(",")} == ALLOW, "final axioms")
    ensure(re.search(r"^'" + re.escape(ORIGINAL) + r"' depends on axioms: \[", text, re.M), "missing axiom output")
    counts = base_counts(checks, project)
    ensure(text.count("\nNonlogical ") == counts["runtime"], "runtime accounting")
    return {**counts, "order": names, "closures": len(closures),
            "extension_closure_local": int(final[0][1]), "axioms": sorted(ALLOW)}



def verify_outputs(text, expected, mode):
    diagnostic_free(text, mode)
    rows = parse_columns(text, r"^Replayed (\w+) logical=(\d+) runtime=(\d+)$", expected)
    count = sum(a for a, _ in rows.values())
    runtime = sum(b for _, b in rows.values())
    pending = re.findall(r"^Excluded (\w+) (\S+) unsafe=(true|false) partial=(true|false)$", text, re.M)
    excluded = {n for _, n, _, _ in pending}
    ensure(len(pending) == len(excluded) == runtime, "inconsistent exclusions")
    check = Counter(unit for unit, _, _, _ in pending)
    ensure(all(unit in rows and "true" in (x, y) for unit, _, x, y in pending), "exclusion records")
    ensure(all(check[unit] == n for unit, (_, n) in rows.items()), "exclusion owner")
    end = f"ReplayComplete units={len(expected)} logical={count} runtime={runtime}"
    ensure(text.count("ReplayComplete ") == 1 and text.strip().endswith(end), f"missing {end}")
    return rows, excluded


def independent(text, target_text, order, log):
    rows, excluded = verify_outputs(text, order, "proof")
    ensure(order[-2:] == ["Prize", "Targets"], "wrong additional modules")
    core = set(order[:-2])
    counts = base_counts(rows, core)
    ensure(counts["runtime"] == len(excluded) == 64, "runtime inventory")
    ensure(text.count("Signature checked by expression equality.") == 1, "unchecked type")
    targets = re.findall(r"^'([^'\n]+)' depends on axioms: \[([^]]*)\]", target_text, re.M)
    ensure([n for n, _ in targets] == [ORIGINAL, PRIZE, "PSR.auditSignature"], "type reports")
    for goal, keys in targets:
        ensure({k.strip() for k in keys.split(",")} == ALLOW, goal)
    ensure(all(re.search(r"^" + re.escape(n) + r"\s*:", target_text, re.M)
               for n in (ORIGINAL, PRIZE)), "missing printed type")
    graphs = []
    for target, fname in [(ORIGINAL, "original.jsonl"), (PRIZE, "prize.jsonl")]:
        data = read_graph(log / fname, target, set(order), excluded)
        expect = (f"Reach {target} all={data['declarations']} project={data['local']} "
                  f"modules={data['modules']} edges={data['edges']} axioms=" + ",".join(data["axioms"]))
        ensure(text.splitlines().count(expect) == 1, f"graph/replay disagreement for {target}")
        graphs.append(data)
    # A proof of the independent formulation must contain the original subgraph intact.
    original = set((log / "original.jsonl").read_bytes().splitlines())
    derived = set((log / "prize.jsonl").read_bytes().splitlines())
    ensure(original < derived, "different dependency records in the derived theorem")
    return {**counts, "order": order, "closures": graphs,
            "additional_logical": {name: rows[name][0] for name in ["Prize", "Targets"]},
            "axioms": sorted(ALLOW)}
