# Reference results for PSR-68 r1

The reference check on 27 December 2026 used two new GitHub-hosted Ubuntu 24.04 runners and the official Lean 4.37.1 distribution. These results concern the identified proof inputs. The workflow in this repository can generate fresh logs under its own run ID. The original jobs used a different repository wrapper.

| Reference input | SHA-256 |
| --- | --- |
| [Proof archive](archive/PSR-68-complete.zip) | `231fb367ecdf189b0c70f530e11f17636fe93a32329ef1a67afe955a4c3329d9` |
| [Main source](proof/Effective.lean) | `11982936fa37ff9b74f128d976b4ebcfa895f97178b8562899c7850aab09afbc` |
| Official Lean 4.37.1 Linux x86-64 archive | `dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1` |

## Scope and counts

The proof archive has 215 files. Its 204 Lean sources consist of 202 mathematical modules and two verification programs. The two builds agreed on the SHA-256 of every one of the 204 common compiled objects.

| Quantity | Reference value |
| --- | ---: |
| Logical declarations in 201 base modules | 7,326 |
| Additional logical declarations in Effective | 37 |
| Total in the mathematical modules | 7,363 |
| Additional declarations in Prize and Targets | 72 + 1 |
| Total in the independent mathematical replay | 7,436 |
| Excluded compiler-generated runtime helpers in the proof | 64 |
| Transitive declarations including the original theorem | 9,899 |
| Transitive declarations including the geometric restatement | 9,936 |

The last two counts include standard-library declarations and overlap. Neither closure reaches an excluded helper. The only axioms in either closure are `propext`, `Classical.choice` and `Quot.sound`. No admitted proof, custom axiom or unchecked native evaluation occurs in the dependency closures. The verification programs are checked separately. The two paths share the same official kernel and standard library.

## Inspect a new run

1. Check the run's commit, job conclusions and diagnostic output. Inspect `report.json` in both artifacts. Check that `source_zip` matches the digest above and both reports identify the same commit.
2. The bundled path records every invocation in `limits.jsonl`. Its [launcher](audit/limits.py) changes only the original per-process limit from 2,600 to 5,300 MB. The [staged driver](audit/stages.py) separates the base replay from compilation.
3. The independent path records `imports.json`, `compile-Targets.log`, `replay.log`, `original.jsonl` and `prize.jsonl`. The type is compared as a Lean expression. The two graphs are checked for complete reachability and the allowed axioms.
4. To compare object digests by module, the bundled path records 202 lines beginning with `Object` in `bundled.log` and two tools in `objects.json`. The independent `objects.json` contains these same names and three more, `Prize`, `Targets` and `KernelAudit`.

A source check, a single successful job or a partial log is insufficient to reproduce the complete audit.
