# A perfect sequential rectangle with one square of each side from 1 to $n$

**Nao Morikawa** · [ORCID 0009-0003-4047-4366](https://orcid.org/0009-0003-4047-4366)

[Hexagon preprint 2612.09192v1](https://hexagonmath.org/2612.09192v1) · [Paper (PDF)](https://hexagonmath.org/pdf/2612.09192v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.09192v1) · [Citation metadata](CITATION.cff)

[![Lean verification on main](https://github.com/cahlchang/perfect-sequential-rectangle-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/cahlchang/perfect-sequential-rectangle-lean/actions/workflows/lean.yml)

One axis-parallel rectangle can be tiled with exactly one square of each integer side length from 1 through $n$. For a concrete example take

$$
m=2^{1{,}000{,}000},\quad n=3m^2,\quad W=m(n+1),\quad H=m(2n+1)/2.
$$

The theorem gives a single assignment of integer lower-left corners. All the squares fit, their interiors are pairwise disjoint, and their union is the entire closed rectangle. This example does not determine the least possible $n$ or settle the cases 47 and 48.

[Local PDF](paper/PSR-68-English.pdf) · [TeX source](paper/main.tex) · [Main theorem](proof/Effective.lean#L219-L251) · [Geometric restatement](audit/Prize.lean#L83-L111) · [Proof archive](archive/PSR-68-complete.zip)

Please cite the Hexagon preprint for the construction. To identify the exact Lean sources used in the [public verification run](https://github.com/cahlchang/perfect-sequential-rectangle-lean/actions/runs/52088374752), cite [release v1.0.0](https://github.com/cahlchang/perfect-sequential-rectangle-lean/releases/tag/v1.0.0) as well.

## What to check

- The starting point is [Pegg's question](https://www.mathpuzzle.com/prizes.html) and the [description with sizes 1 through n](https://www.mathpuzzle.com/17Dec06.html). Sections 1 and 2 of the paper state the example and outline how the construction allocates the gaps.
- In Lean, `PSR.rectangle_with_effective_transfers` quantifies the dimensions and one pair of coordinate functions before stating the conditions. It also accounts for the areas exchanged between groups of pieces.
- [Independent.prize](audit/Prize.lean) defines the geometric conditions separately and derives them from the theorem. It is a corollary of the same proof. [Targets.lean](audit/Targets.lean) states the exact expected type. [KernelAudit.lean](audit/KernelAudit.lean) checks the type and traverses the dependencies.
- The formal result concerns existence. It does not identify every coordinate with the tie-breaking choices of Section 17.1 or establish the alternative coordinate formulas of Section 18.

## Check the files and the finite calculations

From a clean checkout, use Python 3.10 or later. No third-party Python packages are required. Run this before writing any build products into the checkout.

```sh
python3 -I -B -S -X utf8 verify.py
```

This checks the [release manifest](SHA256SUMS), compares all 215 entries of the proof archive to the unpacked originals, reconstructs the 24 small dissections and the 8,103 accepted cuts from the paper, and checks the proof's input tables. It does not run Lean.

## Rebuild with Lean 4.37.1

**Recommended for a full replay.** Run [Verify the rectangle proof](.github/workflows/lean.yml) from the Actions tab on `main` in a GitHub repository under your control. Both jobs must succeed. The workflow is manual and uses two fresh Ubuntu 24.04 runners. It checks the SHA-256 of the [official Lean release](https://github.com/leanprover/lean4/releases/tag/v4.37.1), then builds without a project cache.

| Job | Inputs and checks |
| --- | --- |
| `bundle` | Extract the archive. Use the bundled build order. Run the base kernel replay separately, then check the extension. Require 201 base modules followed by one extension. |
| `independent` | Determine the order from imports. Build the sources, the restatement, the type check and the verification programs. Replay logical declarations from the standard environment and check both dependency graphs. |

Each job saves its report, hashes and diagnostic logs as an artifact for seven days. In the bundled log, `kernelReplay=False` describes only the initial compilation stage. The subsequent `SeparateReplayVerified` and `Verified extension` records are both required. A warning from Lean, failed check, missing result or timeout fails the job.

**Local alternative for the original theorem.** Extract [the proof ZIP](archive/PSR-68-complete.zip) into an empty folder. In the folder containing `verify_all.py`, run the following with the actual absolute path to the Lean executable.

```sh
python3 -I -B -S -X utf8 verify_all.py --lean /absolute/path/to/lean
```

This original command has tighter time and memory limits and does not build the separate restatement. The hosted procedure uses a 5,300 MB Lean limit and allows 1,200 seconds for the base replay. See [the original instructions](proof/Readme.md) and [the reference results](VERIFICATION.md).

## Reproduce the article

Copy [main.tex](paper/main.tex) to an empty directory and run the following twice there. The tables and references are included in the source.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

See [licensing and data credits](LICENSE.md) for the distinct terms for text, proof software and third-party material.
