# One rectangle tiled by squares of sides 1 through n

This package gives a Lean proof of existence for a single finite example. Write

$$
m=2^{1\,000\,000},\qquad n=3m^2,\qquad W=m(n+1),\qquad 2H=m(2n+1).
$$

One integer lower-left corner is chosen for each side length from 1 through $n$. The closed squares fill the closed $W$ by $H$ rectangle. Distinct squares have disjoint interiors. The rectangle has $0<H<W$ and $6WH=n(n+1)(2n+1)$.

## What to inspect

1. [RealRectangle.lean](RealRectangle.lean) states `PSR.rectangle_on_reals` directly with inequalities, integer endpoint maps and the matching exchange record. [Continuum.lean](Continuum.lean) defines the real line by nonempty proper lower sets of rational numbers with no greatest member. It supplies its order, least upper bounds and the order embedding of the integers. Only order is needed to test membership in these intervals.
2. [FullTrace.lean](FullTrace.lean) gives `PSR.perfect_sequential_rectangle_with_exchange`. Its coordinate function is chosen before the quantifier over ordered lines and points. The same function gives the transfer record and the final tiling. [Boundary.lean](Boundary.lean) explains why a unit-cell certificate covers the entire closed rectangle, including its top and right edges.
3. [EndToEnd.lean](EndToEnd.lean) defines `ExchangeTrace`. [Refinement.lean](Refinement.lean) describes cuts on fixed coordinates. Reordering a list preserves each occurrence. A cutting step must partition the input rectangle at its actual position. A joint step uses separate sublists. These operations preserve the number of coverings of every integer cell.
4. [Occupied.lean](Occupied.lean), [PositiveSites.lean](PositiveSites.lean) and [Crossing.lean](Crossing.lean) connect the physical spaces and the signed transfers. For each occurrence, count the cells going from the first account to the second, then subtract the cells going the other way. The result equals the signed order. The sum of the two directions over all requests is bounded by the frame indicator at every cell. This rules out counting a cell twice across different requests as well as in opposite directions. The proof covers every subset of completed orders, retains the other pieces in place, and exhibits a strictly positive exchange between adjacent levels. [ActivePatch.lean](ActivePatch.lean) makes this last condition explicit by cutting one patch below the top level.
5. [VerifiedTables.lean](VerifiedTables.lean) constructs the internal supply from 7,833 ordinary cuts and 270 terminal cuts. [ShelfTransfer.lean](ShelfTransfer.lean) supplies the outer placement. [FinalRectangle.lean](FinalRectangle.lean) combines them in `PSR.perfect_sequential_rectangle`. The stronger version in `FullTrace.lean` also tracks the geometry of the transfers.

## Reproduction

Extract into a fresh directory. Use the official Lean 4.37.1 release at commit `6be762c4573d467cf3159beda61a8e74cc269a36` and Python 3.10 or newer. The proofs import Lean's standard library. The scripts use Python's standard library. No network connection or additional packages are needed. Use the local compiler executable directly.

```text
python -I -B -S -X utf8 verify.py --sources
python -I -B -S -X utf8 verify.py --lean /absolute/path/to/lean
```

On Windows, give the full path of `lean.exe`. The first command checks the manifest and recovers all rows from the Lean data files. The second includes those checks and starts a fresh compilation under `objects`. Supply `--out newname` for a new directory on a subsequent run. The driver takes one Lean worker, sets a 2,600 MB Lean memory limit and treats warnings as errors. Each input has a time limit of 120 seconds. The additional replay has a limit of 590 seconds and checks for progress file by file. A timeout is an incomplete check.

The `BuildOK` line records compilation. A separate audit in [ReplayProof.lean](ReplayProof.lean) loads `Init` and `Std` and submits the project declarations to Lean's kernel again in dependency order, without importing the project environment. It also walks the dependencies of the named conclusions. Check the `Closure` lines, `ReplayOK` and the final `Verified` line. This uses the same Lean kernel. `--compile-only` omits this additional audit. The `Nonlogical` lines list unsafe or partial compiler auxiliaries that the kernel replay excludes. The dependency walk rejects any such declaration reachable from an audited conclusion. The only permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`.

For a manual check, set `LEAN_PATH` to an empty build directory, then compile each module in [order.txt](order.txt) from the extraction directory using `lean -j 1 -M 2600 -DwarningAsError=true -o BUILD/M.olean M.lean`, substituting the build directory and module name. The declarations in `FullTrace.lean` and `RealRectangle.lean` print the axioms and theorem statements. The numerical cut data are Lean terms. No Lean proof uses the result of a Python check.

## Data and scope

The 24 small dissections are drawn from Stuart Anderson's catalogue of simple perfect squared squares of order 27, as collected in [Sinity's repository](https://github.com/Sinity/consecutive-squares). The data were selected and encoded as integer coordinates in Lean and checked in this development. See [the upstream notice](UPSTREAM-NOTICE) and [upstream license](UPSTREAM-LICENSE). The geometric and arithmetic starting points are described in [Consecutive squares in disjoint rectangles](https://hexagonmath.org/pdf/2612.05604v1). The question concerns [one rectangle](https://www.mathpuzzle.com/prizes.html).

The proof does not enumerate all $n$ coordinates, find the smallest possible $n$, decide the cases 47 and 48, or establish priority, peer review or eligibility for a prize.
