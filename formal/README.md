# Lean proofs of contact numbers

This directory contains the V6i library, an alternative proof of the contact counts in [Corollary 1.5](../Paper-A.pdf). The build record and source comments predate this edition. The theorem numbers in those comments can differ from the manuscript. Use the statements and names below to identify results.

## Statement guide

All names below are in `ContactProofs.PaperA`.

| Question | Where to look |
|---|---|
| What objects are counted? | [Statements.lean](ContactProofs/Statements.lean) defines Euclidean space, separation, contacts and the maximum. |
| What value does each pair of indices give? | [AllStatement.lean](ContactProofs/PaperA/AllStatement.lean) defines `allValue` and `AllDimensions`. |
| Where is the theorem proved? | [AllDimensions.lean](ContactProofs/PaperA/AllDimensions.lean) proves `all_dimensions` for every positive dimension and offsets one through four. |
| How does this compare with a direct Euclidean statement? | [Scope.lean](Scope.lean) proves table equivalence and expands the maximum to the greatest attainable number of unordered pairs at unit distance. |
| What else is in this library? | See `exact_values`, `classification`, `three_all`, `four_all`, `four_containment`, `rigidity_stability`, `four_exponent` and `reconstruction` in the [target list](theorems.txt) and [printed propositions](STATEMENTS.txt). |

Some ranges here are stronger than those stated in the article. For example, `four_exponent` starts at dimension 18. The article's unrestricted four-addition stability result starts at 29. The proofs below use their own graph arguments. The article's separate enumeration is documented in [the supplement](../Supplement.pdf).

## Reproduce

Use a writable copy of this directory with Lean 4.36.0 and the Mathlib revision in `lake-manifest.json`. Keep it separate from [the selected project](../lean). Both use the module name `ContactProofs`. With elan and the necessary dependencies available, run on Linux

    lake exe cache get
    LEAN_NUM_THREADS=3 python3 -B check.py
    lake env lean Scope.lean

The checker builds the library, compares explicitly paired targets with their proofs and prints the types of the remaining named proofs to `STATEMENTS.txt`. It checks the axiom dependencies of all 73 declarations. The allowed set consists of `propext`, `Classical.choice` and `Quot.sound`. The last command checks the additional comparison file separately.

[BUILD-LOG.txt](BUILD-LOG.txt) records the original successful Linux build, which reused unchanged modules. It predates the addition of the separate comparison file. Allow about one to two hours on four cores with 16 GB of memory. Some modules may need about 5 GB per thread.

## How the values at 2d+4 points are proved

* d = 3 to 6: `ContactProofs/Enum` lists the possible noncontact graphs.
* d = 7 to 13: if the cross-polytope is missing, the matrix with entries 1 − |x−y|² satisfies the conditions `Level` in `PaperA/Level.lean`. They pass to smaller matrices when a point is deleted or eliminated. `ContactProofs/Search` finds all graphs of such matrices up to level twelve and excludes levels thirteen to fifteen by a short argument. One graph remains in dimension seven and one in dimension nine. `Search/PlaneGeometry.lean` excludes both by the same computation with one affine dependence.
* d = 14 to 25: rank and moment inequalities with small tables (`PaperA/FourteenUp.lean`, `PaperA/FourMiddle.lean`).
* d ≥ 26: `PaperA/FourLarge.lean`.

The searches use tables of graphs and certificates (`Enum/*Data*.lean`, `Search/Data`). Lean proves that a successful check implies the theorem, and its kernel carries out the check. The programs in `tools` wrote the tables in `Search/Data` and the files `Search/Level6.lean` to `Search/Level12.lean`. Nothing depends on their correctness. The tables for 2d+3 points in small dimensions and for thirteen points in dimension five came from similar programs, which are not included.

The [license](../LICENSE) and [rights notice](../RIGHTS_NOTICE.txt) apply to the original library material owned by the author. Mathlib is an external dependency with its own license.
