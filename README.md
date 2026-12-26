# Mathematics

Mathematical results by Franco Ceballos Rastello, with the programs needed to check them.

## Selected results

| | Result | What it settles | Proof |
|---|---|---|---|
| 1 | [Almost no graphical partition is forcibly connected](preprints/almost-no-graphical-partition-is-forcibly-connected/README.md) | Proves the first of two conjectures of Wang (2018) | Whole theorem in Lean 4 |
| 2 | [An isothermal elliptical galaxy with shear can have ten bright images](preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/README.md) | Disproves a conjecture of Khavinson and Lundberg (2010) | Whole theorem in Lean 4 |
| 3 | [A multiplication theorem for squares of Hamilton cycles](preprints/multiplication-theorem-for-squares-of-hamilton-cycles/README.md) | Infinitely many new cases of a conjecture of Parczyk, Rathke and Szabó | Whole theorem in Lean 4 |
| 4 | [A stronger pendant edge slows the Glauber dynamics of the Ising model](preprints/stronger-pendant-edge-slows-the-glauber-dynamics/README.md) | The case of pendant edges of a question of Peres | Whole theorem in Lean 4 |
| 5 | [Seventeen points in general position determine at least 182 convex pentagons](preprints/points-in-general-position-determine-at-least-182-convex-pentagons/README.md) | Two more cases, 17 and 18 points, of a conjecture of 2024 | Computation |
| 6 | [A formula for connected graphical partitions and 68 corrected values of the number of graphical partitions](preprints/connected-graphical-partitions-and-68-corrected-values/README.md) | A formula, and 68 corrections to a published table | Part in Lean 4 |
| 7 | [The number of 7×7 binary matrices whose square has no zero entry](preprints/binary-matrices-whose-square-has-no-zero-entry/README.md) | The first value beyond 6×6 | Part in Lean 4 |
| 8 | [Partitions of 2*n* that are degree sequences of connected graphs with loops, for *n* ≤ 36](preprints/connected-graphs-with-loops-for-n-up-to-36/README.md) | A criterion for connected graphs with loops, and its values up to n = 36 | Part in Lean 4 |
| 9 | [Recurrence for right triangles in lattice grids of fixed width](preprints/right-triangles-in-lattice-grids/README.md) | Corrects the range of two published recurrences | Part in Lean 4 |

"Whole theorem" means that Lean proves the main theorem of the paper from the standard definitions, and that
[Comparator](lean/comparator/README.md) accepts it and rejects an altered copy. "Part" means that some statement or value
is outside the Lean proof. The [Comparator page](lean/comparator/README.md) says which.

## Navigating the collection

- Start with the [overview](overview.pdf).
- Use the [manuscript map](CONTENTS.md) to find individual manuscripts.
- The [`preprints/`](preprints/) directory holds, for each manuscript, the PDF, its source, the programs and the citation.
- The [`lean/`](lean/) directory holds the proofs in Lean 4, in one project. [`formalization.yaml`](lean/formalization.yaml) lists the theorems of each manuscript.
- Updates are recorded in the [history](history.md).

## Verification

Each manuscript directory states how to reproduce its numbers.
The [Lean page](lean/README.md) states
which theorems are checked and which published results they assume.

## Versions and citations

Corrections are recorded in the history as new versions, and earlier versions remain accessible. To cite a
manuscript, use the BibTeX block in its directory.
