# Maths

Maths by Franco Ceballos Rastello, with Lean 4 + Mathlib + Comparator to check the results.

## Navigating the collection

The current catalogue contains 34 manuscripts in eleven subjects. All of them are published at Zenodo, each with its own DOI.

- Start with the [overview](overview.pdf) for a description of each result.
- Use the [manuscript map](CONTENTS.md) to find individual papers and their supporting materials.
- The [`preprints/`](preprints/) directory contains the PDFs, the source files, the programs and the citation of each manuscript.
- The [Lean library](lean/README.md) and the [formalization catalogue](lean/formalization.yaml) describe the formal proofs and the papers that they belong to. See the [Comparator instructions](lean/comparator/README.md) to repeat the check.
- Updates to the repository are described in the [history](history.md).

### Selected results

If you only have a few minutes, these are the nine that I would read first:

| Manuscript | Subject |
|:---:|---|
| [022](preprints/almost-no-graphical-partition-is-forcibly-connected/README.md) | [Wang's conjecture on forcibly connected graphical partitions](preprints/almost-no-graphical-partition-is-forcibly-connected/almost-no-graphical-partition-is-forcibly-connected.pdf) |
| [026](preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/README.md) | [A gravitational lens with ten bright images](preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images.pdf) |
| [012](preprints/multiplication-theorem-for-squares-of-hamilton-cycles/README.md) | [Squares of Hamilton cycles: infinitely many new cases](preprints/multiplication-theorem-for-squares-of-hamilton-cycles/multiplication-theorem-for-squares-of-hamilton-cycles.pdf) |
| [033](preprints/stronger-pendant-edge-slows-the-glauber-dynamics/README.md) | [Pendant edges in the Glauber dynamics of the Ising model](preprints/stronger-pendant-edge-slows-the-glauber-dynamics/stronger-pendant-edge-slows-the-glauber-dynamics.pdf) |
| [015](preprints/points-in-general-position-determine-at-least-182-convex-pentagons/README.md) | [The least number of convex pentagons for 17 and 18 points](preprints/points-in-general-position-determine-at-least-182-convex-pentagons/points-in-general-position-determine-at-least-182-convex-pentagons.pdf) |
| [019](preprints/connected-graphical-partitions-and-68-corrected-values/README.md) | [Graphical partitions and 68 corrected values of a published table](preprints/connected-graphical-partitions-and-68-corrected-values/connected-graphical-partitions-and-68-corrected-values.pdf) |
| [007](preprints/binary-matrices-whose-square-has-no-zero-entry/README.md) | [The 7×7 binary matrices whose square has no zero entry](preprints/binary-matrices-whose-square-has-no-zero-entry/binary-matrices-whose-square-has-no-zero-entry.pdf) |
| [020](preprints/connected-graphs-with-loops-for-n-up-to-36/README.md) | [Degree sequences of connected graphs with loops](preprints/connected-graphs-with-loops-for-n-up-to-36/connected-graphs-with-loops-for-n-up-to-36.pdf) |
| [006](preprints/right-triangles-in-lattice-grids/README.md) | [Right triangles in lattice grids](preprints/right-triangles-in-lattice-grids/right-triangles-in-lattice-grids.pdf) |

## How the results are checked

Most of these results began with a question that somebody left open and a program to look at small cases. I use AI tools along the way, for the code, the searches, the proofs and the writing, and that is one more reason to have everything checked by something that does not take my word for it. Each manuscript directory states how to reproduce its numbers.

The [Lean page](lean/README.md) states which theorems are checked and which published results they assume.

I say that a whole theorem is proved only when Lean proves the main theorem of the paper from the standard definitions. Comparator then has to accept that proof and reject an altered copy of the statement.

## Versions and citations

I keep the public history of this collection. Corrections are recorded as new versions, and the earlier versions remain accessible.

To cite a manuscript, use the BibTeX block in its directory.
