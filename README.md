# Readme

This repository contains my mathematical manuscripts, with the programs and the Lean proofs that support them.

I am Franco Ceballos Rastello, and I work independently from Chile. I look for open questions that can be settled completely: a conjecture that turns out to be false, a published recurrence with the wrong range, or a table that stops too early.

Every manuscript comes with what you need to check it. Nobody should have to take my word for a result.

The results are at different stages of verification. Four of them have the whole main theorem proved in Lean, fifteen have a part of the argument in Lean, and one depends on computation alone.

I will correct any error as soon as it is found. If you see one, or if you know of earlier work that I should cite, please open an issue.

## Navigating the collection

The current catalogue contains 20 manuscripts in seven subjects. All of them are published at Zenodo, each with its own DOI.

- Start with the [overview](overview.pdf) for a description of each result.
- Use the [manuscript map](CONTENTS.md) to find individual papers and their supporting materials.
- The [`preprints/`](preprints/) directory contains the PDFs, the source files, the programs and the citation of each manuscript.
- The [Lean library](lean/README.md) and the [formalization catalogue](lean/formalization.yaml) describe the formal proofs and the papers that they belong to. See the [Comparator instructions](lean/comparator/README.md) to repeat the check.
- Updates to the repository are described in the [history](history.md).

### Selected results

If you only have a few minutes, these are the nine that I would read first:

| Manuscript | Subject |
|---|---|
| 018 | [Wang's conjecture on forcibly connected graphical partitions](preprints/almost-no-graphical-partition-is-forcibly-connected/almost-no-graphical-partition-is-forcibly-connected.pdf) |
| 019 | [A gravitational lens with ten bright images](preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images.pdf) |
| 011 | [Squares of Hamilton cycles: infinitely many new cases](preprints/multiplication-theorem-for-squares-of-hamilton-cycles/multiplication-theorem-for-squares-of-hamilton-cycles.pdf) |
| 020 | [Pendant edges in the Glauber dynamics of the Ising model](preprints/stronger-pendant-edge-slows-the-glauber-dynamics/stronger-pendant-edge-slows-the-glauber-dynamics.pdf) |
| 012 | [The least number of convex pentagons for 17 and 18 points](preprints/points-in-general-position-determine-at-least-182-convex-pentagons/points-in-general-position-determine-at-least-182-convex-pentagons.pdf) |
| 015 | [Graphical partitions and 68 corrected values of a published table](preprints/connected-graphical-partitions-and-68-corrected-values/connected-graphical-partitions-and-68-corrected-values.pdf) |
| 006 | [The 7×7 binary matrices whose square has no zero entry](preprints/binary-matrices-whose-square-has-no-zero-entry/binary-matrices-whose-square-has-no-zero-entry.pdf) |
| 016 | [Degree sequences of connected graphs with loops](preprints/connected-graphs-with-loops-for-n-up-to-36/connected-graphs-with-loops-for-n-up-to-36.pdf) |
| 005 | [Right triangles in lattice grids](preprints/right-triangles-in-lattice-grids/right-triangles-in-lattice-grids.pdf) |

## How the results are checked

Each manuscript directory states how to reproduce its numbers.

The [Lean page](lean/README.md) states which theorems are checked and which published results they assume.

I say that a whole theorem is proved only when Lean proves the main theorem of the paper from the standard definitions. Comparator then has to accept that proof and reject an altered copy of the statement.

## Versions and citations

I keep the public history of this collection. Corrections are recorded as new versions, and the earlier versions remain accessible.

To cite a manuscript, use the BibTeX block in its directory.
