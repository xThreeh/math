# [An eventual period of the center column of Rule 30 needs T + P > 262144](an-eventual-period-of-the-center-column-of-rule-30.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 27, 2026

Rule $30$ is the cellular automaton in which a cell becomes the exclusive or of its left neighbor with the disjunction of itself and its right neighbor. Wolfram asked whether the center column, started from one black cell, is eventually periodic. We prove in Lean that if it repeats with period $P$ from time $T$ on, then $T+P>262\thinspace 144$. The proof compares a single block of $40$ cells with all the earlier ones.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727927](https://doi.org/10.5281/zenodo.25727927).

## Verification

The cells of the column and the comparison of the blocks, with Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/Rule30Period/`](lean/Rule30Period/). The statement of its theorem without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake build Rule30Period
```

The Lean proof covers the whole theorem: the kernel of Lean checks the cells of the column and the comparison of the blocks.

The source of the paper is [`an-eventual-period-of-the-center-column-of-rule-30.tex`](source/an-eventual-period-of-the-center-column-of-rule-30.tex).

## Citation

```bibtex
@misc{Ceballos:an-eventual-period-of-the-center-column-of-rule-30,
  author = {Ceballos Rastello, Franco},
  title = {{An eventual period of the center column of Rule $30$ needs $T+P>262\,144$}},
  doi = {10.5281/zenodo.25727927},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727927}},
  year = {2026}
}
```
