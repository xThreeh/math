# [Connected graphical partitions of 2*n* for *n* ≤ 36](connected-graphical-partitions-of-2n-for-n-up-to-36.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 27, 2026

A partition of $2n$ is graphical if its parts are the vertex degrees of a simple graph, and connected graphical if the graph can be chosen connected. We compute the number $a(n)$ of connected graphical partitions of $2n$ for $n\le 36$. Two classical theorems reduce the condition to a test on the partition alone, and a second criterion confirms the values.

The terms are published in [OEIS A320921](https://oeis.org/A320921).

The paper is published at Zenodo, [doi:10.5281/zenodo.25727751](https://doi.org/10.5281/zenodo.25727751).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python verify.py 36
```

The proof in Lean 4 is in [`lean/ConnectedGraphicalPartitions/`](lean/ConnectedGraphicalPartitions/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build ConnectedGraphicalPartitions
lake exe partition_values check connected 36
```

The Lean proof covers the criterion and its corollary with the inequalities of Erdős and Gallai, the theorem of Erdős and Gallai and the table: Lean proves that if the program `check 36`, written in Lean, returns `true`,
the values of the table are right. The program is too long for the kernel of Lean, so it was compiled and run: it
returned `true` in 243 seconds on December 27, 2026 ([`verification/lean-check.txt`](verification/lean-check.txt)).
The values therefore rest on Lean and also on its compiler and on the computer that ran the program.

The source of the paper is [`connected-graphical-partitions-of-2n-for-n-up-to-36.tex`](source/connected-graphical-partitions-of-2n-for-n-up-to-36.tex).

## Citation

```bibtex
@misc{Ceballos:connected-graphical-partitions-of-2n-for-n-up-to-36,
  author = {Ceballos Rastello, Franco},
  title = {{Connected graphical partitions of $2n$ for $n\le 36$}},
  doi = {10.5281/zenodo.25727751},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727751}},
  year = {2026}
}
```
