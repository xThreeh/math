# [Connected graphical partitions of 2*n* for *n* ≤ 36](connected-graphical-partitions-of-2n-for-n-up-to-36.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

A partition of $2n$ is graphical if its parts are the vertex degrees of a simple graph, and connected graphical if the graph can be chosen connected. We compute the number $a(n)$ of connected graphical partitions of $2n$ for $n\le 36$. Two classical theorems reduce the condition to a test on the partition alone, and a second criterion confirms the values.

The terms are published in [OEIS A320921](https://oeis.org/A320921).

The paper is published at Zenodo, [doi:10.5281/zenodo.25561758](https://doi.org/10.5281/zenodo.25561758).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python verify.py 36
```

The proof in Lean 4 is [`ConnectedGraphicalPartitions`](../../lean/ConnectedGraphicalPartitions/). To check it, from [`lean/`](../../lean/):

```sh
lake exe cache get
lake build ConnectedGraphicalPartitions
```

The Lean proof covers the criterion and its corollary with the inequalities of Erdős and Gallai. The values are not part of it. The package at Zenodo has an earlier proof.

The source of the paper is [`connected-graphical-partitions-of-2n-for-n-up-to-36.tex`](source/connected-graphical-partitions-of-2n-for-n-up-to-36.tex).

## Citation

```bibtex
@misc{Ceballos:connected-graphical-partitions-of-2n-for-n-up-to-36,
  author = {Ceballos Rastello, Franco},
  title = {{Connected graphical partitions of $2n$ for $n\le 36$}},
  doi = {10.5281/zenodo.25561758},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25561758}},
  year = {2026}
}
```
