# [The proportion of forcibly biconnected graphical partitions is not monotone](proportion-of-forcibly-biconnected-graphical-partitions-is-not-monotone.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

A graphical partition of $2n$ is the degree sequence of a simple graph with $n$ edges and no isolated vertices. It is forcibly connected, or forcibly biconnected, if every simple graph with those degrees is connected, or $2$-connected. Wang conjectured in 2019 that the proportion of forcibly biconnected partitions among the forcibly connected partitions of $2n$ decreases for $n\ge5$. This is false: the proportion rises from $4/33$ at $n=8$ to $7/54$ at $n=9$. We give both counts for $3\le n\le32$, each obtained by two independent programs, and they agree with Wang's table at the six values of $n$ in common. Up to $n=32$ the proportion rises exactly at $n=9$, $14$, $15$, $18$, $22$, $24$, $26$ and $28$, so for $21\le n\le32$ only at even $n$. Within each parity class it decreases from $n=13$ up to $n=32$, with one exception at $n=15$.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727479](https://doi.org/10.5281/zenodo.25727479).

## Verification

With Python 3, and networkx, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/ForciblyBiconnected/`](lean/ForciblyBiconnected/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build ForciblyBiconnected
```

The counts for n other than 8 and 9 are computations, made with two independent programs.

The source of the paper is [`proportion-of-forcibly-biconnected-graphical-partitions-is-not-monotone.tex`](source/proportion-of-forcibly-biconnected-graphical-partitions-is-not-monotone.tex).

## Citation

```bibtex
@misc{Ceballos:proportion-of-forcibly-biconnected-graphical-partitions-is-not-monotone,
  author = {Ceballos Rastello, Franco},
  title = {{The proportion of forcibly biconnected graphical partitions is not monotone}},
  doi = {10.5281/zenodo.25727479},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727479}},
  year = {2026}
}
```
