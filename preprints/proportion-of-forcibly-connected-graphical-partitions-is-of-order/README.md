# [The proportion of forcibly connected graphical partitions is of order 1/√*n*](proportion-of-forcibly-connected-graphical-partitions-is-of-order.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

A graphical partition of $2n$ is the degree sequence of a simple graph with $n$ edges and no isolated vertices. It is forcibly connected if every graph with those degrees is connected. Let $A(n)$ and $F(n)$ be the numbers of graphical partitions of $2n$ and of forcibly connected ones. I prove that $F(n)/A(n)$ is of exact order $1/\sqrt n$. This removes the logarithm from the known upper bound and adds a lower bound of the same order. So the proportion at $m$ is smaller than at $n$ when $n$ is large and $m\ge Kn$, for some constant $K$. I also prove the final part of two conjectures made by Wang in 2018 on the numbers of forcibly connected partitions with a given number of parts and with a given largest part.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727510](https://doi.org/10.5281/zenodo.25727510).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/ForciblyConnectedOrder/`](lean/ForciblyConnectedOrder/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build ForciblyConnectedOrder
```

The constants are not explicit. It is not proved that F(n)/A(n) decreases at every step, nor the rest of conjectures 3 and 7.

The source of the paper is [`proportion-of-forcibly-connected-graphical-partitions-is-of-order.tex`](source/proportion-of-forcibly-connected-graphical-partitions-is-of-order.tex).

## Citation

```bibtex
@misc{Ceballos:proportion-of-forcibly-connected-graphical-partitions-is-of-order,
  author = {Ceballos Rastello, Franco},
  title = {{The proportion of forcibly connected graphical partitions is of order $1/\sqrt n$}},
  doi = {10.5281/zenodo.25727510},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727510}},
  year = {2026}
}
```
