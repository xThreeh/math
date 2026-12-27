# [Forcibly connected partitions of 2*n* for *n* ≤ 40](forcibly-connected-partitions-of-2n-for-n-up-to-40.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

A partition of $2n$ is forcibly connected if its parts are the vertex degrees of a simple graph and every simple graph with those degrees is connected. We compute the number $a(n)$ of these partitions for $n\le 40$, from the ways to split a partition in two. Wang had computed it for the multiples of $5$. The proportion among graphical partitions decreases from $n=5$ to $n=40$, as Wang conjectured.

The paper is published at Zenodo, [doi:10.5281/zenodo.25579496](https://doi.org/10.5281/zenodo.25579496).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python verify.py 40 20
```

The proof in Lean 4 is [`ForcedSplits`](../../lean/ForcedSplits/). To check it, from [`lean/`](../../lean/):

```sh
lake exe cache get
lake build ForcedSplits
```

The Lean proof covers the theorem and the bound for the size of the parts. The values are not part of it. The package at Zenodo has an earlier proof.

The source of the paper is [`forcibly-connected-partitions-of-2n-for-n-up-to-40.tex`](source/forcibly-connected-partitions-of-2n-for-n-up-to-40.tex).

## Citation

```bibtex
@misc{Ceballos:forcibly-connected-partitions-of-2n-for-n-up-to-40,
  author = {Ceballos Rastello, Franco},
  title = {{Forcibly connected partitions of $2n$ for $n\le 40$}},
  doi = {10.5281/zenodo.25579496},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25579496}},
  year = {2026}
}
```
