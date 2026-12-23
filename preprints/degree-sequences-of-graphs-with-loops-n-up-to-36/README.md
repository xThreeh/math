# [Partitions of 2*n* that are not degree sequences of graphs with loops, *n* ≤ 36](degree-sequences-of-graphs-with-loops-n-up-to-36.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

A partition of $2n$ is loop-graphical if its parts are the vertex degrees of a graph with at most one loop at each vertex, where a loop adds two to the degree. We compute the number $a(n)$ of partitions of $2n$ that are not loop-graphical for $n\le 36$, with a criterion of Cairns and Mendan. A second method, which does not use the criterion, confirms the values.

The paper is published at Zenodo, [doi:10.5281/zenodo.25511445](https://doi.org/10.5281/zenodo.25511445).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python verify.py 36
```

The proof in Lean 4 is [`DegreesWithLoops`](../../lean/DegreesWithLoops/). To check it, from [`lean/`](../../lean/):

```sh
lake exe cache get
lake build DegreesWithLoops
```

The Lean proof covers the theorem of Cairns and Mendan and the placement of the loops, on which the two methods rest. The table of values is a computation of the programs. This Lean proof was written after the publication, and the package at Zenodo does not have it.

The source of the paper is [`degree-sequences-of-graphs-with-loops-n-up-to-36.tex`](source/degree-sequences-of-graphs-with-loops-n-up-to-36.tex).

## Citation

```bibtex
@misc{Ceballos:degree-sequences-of-graphs-with-loops-n-up-to-36,
  author = {Ceballos Rastello, Franco},
  title = {{Partitions of $2n$ that are not degree sequences of graphs with loops, $n\le 36$}},
  doi = {10.5281/zenodo.25511445},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25511445}},
  year = {2026}
}
```
