# [Partial triple systems without isolated points on up to 13 points](triple-systems-without-isolated-points-on-up-to-13-points.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

A partial triple system is a set of triples of points, no two of which share two points. Let $a(n)$ be the number of such systems on $n$ labeled points in which every point is covered. The values were known for $n\le 9$. We compute them for $n\le 13$ with two programs that remove the points in different orders. For $n=13$ the total number of systems differs from the value published in 2026.

The paper is published at Zenodo, [doi:10.5281/zenodo.25511437](https://doi.org/10.5281/zenodo.25511437).

## Verification

With g++ and Python 3, from [`verification/`](verification/):

```sh
g++ -O3 -march=native -fopenmp triple_systems.cpp -o triple_systems
./triple_systems 13
pip install numpy numba
python recount.py 13
```

The proof in Lean 4 is in [`lean/PartialTripleSystems/`](lean/PartialTripleSystems/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build PartialTripleSystems
```

The Lean proof covers the removal of a vertex and the binomial relation. The inverse formula, the grouping of isomorphic graphs and the values are not part of it. This Lean proof was written after the publication, and the package at Zenodo does not have it.

The source of the paper is [`triple-systems-without-isolated-points-on-up-to-13-points.tex`](source/triple-systems-without-isolated-points-on-up-to-13-points.tex).

## Citation

```bibtex
@misc{Ceballos:triple-systems-without-isolated-points-on-up-to-13-points,
  author = {Ceballos Rastello, Franco},
  title = {{Partial triple systems without isolated points on up to 13 points}},
  doi = {10.5281/zenodo.25511437},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25511437}},
  year = {2026}
}
```
