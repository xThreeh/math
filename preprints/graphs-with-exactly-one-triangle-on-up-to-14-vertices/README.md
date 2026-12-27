# [Labeled graphs with exactly one triangle on up to 14 vertices](graphs-with-exactly-one-triangle-on-up-to-14-vertices.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

Let $a(n)$ be the number of simple graphs on $n$ labeled vertices with exactly one triangle. The values were known for $n\le 10$. We obtain $a(n)$ for $n\le 14$ from the numbers of such graphs without isolated vertices, and confirm all the values by a second formula, which runs over the graphs without triangles on $n-3$ vertices.

The paper is published at Zenodo, [doi:10.5281/zenodo.25511467](https://doi.org/10.5281/zenodo.25511467).

## Verification

With g++ and Python 3, from [`verification/`](verification/):

```sh
python terms.py
g++ -O3 -march=native -fopenmp one_triangle.cpp -o one_triangle
./one_triangle 14
```

The proof in Lean 4 is in [`lean/OneTriangle/`](lean/OneTriangle/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build OneTriangle
```

The Lean proof covers the relation with the graphs without isolated vertices and the formula over the graphs without triangles on $n-3$ vertices. The values are not part of it. This Lean proof was written after the publication, and the package at Zenodo does not have it.

The source of the paper is [`graphs-with-exactly-one-triangle-on-up-to-14-vertices.tex`](source/graphs-with-exactly-one-triangle-on-up-to-14-vertices.tex).

## Citation

```bibtex
@misc{Ceballos:graphs-with-exactly-one-triangle-on-up-to-14-vertices,
  author = {Ceballos Rastello, Franco},
  title = {{Labeled graphs with exactly one triangle on up to 14 vertices}},
  doi = {10.5281/zenodo.25511467},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25511467}},
  year = {2026}
}
```
