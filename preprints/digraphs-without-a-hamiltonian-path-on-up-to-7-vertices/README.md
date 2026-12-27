# [Labeled digraphs without a Hamiltonian path on up to 7 vertices](digraphs-without-a-hamiltonian-path-on-up-to-7-vertices.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 27, 2026

Let $a(n)$ be the number of digraphs without loops on $n$ labeled vertices that have no directed Hamiltonian path. The values were known for $n\le 4$. We give them for $n\le 7$, as the complement of the number of digraphs that have such a path and, independently, by a method that adds one vertex at a time.

The paper is published at Zenodo, [doi:10.5281/zenodo.25685282](https://doi.org/10.5281/zenodo.25685282).

## Verification

With Python 3, numpy and numba, from [`verification/`](verification/):

```sh
python digraphs.py extension 7
python digraphs.py direct 6
python digraphs.py orders 5
```

The proof in Lean 4 is in [`lean/HamiltonianPaths/`](lean/HamiltonianPaths/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build HamiltonianPaths
```

The Lean proof covers the criterion for one more vertex, the complement and the table for $2\le n\le 7$, which it derives from the values published by Wiseman and Dobbelaere in A326217. The row $n=1$ follows the convention of the OEIS. Version 2 of the paper at Zenodo includes this proof.

The source of the paper is [`digraphs-without-a-hamiltonian-path-on-up-to-7-vertices.tex`](source/digraphs-without-a-hamiltonian-path-on-up-to-7-vertices.tex).

## Citation

```bibtex
@misc{Ceballos:digraphs-without-a-hamiltonian-path-on-up-to-7-vertices,
  author = {Ceballos Rastello, Franco},
  title = {{Labeled digraphs without a Hamiltonian path on up to 7 vertices}},
  doi = {10.5281/zenodo.25685282},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25685282}},
  year = {2026}
}
```
