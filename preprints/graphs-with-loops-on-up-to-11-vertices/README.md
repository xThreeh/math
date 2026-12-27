# [Hamiltonian and non-Hamiltonian labeled graphs with loops on up to 11 vertices](graphs-with-loops-on-up-to-11-vertices.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

Let $h(n)$ be the number of Hamiltonian simple graphs on $n$ labeled vertices. When each vertex may carry a loop, the numbers of Hamiltonian and non-Hamiltonian graphs are $2^nh(n)$ and $2^n\bigl(2^{\binom n2}-h(n)\bigr)$ for $n\ge 2$. From the known values of $h(n)$ we obtain both numbers for $n\le 11$, and we confirm those values by adding one vertex at a time.

The paper is published at Zenodo, [doi:10.5281/zenodo.25511443](https://doi.org/10.5281/zenodo.25511443).

## Verification

With g++ and Python 3, from [`verification/`](verification/):

```sh
g++ -O3 -march=native -fopenmp hamiltonian.cpp -o hamiltonian
./hamiltonian 11
pip install numpy numba
python every_graph.py 8
```

The proof in Lean 4 is in [`lean/HamiltonianLoops/`](lean/HamiltonianLoops/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build HamiltonianLoops
```

The Lean proof covers the relations with the simple graphs and the formula over the graphs on $n-1$ vertices. The values of $h(n)$ are not part of it. This Lean proof was written after the publication, and the package at Zenodo does not have it.

The source of the paper is [`graphs-with-loops-on-up-to-11-vertices.tex`](source/graphs-with-loops-on-up-to-11-vertices.tex).

## Citation

```bibtex
@misc{Ceballos:graphs-with-loops-on-up-to-11-vertices,
  author = {Ceballos Rastello, Franco},
  title = {{Hamiltonian and non-Hamiltonian labeled graphs with loops on up to 11 vertices}},
  doi = {10.5281/zenodo.25511443},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25511443}},
  year = {2026}
}
```
