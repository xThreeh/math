# [The number of 7×7 binary matrices whose square has no zero entry](binary-matrices-whose-square-has-no-zero-entry.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

Let $a(n)$ be the number of $n\times n$ matrices with entries $0$ and $1$ whose square has no zero entry. The values were known for $n\le 6$. We obtain $a(7)=32\thinspace 246\thinspace 907\thinspace 334\thinspace 993$ by two methods. One adds a vertex to the associated directed graph, and the other works only with the rows of the matrix. We also confirm the residue modulo $2520$ by counting the matrices fixed by each nontrivial even permutation of the vertices.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727407](https://doi.org/10.5281/zenodo.25727407).

## Verification

With a C++ compiler, Python 3, numpy and numba, from [`verification/`](verification/):

```sh
g++ -O3 -march=native -fopenmp -o one_vertex one_vertex.cpp && ./one_vertex 7
g++ -O3 -march=native -fopenmp -o rows rows.cpp && ./rows 2 7
./rows 2 6 all
python matrices.py all 5
python matrices.py extension 6
python matrices.py symmetry 7
```

`python matrices.py extension 7` takes about two hours with 16 threads, and `./rows 7 7` about five minutes with 8 threads.

The proof in Lean 4 is in [`lean/SquareWithoutZeros/`](lean/SquareWithoutZeros/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build SquareWithoutZeros
```

The Lean proof covers the two methods and the divisibility of the control. The value for $n=7$ is a computation of the programs. This Lean proof was written after the publication, and the package at Zenodo does not have it.

The source of the paper is [`binary-matrices-whose-square-has-no-zero-entry.tex`](source/binary-matrices-whose-square-has-no-zero-entry.tex).

## Citation

```bibtex
@misc{Ceballos:binary-matrices-whose-square-has-no-zero-entry,
  author = {Ceballos Rastello, Franco},
  title = {{The number of $7\times 7$ binary matrices whose square has no zero entry}},
  doi = {10.5281/zenodo.25727407},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727407}},
  year = {2026}
}
```
