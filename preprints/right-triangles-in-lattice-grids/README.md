# [Recurrence for right triangles in lattice grids of fixed width](right-triangles-in-lattice-grids.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

Let $T_k(n)$ be the number of right triangles with vertices in the grid $\{0,\dots,n\}\times\{0,\dots,k\}$. We prove that, for every $k\ge2$, $T_k(n)$ is a quadratic polynomial in $n$ exactly from $n=k^2$ on, and that the recurrence $T_k(n)=3T_k(n-1)-3T_k(n-2)+T_k(n-3)$ holds for all $n>k^2+2$ and fails at $n=k^2+2$. This proves the empirical formulas given by Hardin for $k\le14$ and corrects the range of the recurrence in two entries of the OEIS. The coefficients of the polynomial are given as sums over divisors.

The paper is published at Zenodo, [doi:10.5281/zenodo.25673254](https://doi.org/10.5281/zenodo.25673254).

## Verification

From [`verification/`](verification/):

```sh
python right_triangles.py
```

The proof in Lean 4 is in [`lean/RightTriangles/`](lean/RightTriangles/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build RightTriangles
```

The source of the paper is [`right-triangles-in-lattice-grids.tex`](source/right-triangles-in-lattice-grids.tex).

## Citation

```bibtex
@misc{Ceballos:right-triangles-in-lattice-grids,
  author = {Ceballos Rastello, Franco},
  title = {{Recurrence for right triangles in lattice grids of fixed width}},
  doi = {10.5281/zenodo.25673254},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25673254}},
  year = {2026}
}
```
