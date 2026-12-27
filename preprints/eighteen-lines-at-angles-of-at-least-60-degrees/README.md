# [Proof that among eighteen lines at angles of at least 60 degrees in five dimensions one projects on a given plane above one third](eighteen-lines-at-angles-of-at-least-60-degrees.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

Let $x_1,\dots,x_{18}$ be unit vectors in $\mathbb R^5$ with $|\langle x_i,x_j\rangle|\le1/2$ for $i\ne j$, so that the lines they span meet at angles of at least $60$ degrees. I prove that for every plane $L$ some $x_i$ has a projection on $L$ of squared length greater than $2500/7499$, which is larger than $1/3$. The proof adds to the family three unit vectors of $L$ at $60$ degrees from each other and compares two bounds for a quartic energy of the $21$ vectors, one of them obtained by lifting the vectors to traceless symmetric matrices. An example from the root system $D_5$ shows that the constant cannot be raised above $85/178$. Both statements are checked in Lean 4 with Mathlib. The result does not by itself improve the upper bound for the kissing number in dimension five.

The paper is published at Zenodo, [doi:10.5281/zenodo.25664655](https://doi.org/10.5281/zenodo.25664655).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/EighteenLines/`](lean/EighteenLines/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build EighteenLines
```

The result does not by itself improve the upper bound for the kissing number in dimension five.

The source of the paper is [`eighteen-lines-at-angles-of-at-least-60-degrees.tex`](source/eighteen-lines-at-angles-of-at-least-60-degrees.tex).

## Citation

```bibtex
@misc{Ceballos:eighteen-lines-at-angles-of-at-least-60-degrees,
  author = {Ceballos Rastello, Franco},
  title = {{Proof that among eighteen lines at angles of at least 60 degrees in five dimensions one projects on a given plane above one third}},
  doi = {10.5281/zenodo.25664655},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25664655}},
  year = {2026}
}
```
