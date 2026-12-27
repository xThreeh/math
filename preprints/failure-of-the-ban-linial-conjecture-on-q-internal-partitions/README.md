# [Failure of the Ban–Linial conjecture on q-internal partitions of regular graphs in all even degrees and in degrees 4 to 34](failure-of-the-ban-linial-conjecture-on-q-internal-partitions.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

A partition $(A,B)$ of the vertices of a $d$-regular graph is $q$-internal if every vertex of $A$ has at least $qd$ neighbors in $A$ and every vertex of $B$ has at least $(1-q)d$ neighbors in $B$. Ban and Linial conjectured that, for fixed $d$ and $q$ with $qd$ an integer, every sufficiently large $d$-regular graph has such a partition. Counterexamples were known for $q$ up to about $2/5$, and the case $d=7$, $q=2/7$ was left as an open question. I prove that the conjecture is false in that case. It is also false for every even $d$ with $q\ne1/2$, and for every $d\equiv1\pmod4$ and every odd $d\le33$ with $qd\ne(d\pm1)/2$. So for $4\le d\le34$ the conjecture can only hold when $qd$ is one of the integers nearest to $d/2$. For every $d\ge16$ it is false when $qd<4(d+1)/9$.

The paper is published at Zenodo, [doi:10.5281/zenodo.25668864](https://doi.org/10.5281/zenodo.25668864).

## Verification

With Python 3 and numpy, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/BanLinial/`](lean/BanLinial/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build BanLinial
```

The Lean proof covers both theorems and both corollaries of the paper, with the finite computation. It proves the same statements as the proof in the package and needs less memory. The package at Zenodo has an earlier proof.

The source of the paper is [`failure-of-the-ban-linial-conjecture-on-q-internal-partitions.tex`](source/failure-of-the-ban-linial-conjecture-on-q-internal-partitions.tex).

## Citation

```bibtex
@misc{Ceballos:failure-of-the-ban-linial-conjecture-on-q-internal-partitions,
  author = {Ceballos Rastello, Franco},
  title = {{Failure of the Ban--Linial conjecture on $q$-internal partitions of regular graphs in all even degrees and in degrees $4$ to $34$}},
  doi = {10.5281/zenodo.25668864},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25668864}},
  year = {2026}
}
```
