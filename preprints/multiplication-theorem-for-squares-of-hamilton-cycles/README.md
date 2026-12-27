# [A multiplication theorem for squares of Hamilton cycles](multiplication-theorem-for-squares-of-hamilton-cycles.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 25, 2026

Parczyk, Rathke and Szab\'o conjectured that the edges of $K_n$ can be partitioned into squares of Hamilton cycles for every $n\equiv1\pmod4$ except $n=9$, and proved it for infinitely many primes. We prove that a partition for $K_n$ with $n\ge9$ gives one for $K_{13n}$, and also for $K_{17n}$ and $K_{29n}$ when $17$ and $29$, respectively, do not divide $n$. We also obtain seven infinite families of composite orders and sixteen single orders, the first of them $73$.

The paper is published at Zenodo, [doi:10.5281/zenodo.25646495](https://doi.org/10.5281/zenodo.25646495).

## Verification

The partitions of the paper, edge by edge, with Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/HamiltonSquares/`](lean/HamiltonSquares/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build HamiltonSquares
```

The Lean proof covers the three theorems. The primes solved by Parczyk, Rathke and Szabó, which the paper cites, and the count of solved orders up to 2000 are outside the proof.

The source of the paper is [`multiplication-theorem-for-squares-of-hamilton-cycles.tex`](source/multiplication-theorem-for-squares-of-hamilton-cycles.tex).

## Citation

```bibtex
@misc{Ceballos:multiplication-theorem-for-squares-of-hamilton-cycles,
  author = {Ceballos Rastello, Franco},
  title = {{A multiplication theorem for squares of Hamilton cycles}},
  doi = {10.5281/zenodo.25646495},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25646495}},
  year = {2026}
}
```
