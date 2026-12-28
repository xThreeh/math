# [Proof that two disjoint blocks of four consecutive integers have different least common multiples](blocks-of-four-consecutive-integers.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

Let $M(n,k)$ be the least common multiple of $n+1,\dots,n+k$. Erd\H{o}s asked whether $M(n,k)\ne M(m,k)$ whenever $m\ge n+k$. I give a short proof that for $k=4$ the only equality with $n<m$ is $M(1,4)=M(2,4)=60$, so that the answer is yes for $k=4$. The equality reduces to the equation $Y(Y+1)(Y+2)(Y+3)=3X(X+1)(X+2)(X+3)$, solved by Ponnudurai in 1975. The proof here uses only the Pell equation $U^2-3V^2=-2$, congruences and the Jacobi symbol, and it is also checked in Lean 4.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727578](https://doi.org/10.5281/zenodo.25727578).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/Erdos677/`](lean/Erdos677/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake build Erdos677
```

The Lean proof covers the whole theorem, which also follows from the work of Ponnudurai (1975). The problem for general k remains open.

The source of the paper is [`blocks-of-four-consecutive-integers.tex`](source/blocks-of-four-consecutive-integers.tex).

## Citation

```bibtex
@misc{Ceballos:blocks-of-four-consecutive-integers,
  author = {Ceballos Rastello, Franco},
  title = {{Proof that two disjoint blocks of four consecutive integers have different least common multiples}},
  doi = {10.5281/zenodo.25727578},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727578}},
  year = {2026}
}
```
