# [Forcibly connected partitions of 2*n* for *n* ≤ 40](forcibly-connected-partitions-of-2n-for-n-up-to-40.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 27, 2026

A partition of $2n$ is forcibly connected if its parts are the vertex degrees of a simple graph and every simple graph with those degrees is connected. We compute the number $a(n)$ of these partitions for $n\le 40$, from the ways to split a partition in two. Wang had computed it for the multiples of $5$. The proportion among graphical partitions decreases from $n=5$ to $n=40$, as Wang conjectured.

The paper is published at Zenodo, [doi:10.5281/zenodo.25685713](https://doi.org/10.5281/zenodo.25685713).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python verify.py 40 20
```

The proof in Lean 4 is in [`lean/ForcedSplits/`](lean/ForcedSplits/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build ForcedSplits
lake exe partition_values check forced 40
```

The Lean proof covers the theorem, the bound for the size of the parts, the theorem of Erdős and Gallai and the table: Lean proves that if the program `check 40`, written in Lean, returns `true`,
the values of the table are right. The program is too long for the kernel of Lean, so it was compiled and run: it
returned `true` in 5191 seconds on December 27, 2026 ([`verification/lean-check.txt`](verification/lean-check.txt)).
The values therefore rest on Lean and also on its compiler and on the computer that ran the program. The values of `g(n)` and their ratio are not part of it.

The source of the paper is [`forcibly-connected-partitions-of-2n-for-n-up-to-40.tex`](source/forcibly-connected-partitions-of-2n-for-n-up-to-40.tex).

## Citation

```bibtex
@misc{Ceballos:forcibly-connected-partitions-of-2n-for-n-up-to-40,
  author = {Ceballos Rastello, Franco},
  title = {{Forcibly connected partitions of $2n$ for $n\le 40$}},
  doi = {10.5281/zenodo.25685713},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25685713}},
  year = {2026}
}
```
