# [Partitions of 2*n* that are degree sequences of connected graphs with loops, for *n* ≤ 36](connected-graphs-with-loops-for-n-up-to-36.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

We consider graphs with at most one loop at each vertex, where a loop adds two to the degree. We prove that a partition of $2n$ into $k$ parts that is the degree sequence of such a graph is the degree sequence of a connected one if and only if $k\le n+1$ and the partition is not $2+2$. This gives a formula for the number $a(n)$ of these partitions. We compute it for $n\le 36$.

The paper is published at Zenodo, [doi:10.5281/zenodo.25579377](https://doi.org/10.5281/zenodo.25579377).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python verify.py 36
```

The proof in Lean 4 is in [`lean/LoopGraphs/`](lean/LoopGraphs/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build LoopGraphs
lake exe partition_values check connected-loops 36
```

The Lean proof covers the criterion, the formula for the count, the theorem of Cairns and Mendan and the table: Lean proves that if the program `check 36`, written in Lean, returns `true`,
the values of the table are right. The program is too long for the kernel of Lean, so it was compiled and run: it
returned `true` in 293 seconds on December 27, 2026 ([`verification/lean-check.txt`](verification/lean-check.txt)).
The values therefore rest on Lean and also on its compiler and on the computer that ran the program.

The source of the paper is [`connected-graphs-with-loops-for-n-up-to-36.tex`](source/connected-graphs-with-loops-for-n-up-to-36.tex).

## Citation

```bibtex
@misc{Ceballos:connected-graphs-with-loops-for-n-up-to-36,
  author = {Ceballos Rastello, Franco},
  title = {{Partitions of $2n$ that are degree sequences of connected graphs with loops, for $n\le 36$}},
  doi = {10.5281/zenodo.25579377},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25579377}},
  year = {2026}
}
```
