# [Partitions of 2*n* that are not degree sequences of graphs with loops, *n* ≤ 36](degree-sequences-of-graphs-with-loops-n-up-to-36.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 27, 2026

A partition of $2n$ is loop-graphical if its parts are the vertex degrees of a graph with at most one loop at each vertex, where a loop adds two to the degree. We compute the number $a(n)$ of partitions of $2n$ that are not loop-graphical for $n\le 36$, with a criterion of Cairns and Mendan. A second method, which does not use the criterion, confirms the values.

The paper is published at Zenodo, [doi:10.5281/zenodo.25684737](https://doi.org/10.5281/zenodo.25684737).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python verify.py 36
```

The proof in Lean 4 is in [`lean/DegreesWithLoops/`](lean/DegreesWithLoops/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build DegreesWithLoops
lake exe partition_values check loops 37
```

The Lean proof covers the theorem of Cairns and Mendan, the placement of the loops and the table: Lean proves that if the program `check 37`, written in Lean, returns `true`,
the values of the table are right. The program is too long for the kernel of Lean, so it was compiled and run: it
returned `true` in 312 seconds on December 27, 2026 ([`verification/lean-check.txt`](verification/lean-check.txt)).
The values therefore rest on Lean and also on its compiler and on the computer that ran the program.

The source of the paper is [`degree-sequences-of-graphs-with-loops-n-up-to-36.tex`](source/degree-sequences-of-graphs-with-loops-n-up-to-36.tex).

## Citation

```bibtex
@misc{Ceballos:degree-sequences-of-graphs-with-loops-n-up-to-36,
  author = {Ceballos Rastello, Franco},
  title = {{Partitions of $2n$ that are not degree sequences of graphs with loops, $n\le 36$}},
  doi = {10.5281/zenodo.25684737},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25684737}},
  year = {2026}
}
```
