# [Almost no graphical partition is forcibly connected](almost-no-graphical-partition-is-forcibly-connected.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

A graphical partition of $2n$ is the degree sequence of a simple graph with $n$ edges and no isolated vertices. It is forcibly connected if every graph with those degrees is connected. Wang conjectured in 2018 that the proportion of forcibly connected partitions among the graphical partitions of $2n$ tends to $0$. I prove this, with the rate $O(\log n/\sqrt n)$. The proof also shows that the numbers of graphical partitions of $2n-2$ and of $2n$ are asymptotically equal.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727394](https://doi.org/10.5281/zenodo.25727394).

## Verification

With Python 3, from [`verification/`](verification/) (about 30 seconds):

```sh
python math_wang_check.py 24
```

The proof in Lean 4 is in [`lean/ForciblyConnected/`](lean/ForciblyConnected/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build ForciblyConnected
```

The Lean proof covers the whole theorem. No published result is assumed in it: the Nash-Williams criterion and the inequality $A(n)\ge p(2n)-p(2n-1)$ are proved there, and a weaker bound for $p(N)$, also proved there, takes the place of the Hardy–Ramanujan formula and of the estimate for $p(N)-p(N-1)$.

The source of the paper is [`almost-no-graphical-partition-is-forcibly-connected.tex`](source/almost-no-graphical-partition-is-forcibly-connected.tex).

## Citation

```bibtex
@misc{Ceballos:almost-no-graphical-partition-is-forcibly-connected,
  author = {Ceballos Rastello, Franco},
  title = {{Almost no graphical partition is forcibly connected}},
  doi = {10.5281/zenodo.25727394},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727394}},
  year = {2026}
}
```
