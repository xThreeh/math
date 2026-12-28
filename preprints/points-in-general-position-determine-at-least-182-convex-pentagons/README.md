# [Seventeen points in general position determine at least 182 convex pentagons](points-in-general-position-determine-at-least-182-convex-pentagons.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 25, 2026

Let $\mu_5(n)$ be the minimum number of convex pentagons determined by $n$ points in the plane, no three on a line. We prove with a computer search that $\mu_5(17)=182$. It follows that $\mu_5(18)=252$. These are the values conjectured by Subercaseaux, Mackey, Heule and Martins, who had proved them for $n\le16$.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727432](https://doi.org/10.5281/zenodo.25727432).

## Verification

The numbers of the paper from the output of the search, with Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The search, with a C++ compiler, from [`verification/`](verification/):

```sh
g++ -O3 -march=native -fopenmp -o extiende tools/pentagonos/extiende.cpp
./extiende level 17 181 11 level11.bin
./extiende depth 17 181 11 level11.bin run.txt 8 100
```

The two runs of the search are `data/run-1.txt` and `data/run-2.txt`, and the tests of Section 4 are in `data/controls.txt`. The proof in the paper is this computer search.

After the publication, the reduction to the search was proved in Lean 4, in [`lean/ConvexPentagons/`](lean/ConvexPentagons/), with the search written again as a Lean program. Lean proves that if every part of that program returns `true`, the minimum is 182 for 17 points and 252 for 18 points. The program is still running: on December 26, 2026, 9285 of its 40876 parts had returned `true` and none had returned `false`. The [Lean page](../../lean/README.md) explains how to run any part. Its statement for Comparator is in [`lean/Challenge/`](lean/Challenge/). To check the proof, from the root of the repository:

```sh
lake exe cache get
lake build ConvexPentagons
```

The source of the paper is [`points-in-general-position-determine-at-least-182-convex-pentagons.tex`](source/points-in-general-position-determine-at-least-182-convex-pentagons.tex).

## Citation

```bibtex
@misc{Ceballos:points-in-general-position-determine-at-least-182-convex-pentagons,
  author = {Ceballos Rastello, Franco},
  title = {{Seventeen points in general position determine at least 182 convex pentagons}},
  doi = {10.5281/zenodo.25727432},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727432}},
  year = {2026}
}
```
