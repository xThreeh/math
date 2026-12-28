# [Proof that the pebbling number of the Kneser graph K(9,4) is at most 131](pebbling-number-of-the-kneser-graph.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

A pebbling move on a graph takes two pebbles from a vertex and places one of them on a neighbor. The pebbling number $\pi(G)$ is the least $m$ such that, wherever $m$ pebbles are placed on $G$, moves can bring a pebble to any chosen vertex. The vertices of the Kneser graph $K(9,4)$ are the $126$ subsets of four elements of a set of nine, and two of them are adjacent when they are disjoint. Hurlbert conjectured that its pebbling number is $126$, the number of vertices. The upper bounds proved so far are $141$, $139$ and $132$. I prove that $\pi(K(9,4))\le131$, with a single weight function whose support has $81$ vertices and contains cycles.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727558](https://doi.org/10.5281/zenodo.25727558).

## Verification

With Python 3 and numpy, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/Kneser94/`](lean/Kneser94/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake build Kneser94
```

The Lean proof covers the upper bound for every root. The pebbling number is not determined: it is between 126 and 131.

The source of the paper is [`pebbling-number-of-the-kneser-graph.tex`](source/pebbling-number-of-the-kneser-graph.tex).

## Citation

```bibtex
@misc{Ceballos:pebbling-number-of-the-kneser-graph,
  author = {Ceballos Rastello, Franco},
  title = {{Proof that the pebbling number of the Kneser graph $K(9,4)$ is at most $131$}},
  doi = {10.5281/zenodo.25727558},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727558}},
  year = {2026}
}
```
