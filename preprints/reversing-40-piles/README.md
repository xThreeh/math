# [Reversing 40 piles in Winkler's sorting problem takes 1054 moves](reversing-40-piles.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

There are $n$ piles of two cards, and pile $i$ has two cards with the number $i$. A move exchanges a card of one pile with a card of the next one. Winkler asked how many moves are needed to reverse the order of the piles. With the results of Vaid, the answer was known for every $n\le39$, and $n=40$ was the smallest open case. I give a solution for $n=40$ with $1054$ moves, the least number that the known lower bound allows, so the answer is $1054$. The value and the lower bound are proved in Lean 4. With a theorem of Vaid, the answer is now known for every $n\le41$ and for every odd $n\le81$. The smallest open case is $n=42$.

The paper is published at Zenodo, [doi:10.5281/zenodo.25657773](https://doi.org/10.5281/zenodo.25657773).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/A013927/`](lean/A013927/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake build A013927
```

The Lean proof covers the lower bound for every n and the values for 24, 26 and 40 piles. It does not include the recurrence of Vaid, which gives the other sizes of the corollary.

The source of the paper is [`reversing-40-piles.tex`](source/reversing-40-piles.tex).

## Citation

```bibtex
@misc{Ceballos:reversing-40-piles,
  author = {Ceballos Rastello, Franco},
  title = {{Reversing 40 piles in Winkler's sorting problem takes 1054 moves}},
  doi = {10.5281/zenodo.25657773},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25657773}},
  year = {2026}
}
```
