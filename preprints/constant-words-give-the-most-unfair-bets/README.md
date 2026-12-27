# [Proof that constant words give the most unfair bets in Litt's game](constant-words-give-the-most-unfair-bets.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

In Litt's game a fair coin is tossed $n$ times, and each of two players counts the occurrences of a chosen word. Ekhad and Zeilberger conjectured that among the words of length $\ell$ the most unfair bet is $H^{\ell-1}T$ against $H^\ell$, and that something analogous holds for larger alphabets. I prove this for every $\ell\ge2$ and every alphabet with $q\ge2$ letters, in the asymptotic sense of the conjecture, and I find all the pairs that attain the maximum. I also prove the version in which the two words together must use the whole alphabet, for $\ell\ge q-1$. The proofs are elementary once the asymptotic formula of Janson, Nica and Segert is given.

The paper is published at Zenodo, [doi:10.5281/zenodo.25652085](https://doi.org/10.5281/zenodo.25652085).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/ZeilbergerUnfairBet/`](lean/ZeilbergerUnfairBet/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake build ZeilbergerUnfairBet
```

The Lean proof is about the inequalities between integers. The asymptotic formula that connects them with the probabilities is a theorem of Janson, Nica and Segert, and it is not part of the Lean proof. The case l < q - 1 with the whole alphabet is not considered.

The source of the paper is [`constant-words-give-the-most-unfair-bets.tex`](source/constant-words-give-the-most-unfair-bets.tex).

## Citation

```bibtex
@misc{Ceballos:constant-words-give-the-most-unfair-bets,
  author = {Ceballos Rastello, Franco},
  title = {{Proof that constant words give the most unfair bets in Litt's game}},
  doi = {10.5281/zenodo.25652085},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25652085}},
  year = {2026}
}
```
