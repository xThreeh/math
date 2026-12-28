# [The 3/4 conjecture holds for fix-free codes of length at most 9](fix-free-codes-of-length-at-most-9.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

In a fix-free code no word is a prefix or a suffix of another word. Ahlswede, Balkenhol and Khachatrian conjectured that a binary fix-free code with word lengths $\ell_1,\dots,\ell_N$ exists whenever $\sum2^{-\ell_i}\le3/4$. Computations of Ye and Yeung and of Yekhanin had verified it when no length is greater than $8$. I prove it when no length is greater than $9$. A reduction leaves $5893790$ cases, in which the sum is exactly $3/4$. One search shared by all of them solves every case except $62$, and each of these has its own code. The whole proof, with the computation, is verified in Lean 4. The conjecture remains open when some length is $10$ or more.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727642](https://doi.org/10.5281/zenodo.25727642).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/FixFree9/`](lean/FixFree9/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build FixFree9
```

The conjecture remains open when some length is 10 or more, and for alphabets with more than two letters.

The source of the paper is [`fix-free-codes-of-length-at-most-9.tex`](source/fix-free-codes-of-length-at-most-9.tex).

## Citation

```bibtex
@misc{Ceballos:fix-free-codes-of-length-at-most-9,
  author = {Ceballos Rastello, Franco},
  title = {{The 3/4 conjecture holds for fix-free codes of length at most 9}},
  doi = {10.5281/zenodo.25727642},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727642}},
  year = {2026}
}
```
