# [Kings with up to 4 attacking pairs on boards up to 16×16](kings-with-up-to-4-attacking-pairs.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 27, 2026

Two kings on a chessboard attack each other when their squares share a side or a corner. Let $a_K(n)$ be the number of ways of placing any number of kings on an $n\times n$ board with at most $K$ attacking pairs. The values of $a_2(n)$, $a_3(n)$ and $a_4(n)$ were known for $n\le 9$. We compute them for $n\le 16$ with two independent transfer-matrix programs.

The paper is published at Zenodo, [doi:10.5281/zenodo.25685407](https://doi.org/10.5281/zenodo.25685407).

## Verification

With Python 3, numpy and numba, from [`verification/`](verification/):

```sh
python kings.py cells 1 16
python kings.py rows 1 16
python kings.py subsets 1 4
```

The proof in Lean 4 is in [`lean/AttackingKings/`](lean/AttackingKings/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build AttackingKings
```

The Lean proof covers the recurrence over the rows and a program written in Lean that counts the placements square by square, with the theorem that the table is correct if the program answers `check = true`. The compiled program gave that answer (`lake build kings` and `.lake/build/bin/kings`; its output is [`verification/lean-run.txt`](verification/lean-run.txt)), so the table rests on the proof and also on the compiler of Lean and the computer that ran it. Version 2 of the paper at Zenodo includes this proof and this output.

The source of the paper is [`kings-with-up-to-4-attacking-pairs.tex`](source/kings-with-up-to-4-attacking-pairs.tex).

## Citation

```bibtex
@misc{Ceballos:kings-with-up-to-4-attacking-pairs,
  author = {Ceballos Rastello, Franco},
  title = {{Kings with up to 4 attacking pairs on boards up to $16\times 16$}},
  doi = {10.5281/zenodo.25685407},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25685407}},
  year = {2026}
}
```
