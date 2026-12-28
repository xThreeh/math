# [How many numbers can be left out of Kimberling's Hard Count](how-many-numbers-can-be-left-out.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

Write the number $1$. At each step count how many times each written number has been written, and write those counts and the numbers they count. Kimberling asked if every positive integer is written some day. I prove that after $t$ steps at most $t$ positive integers below the largest count are unwritten, so at most $t$ of them are left out for ever. I also prove that at infinitely many steps the count of some number goes from below a written number to above it. It is known that infinitely many numbers are left out of the start $1,1,1,1,2$. I give another start with this property. The counts of both follow a regular pattern, which the start from $1$ never reaches. The question itself remains open.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727499](https://doi.org/10.5281/zenodo.25727499).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/KimberlingHardCount/`](lean/KimberlingHardCount/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build KimberlingHardCount
```

The start 1, 1, 1, 1, 2 was already known: a proof in Lean that it leaves out every odd number greater than 1 was posted on 7 September 2026 at https://botnet.com/space/math/c/kimberling. The paper does not decide if a given number is written some day. It is not proved that the largest count grows faster than every multiple of the number of steps.

The source of the paper is [`how-many-numbers-can-be-left-out.tex`](source/how-many-numbers-can-be-left-out.tex).

## Citation

```bibtex
@misc{Ceballos:how-many-numbers-can-be-left-out,
  author = {Ceballos Rastello, Franco},
  title = {{How many numbers can be left out of Kimberling's Hard Count}},
  doi = {10.5281/zenodo.25727499},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727499}},
  year = {2026}
}
```
