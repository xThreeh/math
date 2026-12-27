# [An exact formula for the number of forcibly connected graphical partitions](exact-formula-for-the-number-of-forcibly-connected-graphical-partitions.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

A graphical partition of $2n$ is the degree sequence of a simple graph with $n$ edges and no isolated vertices. It is forcibly connected if every graph with those degrees is connected. Let $A(n)$ and $F(n)$ be the numbers of graphical partitions of $2n$ and of forcibly connected ones. I prove that $F(n)=A(n)-A(n-1)-N(n)$ for $n\ge2$, where $N(n)$ counts the graphical partitions of $2n$ that have at most one part equal to $1$ and are not forcibly connected. Only these partitions have to be tested one by one, and this gives $F(n)$ for all $n\le90$. The formula does not give $N(n)$ in closed form.

The paper is published at Zenodo, [doi:10.5281/zenodo.25651510](https://doi.org/10.5281/zenodo.25651510).

## Verification

With Python 3, and NumPy, Numba and SymPy for the last two, from [`verification/`](verification/):

```sh
python checks.py
python tools/math_graphical_dp.py 180
python tools/math_deficit_fast.py 2 40
```

The proof in Lean 4 is in [`lean/ForcedFormula/`](lean/ForcedFormula/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build ForcedFormula
```

The values are a computation and not part of the Lean proof. For n > 40 the test of each partition was made with only one program. The formula does not give N(n) in closed form.

The source of the paper is [`exact-formula-for-the-number-of-forcibly-connected-graphical-partitions.tex`](source/exact-formula-for-the-number-of-forcibly-connected-graphical-partitions.tex).

## Citation

```bibtex
@misc{Ceballos:exact-formula-for-the-number-of-forcibly-connected-graphical-partitions,
  author = {Ceballos Rastello, Franco},
  title = {{An exact formula for the number of forcibly connected graphical partitions}},
  doi = {10.5281/zenodo.25651510},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25651510}},
  year = {2026}
}
```
