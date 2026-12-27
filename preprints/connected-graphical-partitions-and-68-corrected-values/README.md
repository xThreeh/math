# [A formula for connected graphical partitions and 68 corrected values of the number of graphical partitions](connected-graphical-partitions-and-68-corrected-values.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 27, 2026

A partition of $2n$ is graphical if its parts are the vertex degrees of a simple graph, and connected graphical if the graph can be chosen connected. We show that for $n\ge2$ there are exactly $p(0)+p(1)+\dots+p(n-2)$ graphical partitions of $2n$ that are not connected graphical, where $p$ is the partition function. This gives the number of connected graphical partitions of $2n$ for $n\le860$ and a bound for the proportion of exceptions. We also correct $68$ published values of the number of graphical partitions, those with $517\le n\le585$, $n\ne547$, in the table of the OEIS.

The paper is published at Zenodo, [doi:10.5281/zenodo.25690871](https://doi.org/10.5281/zenodo.25690871).

## Verification

With Python 3, from [`verification/`](verification/) (the last two programs need numpy and numba, and the first of them also sympy):

```sh
python identity.py
python tools/math_graphical_dp.py 1720
python tools/math_barnes_savage.py 1170 g_mod_p.json
```

The proof in Lean 4 is in [`lean/GraphicalPartitionsFormula/`](lean/GraphicalPartitionsFormula/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build GraphicalPartitionsFormula
for k in $(seq 0 28); do lake exe graphical_values $k; done
```

The Lean proof covers the formula, the bound for the proportion of exceptions and the values of the number of graphical partitions of $2n$ for $n\le860$: Lean proves that if the program `check k`, written in Lean, returns `true` for $k=0,\dots,28$,
the values are right. The program is too long for the kernel of Lean, so it was compiled and run: it
returned `true` for every $k$ on December 27, 2026 ([`verification/lean-check.txt`](verification/lean-check.txt)).
The values therefore rest on Lean and also on its compiler and on the computer that ran the program. The values of
the connected graphical partitions also use those of the partition function, which are not computed in Lean.

The source of the paper is [`connected-graphical-partitions-and-68-corrected-values.tex`](source/connected-graphical-partitions-and-68-corrected-values.tex).

## Citation

```bibtex
@misc{Ceballos:connected-graphical-partitions-and-68-corrected-values,
  author = {Ceballos Rastello, Franco},
  title = {{A formula for connected graphical partitions and 68 corrected values of the number of graphical partitions}},
  doi = {10.5281/zenodo.25690871},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25690871}},
  year = {2026}
}
```
