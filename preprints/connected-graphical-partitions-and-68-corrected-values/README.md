# [A formula for connected graphical partitions and 68 corrected values of the number of graphical partitions](connected-graphical-partitions-and-68-corrected-values.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

A partition of $2n$ is graphical if its parts are the vertex degrees of a simple graph, and connected graphical if the graph can be chosen connected. We show that for $n\ge2$ there are exactly $p(0)+p(1)+\dots+p(n-2)$ graphical partitions of $2n$ that are not connected graphical, where $p$ is the partition function. This gives the number of connected graphical partitions of $2n$ for $n\le860$ and a bound for the proportion of exceptions. We also correct $68$ published values of the number of graphical partitions, those with $517\le n\le585$, $n\ne547$, in the table of the OEIS.

The paper is published at Zenodo, [doi:10.5281/zenodo.25561793](https://doi.org/10.5281/zenodo.25561793).

## Verification

With Python 3, from [`verification/`](verification/) (the last two programs need numpy and numba, and the first of them also sympy):

```sh
python identity.py
python tools/math_graphical_dp.py 1720
python tools/math_barnes_savage.py 1170 g_mod_p.json
```

The proof in Lean 4 is [`GraphicalPartitionsFormula`](../../lean/GraphicalPartitionsFormula/). To check it, from [`lean/`](../../lean/):

```sh
lake exe cache get
lake build GraphicalPartitionsFormula
```

The Lean proof covers the formula and the bound for the proportion of exceptions. The values are not part of it.

The source of the paper is [`connected-graphical-partitions-and-68-corrected-values.tex`](source/connected-graphical-partitions-and-68-corrected-values.tex).

## Citation

```bibtex
@misc{Ceballos:connected-graphical-partitions-and-68-corrected-values,
  author = {Ceballos Rastello, Franco},
  title = {{A formula for connected graphical partitions and 68 corrected values of the number of graphical partitions}},
  doi = {10.5281/zenodo.25561793},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25561793}},
  year = {2026}
}
```
