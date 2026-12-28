# [A stronger pendant edge slows the Glauber dynamics of the Ising model](stronger-pendant-edge-slows-the-glauber-dynamics.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 25, 2026

Peres asked if the spectral gap of the Glauber dynamics of a ferromagnetic Ising model never increases when a coupling increases. We prove it for the coupling of every pendant edge, on any finite graph, when the leaf has no external field. In particular it holds for every edge of a star with arbitrary couplings. The other vertices can have any field.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727461](https://doi.org/10.5281/zenodo.25727461).

## Verification

The formulas and numbers of the paper, with Python 3 and numpy, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/IsingLeafMonotonicity/`](lean/IsingLeafMonotonicity/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build IsingLeafMonotonicity
```

The Lean proof covers the theorem and the corollary. No published result is assumed in it. The gap is the minimum of formula (1) of the paper, and the numerical example of the introduction is outside the proof.

The source of the paper is [`stronger-pendant-edge-slows-the-glauber-dynamics.tex`](source/stronger-pendant-edge-slows-the-glauber-dynamics.tex).

## Citation

```bibtex
@misc{Ceballos:stronger-pendant-edge-slows-the-glauber-dynamics,
  author = {Ceballos Rastello, Franco},
  title = {{A stronger pendant edge slows the Glauber dynamics of the Ising model}},
  doi = {10.5281/zenodo.25727461},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727461}},
  year = {2026}
}
```
