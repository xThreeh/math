# [An isothermal elliptical galaxy with shear has at most 56 bright images](galaxy-with-shear-has-at-most-56-bright-images.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

A galaxy that lies in front of a distant source can produce several images of the source. For an isothermal elliptical galaxy without external shear, Bergweiler and Eremenko proved that at most six of them are bright. With shear, I found no explicit upper bound in the literature. I prove that there are at most 56 bright images for every position of the source and every shear of modulus less than 1. The images lie on a level line of the imaginary part of a holomorphic function, and the proof counts the critical points between them. An example with ten bright images is known, so the maximum is between 10 and 56.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727594](https://doi.org/10.5281/zenodo.25727594).

## Verification

The polynomial and the figure of the paper, with Python 3, numpy, sympy and contourpy, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/LensShearBound/`](lean/LensShearBound/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build LensShearBound
```

The Lean proof covers the whole theorem. The astrophysical model that leads to the equation is outside the proof.

The source of the paper is [`galaxy-with-shear-has-at-most-56-bright-images.tex`](source/galaxy-with-shear-has-at-most-56-bright-images.tex).

## Citation

```bibtex
@misc{Ceballos:galaxy-with-shear-has-at-most-56-bright-images,
  author = {Ceballos Rastello, Franco},
  title = {{An isothermal elliptical galaxy with shear has at most 56 bright images}},
  doi = {10.5281/zenodo.25727594},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727594}},
  year = {2026}
}
```
