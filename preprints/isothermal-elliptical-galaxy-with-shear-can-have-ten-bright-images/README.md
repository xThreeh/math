# [An isothermal elliptical galaxy with shear can have ten bright images](isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 25, 2026

Khavinson and Lundberg conjectured that an isothermal elliptical galaxy with an external shear produces at most eight bright images of a point source. We give an example with ten. The proof reduces the lens equation, for a source on the minor axis, to four sign changes of a function of one variable.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727416](https://doi.org/10.5281/zenodo.25727416).

## Verification

The numbers of the paper, with Python 3 and mpmath, from [`verification/`](verification/):

```sh
python checks.py
python enclose.py
```

The proof in Lean 4 is in [`lean/LensShearTen/`](lean/LensShearTen/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build LensShearTen
```

The Lean proof covers the theorem of the ten images and the failure of the bound of eight. The astrophysical model that leads to the equation is outside the proof.

The source of the paper is [`isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images.tex`](source/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images.tex).

## Citation

```bibtex
@misc{Ceballos:isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images,
  author = {Ceballos Rastello, Franco},
  title = {{An isothermal elliptical galaxy with shear can have ten bright images}},
  doi = {10.5281/zenodo.25727416},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727416}},
  year = {2026}
}
```
