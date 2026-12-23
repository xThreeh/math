# [Composite solutions of three congruences of Detlefs for Franel numbers and binomial coefficients up to ten million](three-congruences-of-detlefs.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

Detlefs conjectured in 2013 that $f(n)\equiv 2$, $\binom{3n}{n}\equiv 3$ and $\binom{4n}{n}\equiv 4\pmod{n^3}$ hold, up to trivial cases, exactly when $n$ is prime, where $f(n)=\sum_k\binom nk^3$ is the Franel number. That primes satisfy these congruences is classical. We show by computation that no composite $n<10^7$ satisfies any of the three.

The paper is published at Zenodo, [doi:10.5281/zenodo.25511428](https://doi.org/10.5281/zenodo.25511428).

## Verification

With Python 3, numpy and numba, from [`verification/`](verification/):

```sh
python congruences.py sieve 9999999 > candidates.txt
python congruences.py compiled candidates.txt
python congruences.py exact candidates.txt
python congruences.py direct 2500 1200
```

The proof in Lean 4 is [`DetlefsCongruences`](../../lean/DetlefsCongruences/). To check it, from [`lean/`](../../lean/):

```sh
lake exe cache get
lake build DetlefsCongruences
```

The Lean proof covers the lemma of the sieve. The search below $10^7$ is a computation of the programs, and it does not prove the conjectures. This Lean proof was written after the publication, and the package at Zenodo does not have it.

The source of the paper is [`three-congruences-of-detlefs.tex`](source/three-congruences-of-detlefs.tex).

## Citation

```bibtex
@misc{Ceballos:three-congruences-of-detlefs,
  author = {Ceballos Rastello, Franco},
  title = {{Composite solutions of three congruences of Detlefs for Franel numbers and binomial coefficients up to ten million}},
  doi = {10.5281/zenodo.25511428},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25511428}},
  year = {2026}
}
```
