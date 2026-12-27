# [Composite solutions of three congruences of Detlefs for Franel numbers and binomial coefficients up to ten million](three-congruences-of-detlefs.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 27, 2026

Detlefs conjectured in 2013 that $f(n)\equiv 2$, $\binom{3n}{n}\equiv 3$ and $\binom{4n}{n}\equiv 4\pmod{n^3}$ hold, up to trivial cases, exactly when $n$ is prime, where $f(n)=\sum_k\binom nk^3$ is the Franel number. That primes satisfy these congruences is classical. We show by computation that no composite $n<10^7$ satisfies any of the three. The search is also written in Lean, which proves that the answer of the program implies the theorem.

The paper is published at Zenodo, [doi:10.5281/zenodo.25686324](https://doi.org/10.5281/zenodo.25686324).

## Verification

With Python 3, numpy and numba, from [`verification/`](verification/):

```sh
python congruences.py sieve 9999999 > candidates.txt
python congruences.py compiled candidates.txt
python congruences.py exact candidates.txt
python congruences.py direct 2500 1200
```

The proof in Lean 4 is in [`lean/DetlefsCongruences/`](lean/DetlefsCongruences/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build DetlefsCongruences
```

The search that the proof in Lean uses is compiled and run in the folder `search`, which takes `Program.lean` from `../lean/DetlefsCongruences` (where the folder `lean` is elsewhere, link it there first):

```sh
./build.sh && ./run.sh 8
```

The source of the paper is [`three-congruences-of-detlefs.tex`](source/three-congruences-of-detlefs.tex).

## Citation

```bibtex
@misc{Ceballos:three-congruences-of-detlefs,
  author = {Ceballos Rastello, Franco},
  title = {{Composite solutions of three congruences of Detlefs for Franel numbers and binomial coefficients up to ten million}},
  doi = {10.5281/zenodo.25686324},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25686324}},
  year = {2026}
}
```
