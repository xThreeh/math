# [Sun's conjecture on perfect powers among the first hundred thousand derangement numbers](perfect-powers-among-the-first-hundred-thousand-derangement-numbers.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

Let $D(n)$ be the number of permutations of $n$ elements without fixed points. Z.-W. Sun conjectured that $D(4)=3^2$ is the only perfect power among the numbers $D(n)$ with $n>2$. We verify the conjecture for $n\le 100\thinspace 000$ with two methods that share only the recurrence for $D(n)$: a perfect-power test on the exact integers, and a sieve by $q$-th power residues.

The paper is published at Zenodo, [doi:10.5281/zenodo.25510086](https://doi.org/10.5281/zenodo.25510086).

## Verification

From [`verification/`](verification/), with Python 3 and numpy, numba and gmpy2; each command takes about a minute on 16 threads:

```sh
python exact.py 100000 8
python sieve.py 100000
```

The results are in `output.txt`.

The proof in Lean 4 is [`DerangementPowers`](../../lean/DerangementPowers/). To check it, from [`lean/`](../../lean/):

```sh
lake exe cache get
lake build DerangementPowers
```

The Lean proof covers the recurrence and the sieve. The search up to $n=100000$ is a computation of the programs, and it does not prove the conjecture. This Lean proof was written after the publication, and the package at Zenodo does not have it.

The source of the paper is [`perfect-powers-among-the-first-hundred-thousand-derangement-numbers.tex`](source/perfect-powers-among-the-first-hundred-thousand-derangement-numbers.tex).

## Citation

```bibtex
@misc{Ceballos:perfect-powers-among-the-first-hundred-thousand-derangement-numbers,
  author = {Ceballos Rastello, Franco},
  title = {{Sun's conjecture on perfect powers among the first hundred thousand derangement numbers}},
  doi = {10.5281/zenodo.25510086},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25510086}},
  year = {2026}
}
```
