# [Sun's conjecture on perfect powers among the first hundred thousand derangement numbers](perfect-powers-among-the-first-hundred-thousand-derangement-numbers.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 27, 2026

Let $D(n)$ be the number of permutations of $n$ elements without fixed points. Z.-W. Sun conjectured that $D(4)=3^2$ is the only perfect power among the numbers $D(n)$ with $n>2$. We verify the conjecture for $n\le 100\thinspace 000$ with two methods that share only the recurrence for $D(n)$: a perfect-power test on the exact integers, and a sieve by $q$-th power residues. A third check is a proof in Lean 4 of the whole statement, in which the kernel of Lean verifies a short certificate for each $n$.

The paper is published at Zenodo, [doi:10.5281/zenodo.25727735](https://doi.org/10.5281/zenodo.25727735).

## Verification

From [`verification/`](verification/), with Python 3 and numpy, numba and gmpy2; each command takes about a minute on 16 threads:

```sh
python exact.py 100000 8
python sieve.py 100000
```

The proof in Lean 4 is in [`lean/DerangementPowers/`](lean/DerangementPowers/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build DerangementPowers
```

The results are in `output.txt`.

The source of the paper is [`perfect-powers-among-the-first-hundred-thousand-derangement-numbers.tex`](source/perfect-powers-among-the-first-hundred-thousand-derangement-numbers.tex).

## Citation

```bibtex
@misc{Ceballos:perfect-powers-among-the-first-hundred-thousand-derangement-numbers,
  author = {Ceballos Rastello, Franco},
  title = {{Sun's conjecture on perfect powers among the first hundred thousand derangement numbers}},
  doi = {10.5281/zenodo.25727735},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25727735}},
  year = {2026}
}
```
