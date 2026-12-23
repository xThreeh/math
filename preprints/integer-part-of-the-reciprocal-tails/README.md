# [Recurrences for the integer part of the reciprocal tails of ζ(4) and ζ(5)](integer-part-of-the-reciprocal-tails.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 23, 2026

Let $a(n)$ be the integer part of the reciprocal of $\sum_{h>n}h^{-4}$. We prove that $a(n)$ satisfies a linear recurrence of order seven for all $n\ge8$. The recurrence printed for this sequence in the OEIS differs from it in one coefficient, and fails for every $n\ge8$. We also prove the empirical recurrence printed there for the exponent $5$.

The paper is published at Zenodo, [doi:10.5281/zenodo.25511434](https://doi.org/10.5281/zenodo.25511434).

## Verification

From [`verification/`](verification/):

```sh
python zeta_tails.py
```

The proof in Lean 4 is [`ZetaTails`](../../lean/ZetaTails/). To check it, from [`lean/`](../../lean/):

```sh
lake exe cache get
lake build ZetaTails
```

The source of the paper is [`integer-part-of-the-reciprocal-tails.tex`](source/integer-part-of-the-reciprocal-tails.tex).

## Citation

```bibtex
@misc{Ceballos:integer-part-of-the-reciprocal-tails,
  author = {Ceballos Rastello, Franco},
  title = {{Recurrences for the integer part of the reciprocal tails of $\zeta(4)$ and $\zeta(5)$}},
  doi = {10.5281/zenodo.25511434},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25511434}},
  year = {2026}
}
```
