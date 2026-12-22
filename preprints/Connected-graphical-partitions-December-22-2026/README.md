# [Connected graphical partitions](paper.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 22, 2026

Computation of the number *a*(*n*) of connected graphical partitions of 2*n* for *n* ≤ 36. The terms *a*(9) to *a*(36)
are published in [OEIS A320921](https://oeis.org/A320921). Terms *n* ≤ 8 were given by Gus Wiseman, and the two
criteria used are classical theorems of Erdős–Gallai and Hakimi.

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python verify.py 36
```

The program compares [`terms.txt`](verification/terms.txt) with the Erdős–Gallai and Havel–Hakimi tests for every
*n* ≤ 36, and with a list of all connected graphs for *n* ≤ 5.

## Citation

```bibtex
@misc{Ceballos:Connected-graphical-partitions-December-22-2026,
  author = {Ceballos Rastello, Franco},
  title = {{Connected graphical partitions}},
  howpublished = {\url{https://github.com/xThreeh/math/blob/main/preprints/Connected-graphical-partitions-December-22-2026/paper.pdf}},
  year = {2026}
}
```
