# [49 entanglement-assisted qubit codes that raise the known minimum distance](49-entanglement-assisted-qubit-codes.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

An entanglement-assisted quantum code uses pairs of entangled qubits that the sender and the receiver share before the transmission. I give 49 such codes, of lengths from 9 to 30 qubits, whose minimum distance is larger than that of the known codes with the same length, dimension and number of pairs. The comparison uses the table of codetables.de and the recent papers. The distance of each code is exact and is verified in Lean 4.

The paper is published at Zenodo, [doi:10.5281/zenodo.25649725](https://doi.org/10.5281/zenodo.25649725).

## Verification

The rank, the parameters and the exact distance of each code from its matrix, with Python 3 and NumPy 2, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is [`EntanglementAssistedCodes`](../../lean/EntanglementAssistedCodes/). To check it, from [`lean/`](../../lean/):

```sh
lake build EntanglementAssistedCodes
```

The Lean proof covers the distance of each code. The theorem of Brun, Devetak and Hsieh, which gives the code from its operators, and the comparison with the known codes are outside the proof.

The source of the paper is [`49-entanglement-assisted-qubit-codes.tex`](source/49-entanglement-assisted-qubit-codes.tex).

## Citation

```bibtex
@misc{Ceballos:49-entanglement-assisted-qubit-codes,
  author = {Ceballos Rastello, Franco},
  title = {{49 entanglement-assisted qubit codes that raise the known minimum distance}},
  doi = {10.5281/zenodo.25649725},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25649725}},
  year = {2026}
}
```
