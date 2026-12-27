# [42 entanglement-assisted qubit codes that raise the known minimum distance](entanglement-assisted-qubit-codes.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

An entanglement-assisted quantum code uses pairs of entangled qubits that the sender and the receiver share before the transmission. I give 49 such codes, of lengths from 9 to 30 qubits. The minimum distance of 42 of them is larger than that of the known codes with the same length, dimension and number of pairs. The comparison uses the table of codetables.de and the recent papers. The other 7 have the best distance known. The distance of each code is exact and is verified in Lean 4.

The paper is published at Zenodo, [doi:10.5281/zenodo.25671592](https://doi.org/10.5281/zenodo.25671592).

## Verification

The rank, the parameters and the exact distance of each code from its matrix, with Python 3 and NumPy 2, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/EntanglementAssistedCodes/`](lean/EntanglementAssistedCodes/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake build EntanglementAssistedCodes
```

The Lean proof covers the distance of each code. The theorem of Brun, Devetak and Hsieh, which gives the code from its operators, and the comparison with the known codes are outside the proof.

The source of the paper is [`entanglement-assisted-qubit-codes.tex`](source/entanglement-assisted-qubit-codes.tex).

## Citation

```bibtex
@misc{Ceballos:entanglement-assisted-qubit-codes,
  author = {Ceballos Rastello, Franco},
  title = {{42 entanglement-assisted qubit codes that raise the known minimum distance}},
  doi = {10.5281/zenodo.25671592},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25671592}},
  year = {2026}
}
```
