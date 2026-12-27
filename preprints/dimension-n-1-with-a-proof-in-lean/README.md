# [Ignatowsky's theorem in dimension *n*+1 with a proof in Lean](dimension-n-1-with-a-proof-in-lean.pdf)

**Author:** Franco Ceballos Rastello

**Date:** December 26, 2026

Ignatowsky showed in 1910 that the principle of relativity leads to the Lorentz transformations, with an unknown constant in place of the speed of light. I give a statement of this theorem for a space of any dimension, with seven hypotheses on a family of linear maps, and a short proof with reflections. The hypotheses imply that the constant is the same for all velocities and that it is not negative. Group closure is assumed only for velocities in the same direction. The theorem is verified in Lean 4.

The paper is published at Zenodo, [doi:10.5281/zenodo.25649515](https://doi.org/10.5281/zenodo.25649515).

## Verification

With Python 3, from [`verification/`](verification/):

```sh
python checks.py
```

The proof in Lean 4 is in [`lean/IgnatowskyN1/`](lean/IgnatowskyN1/). The statement of its theorems without the proof is in [`lean/Challenge/`](lean/Challenge/), and the settings that Comparator uses to check that the proof proves exactly that statement are in [`lean/comparator/`](lean/comparator/). The repository is one Lean project with one copy of Mathlib. To check this proof, from the root of the repository:

```sh
lake exe cache get
lake build IgnatowskyN1
```

Linearity is a hypothesis. The Lean proof shows that the Galilean transformations satisfy the hypotheses. The same fact for the boosts with K > 0 is not in the Lean proof.

The source of the paper is [`dimension-n-1-with-a-proof-in-lean.tex`](source/dimension-n-1-with-a-proof-in-lean.tex).

## Citation

```bibtex
@misc{Ceballos:dimension-n-1-with-a-proof-in-lean,
  author = {Ceballos Rastello, Franco},
  title = {{Ignatowsky's theorem in dimension $n+1$ with a proof in Lean}},
  doi = {10.5281/zenodo.25649515},
  howpublished = {\url{https://doi.org/10.5281/zenodo.25649515}},
  year = {2026}
}
```
