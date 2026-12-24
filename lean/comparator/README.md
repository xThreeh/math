# Statements for Comparator

The folder [`Challenge/`](../Challenge/) has, for each manuscript, the final theorems and the definitions that they use,
without proofs. [Comparator](https://github.com/leanprover/comparator) checks that the library of the manuscript proves
exactly those statements, with the same definitions and only the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`). A reader has to compare only these short files with the paper.

This folder has the settings of Comparator for each library. To repeat the check:

1. Build Comparator v4.33.0, which also builds `lean4export`, with the sandbox `landrun` that it asks for. Set
   `COMPARATOR_LANDRUN` and `COMPARATOR_LEAN4EXPORT` to the two programs.
2. In the folder `lean`, run:

```sh
lake exe cache get
lake build
lake build Challenge
```

3. For each library, for example `ZetaTails`, run in the same folder:

```sh
lake env comparator comparator/ZetaTails.json
```

It accepts only with exit code 0 and the message "Your solution is okay!". `lake build Challenge` warns that the
statements use `sorry`, because they have no proofs.

## Results of December 23, 2026

The 16 libraries were accepted. For each one, a copy with an altered statement was rejected. These runs were made on
Windows without the isolation of the sandbox.

These results of the papers are outside the Lean proofs, besides the computed values and the theorems quoted from
others:

| Library | Not proved in Lean |
|---|---|
| `DerangementPowers` | The main theorem, a computation up to 100000: Lean proves the sieve |
| `DetlefsCongruences` | The main theorem, a computation up to 10^7: Lean proves the sieve |
| `SquareWithoutZeros` | The main theorem, the computed value a(7), and the three conditions on the rows, used by two of the programs |
| `HamiltonianLoops` | The formula for `h(n)` as a sum over the graphs on `n - 1` vertices |
| `OneTriangle` | The formula over the graphs without triangles on `n - 3` vertices |
| `ZetaTails` | The recurrence for ζ(5) |
| `RightTriangles` | The lemma on the extent as a separate statement, and the expressions of `b_k` and `c_k` |
| `GraphicalPartitionsFormula` | The bound for the proportion of exceptions |
| `ForcedSplits` | The bound for the number of parts of `B` |
| `ConnectedGraphicalPartitions` | The corollary with the Erdős–Gallai inequalities |

Comparator does not say whether the definitions mean what the paper says, only that both files have the same ones.
