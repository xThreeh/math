# Statements for Comparator

The folder [`Challenge/`](../Challenge/) has, for each manuscript, the final theorems and the definitions that they use,
without proofs. [Comparator](https://github.com/leanprover/comparator) checks that the library of the manuscript proves
exactly those statements, with the same definitions and only the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`). A reader has to compare only these short files with the paper.

This folder has the settings of Comparator for each library. Lean includes Comparator since version 4.35, so nothing
else has to be built. It needs Linux, with `bubblewrap` for its sandbox. For each library, for example `ZetaTails`, run
in the folder `lean`:

```sh
lake exe cache get
lake comparator --paranoid --config comparator/ZetaTails.json
```

It accepts only with exit code 0 and the message "Your solution is okay!". It warns that the statements use `sorry`,
because they have no proofs. With `--paranoid` the proof is checked by the kernel of Lean, by its stricter mode and by four
other kernels that come with Lean: lean4lean, nanoda, con-leche and con-ron. All of them have to accept it.

[Every change](https://github.com/xThreeh/math/actions/workflows/lean.yml) runs this check for the libraries that it
touches, with the kernel of Lean, nanoda and con-ron. The last two are written in Rust and share the least code with it. The
same files are not checked twice, and each run includes an altered statement that has to be rejected. Once a month all the
libraries are checked with `--paranoid`.

The papers name the version of Lean of the day they were published. The files here follow newer versions, with the same
statements: only proofs of `ForciblyConnected`, `ForciblyConnectedOrder` and `ForciblyBiconnected` had to be adapted to
4.37.1, in ten files.

## Results of December 23, 2026

The 16 libraries were accepted. For each one, a copy with an altered statement was rejected. These runs were made on
Windows without the isolation of the sandbox.

On December 26, 2026, `ConvexPentagons` was accepted with Lean 4.37.1, and a copy with 183 in place of 182 was rejected. On the same day `ForcedFormula` was
accepted, and a copy of its formula without `N n` was rejected. `ForciblyConnectedOrder`,
`ForciblyBiconnected`, `KimberlingHardCount`, `IgnatowskyN1` and `ZeilbergerUnfairBet` were accepted too, and for each one a
copy with an altered statement was rejected.

The same day all 27 libraries were accepted with `--paranoid`, in the sandbox and
[on GitHub](https://github.com/xThreeh/math/actions/runs/51948401623).

`EntanglementAssistedCodes` has one statement file for each length, from `EntanglementAssistedCodesN09` to
`EntanglementAssistedCodesN30`, because the 49 codes together take hours. Each code was accepted on its own, and for each
one a copy with an altered statement was rejected.

`Kneser94` and `Erdos677` were accepted the same day, and for each one a copy with an altered statement was rejected.

`A013927` was accepted the same day, and a copy with an altered statement was rejected.

`LensShearBound` was accepted the same day with Lean 4.33.1, and a copy with an altered statement was rejected. Four of
its files were adapted to 4.37.1, with the same statement.

`BanLinial`, `EighteenLines` and `FixFree9` were accepted the same day, and for each one a copy with an altered statement was rejected.

`ZetaTailsFive`, the results for ζ(5), was accepted the same day, and a copy with an altered statement was rejected.

These results of the papers are outside the Lean proofs, besides the computed values and the theorems quoted from
others:

| Library | Not proved in Lean |
|---|---|
| `DerangementPowers` | The main theorem, a computation up to 100000: Lean proves the sieve |
| `DetlefsCongruences` | The main theorem, a computation up to 10^7: Lean proves the sieve |
| `SquareWithoutZeros` | The main theorem, the computed value a(7), and the three conditions on the rows, used by two of the programs |
| `HamiltonianLoops` | The formula for `h(n)` as a sum over the graphs on `n - 1` vertices |
| `OneTriangle` | The formula over the graphs without triangles on `n - 3` vertices |
| `ConvexPentagons` | The result of the search, which is a hypothesis of the five theorems |
| `ForcedFormula` | The values of `A`, `F` and `N` |
| `ForciblyConnectedOrder` | The ten common values of Theorem 4 |
| `ForciblyBiconnected` | The counts for `n` other than 8 and 9 |
| `KimberlingHardCount` | The figures for 3000 steps |
| `EntanglementAssistedCodes` | The theorem of Brun, Devetak and Hsieh and the comparison with the known codes |
| `ZeilbergerUnfairBet` | The asymptotic formula of Janson, Nica and Segert |
| `RightTriangles` | The lemma on the extent as a separate statement, and the expressions of `b_k` and `c_k` |
| `GraphicalPartitionsFormula` | The bound for the proportion of exceptions |
| `ForcedSplits` | The bound for the number of parts of `B` |
| `ConnectedGraphicalPartitions` | The corollary with the Erdős–Gallai inequalities |

Comparator does not say whether the definitions mean what the paper says, only that both files have the same ones.
