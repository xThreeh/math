# Lean proofs

The proofs of the collection are one project in Lean 4 (v4.33.1) with Mathlib (v4.33.1). To check them all,
install Lean and run in this folder:

```sh
lake exe cache get
lake build
```

Each manuscript with a Lean proof has its own library, and no library imports another.
`lake build` followed by the name of a library checks only that one.

## `ConnectedGraphicalPartitions`

Proof for [Connected graphical partitions of 2*n* for *n* ≤ 36](../preprints/connected-graphical-partitions-of-2n-for-n-up-to-36/README.md).

The build prints the axioms of the final theorem, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

| Theorem | Statement |
|---|---|
| `connGraphical_iff` | For `n ≥ 1`, a graphical partition of `2n` is connected graphical if and only if it has at most `n + 1` parts |

`Criterion.lean` has the definitions and the proof. The Erdős–Gallai criterion and the computed values
are not part of it.

## `GraphicalPartitionsFormula`

Proof for [A formula for connected graphical partitions and 68 corrected values of the number of graphical partitions](../preprints/connected-graphical-partitions-and-68-corrected-values/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

| Theorem | Statement |
|---|---|
| `card_graphical` | For `n ≥ 1`, the graphical partitions of `2n` are the connected graphical ones and `p(0) + ... + p(n-2)` more (A000569, A320921, A000070) |
| `connGraphical_iff` | For `n ≥ 1`, a graphical partition of `2n` is connected graphical if and only if it has at most `n + 1` parts |
| `exists_forest` | Positive integers with sum `2n`, at least `n + 1` of them, are the degrees of a forest |
| `card_many_parts` | The partitions of `2n` with at least `n + 2` parts are `p(0) + ... + p(n-2)` |

`Basic.lean` has the count of partitions and `Connected.lean` the definitions and the part about graphs.
The asymptotic bound for the proportion of exceptions, the Erdős–Gallai criterion and the tables of
values are not part of this proof.

## `ForciblyConnected`

Used in:

- [Almost no graphical partition is forcibly connected](../preprints/almost-no-graphical-partition-is-forcibly-connected/README.md)

The build prints the statements of the final theorems and the axioms they rest on, which are the
three standard ones of Lean (`propext`, `Classical.choice`, `Quot.sound`).

| File | Content |
|---|---|
| `Combinatorics.lean` | Definitions, first inequality, critical partitions, the injections, the weight bound |
| `Boltzmann.lean` | Counting partitions with small gaps and with a small Durfee square |
| `Estimates.lean` | Bounds for the products that appear in the count |
| `Main.lean` | The theorem, `F(n)/A(n) → 0` and `A(n-1)/A(n) → 1` |
| `Axioms.lean` | Prints the final statements and their axioms |

Four published results are hypotheses of the final theorems, not proved here:

- `NashWilliams`: the Nash-Williams form of the Erdős–Gallai theorem (Rousseau and Ali 1995).
- `HardyRamanujan`: `p(N) ~ exp(π√(2N/3)) / (4√3 N)`.
- `PartitionDifference`: `p(N) - p(N-1) ~ π/√(6N) · p(N)` (Erdős and Richmond 1993, p. 59).
- `ErdosRichmond`: `A(n) ≥ p(2n) - p(2n-1)` (Erdős and Richmond 1993).

The first inequality, `F(n) + A(n-1) ≤ A(n)` for `n ≥ 2` (`F_add_le`), uses none of them.
Section 4 of the note uses the asymptotic value of `∏ 1/(1 - x^k)`. The Lean proof uses instead
the bound `∏ 1/(1 - x^k) ≤ exp(π²/(6α))`, which is enough.
