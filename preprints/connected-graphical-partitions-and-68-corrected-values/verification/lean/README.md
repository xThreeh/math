# Connected graphical partitions: Lean proof

Lean 4 (v4.33.1) with Mathlib (v4.33.1). To check it, install Lean and run in this folder:

    lake exe cache get
    lake build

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
