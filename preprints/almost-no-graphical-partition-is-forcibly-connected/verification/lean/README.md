# Almost no graphical partition is forcibly connected: Lean proof

Lean 4 (v4.33.1) with Mathlib (v4.33.1). To check it, install Lean and run in this folder:

    lake exe cache get
    lake build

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
