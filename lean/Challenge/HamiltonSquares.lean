import Mathlib

section

open Equiv Finset

namespace HamiltonSquares

/-- `N` points are split into squares of Hamilton cycles: `k` cyclic orders `h i` of all the points,
and every pair of distinct points is at distance 1 or 2 in exactly one place of exactly one order. -/
def SqDec (N : ℕ) : Prop :=
  ∃ (k : ℕ) (h : Fin k → ZMod N → ZMod N), (∀ i, Function.Bijective (h i)) ∧
    ∀ a b : ZMod N, a ≠ b →
      ∃! p : Fin k × ZMod N × Fin 2,
        s(h p.1 p.2.1, h p.1 (p.2.1 + 1 + (p.2.2.val : ZMod N))) = s(a, b)

variable {V U : Type*}

end HamiltonSquares

end

section

open Equiv Finset

namespace HamiltonSquares

/-- **Theorem.** If `K_n` splits into squares of Hamilton cycles and `n ≥ 9`, so does `K_{13n}`. -/
theorem sqDec_mul13 {n : ℕ} (h9 : 9 ≤ n) (h : SqDec n) : SqDec (13 * n) := by
  sorry

/-- **Corollary.** Every power of 13 works, so infinitely many composite orders do. -/
theorem sqDec_13_pow (r : ℕ) : SqDec (13 ^ (r + 1)) := by
  sorry

end HamiltonSquares

end

section

open Equiv Finset

namespace HamiltonSquares

/-- **Theorem.** If `K_n` splits into squares of Hamilton cycles, `n ≥ 9` and 17 does not divide `n`,
so does `K_{17n}`. -/
theorem sqDec_mul17 {n : ℕ} (h9 : 9 ≤ n) (h17 : ¬ 17 ∣ n) (h : SqDec n) : SqDec (17 * n) := by
  sorry

end HamiltonSquares

end

section

open Equiv Finset

namespace HamiltonSquares

/-- **Theorem.** If `K_n` splits into squares of Hamilton cycles, `n ≥ 9` and 29 does not divide `n`,
so does `K_{29n}`. -/
theorem sqDec_mul29 {n : ℕ} (h9 : 9 ≤ n) (h29 : ¬ 29 ∣ n) (h : SqDec n) : SqDec (29 * n) := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

/-- **Theorem.** `K_{21q}` splits into squares of Hamilton cycles for every prime `q ≥ 23` that does
not divide 21 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_21_mul {q : ℕ} (hp : q.Prime) (h23 : 23 ≤ q) (hq : q.Coprime 21)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (21 * q) := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

/-- **Theorem.** `K_{9q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 9 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_9_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 9)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (9 * q) := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

/-- **Theorem.** `K_{13q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 13 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_13_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 13)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (13 * q) := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

/-- **Theorem.** `K_{17q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 17 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_17_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 17)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (17 * q) := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

/-- **Theorem.** `K_{25q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 25 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_25_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 25)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (25 * q) := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

/-- **Theorem.** `K_{29q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 29 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_29_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 29)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (29 * q) := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

/-- **Theorem.** `K_{37q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 37 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_37_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 37)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (37 * q) := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

/-- The two examples of the notes: `K_6409`, `6409 = 13 · 17 · 29`, and `K_1989`,
`1989 = 9 · 17 · 13`. -/
theorem sqDec_6409 : SqDec 6409 := by
  sorry

theorem sqDec_1989 : SqDec 1989 := by
  sorry

end HamiltonSquares

end
