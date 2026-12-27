import HamiltonSquares.Family6

namespace HamiltonSquares

/-! # The family `21 q`, with six levels -/

def thr21 : Thread 21 where
  nxt := (![13, 18, 14, 15, 19, 6, 2, 1, 5, 20, 11, 16, 8, 10, 7, 17, 12, 4, 9, 0, 3] : Fin 21 → Fin 21)
  prv := (![19, 7, 6, 20, 17, 8, 5, 14, 12, 18, 13, 10, 16, 0, 2, 3, 11, 15, 1, 4, 9] : Fin 21 → Fin 21)
  stp := (![0, 32, 1, 2, 0, 2, -2, -32, -1, 1, 0, 16, -1, -32, 0, 0, 0, 4, 0, 8, -2] : Fin 21 → ℤ)

def one21 : List (Cyc 21) := [⟨2, (![0, 16, 18] : Fin 3 → Fin 21)⟩,
    ⟨2, (![7, 1, 14] : Fin 3 → Fin 21)⟩,
    ⟨2, (![9, 15, 17] : Fin 3 → Fin 21)⟩,
    ⟨0, (![10] : Fin 1 → Fin 21)⟩,
    ⟨0, (![20] : Fin 1 → Fin 21)⟩]
def two21 : List (Cyc 21) := [⟨2, (![6, 9, 10] : Fin 3 → Fin 21)⟩,
    ⟨0, (![2] : Fin 1 → Fin 21)⟩]
def four21 : List (Cyc 21) := [⟨2, (![0, 1, 6] : Fin 3 → Fin 21)⟩,
    ⟨2, (![3, 5, 9] : Fin 3 → Fin 21)⟩,
    ⟨2, (![7, 11, 13] : Fin 3 → Fin 21)⟩,
    ⟨2, (![12, 14, 18] : Fin 3 → Fin 21)⟩,
    ⟨0, (![17] : Fin 1 → Fin 21)⟩,
    ⟨0, (![20] : Fin 1 → Fin 21)⟩]
def eight21 : List (Cyc 21) := [⟨2, (![0, 4, 10] : Fin 3 → Fin 21)⟩,
    ⟨0, (![16] : Fin 1 → Fin 21)⟩]
def sixteen21 : List (Cyc 21) := [⟨2, (![0, 7, 15] : Fin 3 → Fin 21)⟩,
    ⟨2, (![3, 9, 17] : Fin 3 → Fin 21)⟩,
    ⟨2, (![12, 13, 18] : Fin 3 → Fin 21)⟩,
    ⟨2, (![2, 16, 19] : Fin 3 → Fin 21)⟩,
    ⟨0, (![8] : Fin 1 → Fin 21)⟩,
    ⟨0, (![20] : Fin 1 → Fin 21)⟩]
def rest21 : List (Cyc 21) := [⟨2, (![0, 7, 16] : Fin 3 → Fin 21)⟩,
    ⟨2, (![3, 6, 11] : Fin 3 → Fin 21)⟩,
    ⟨2, (![9, 12, 20] : Fin 3 → Fin 21)⟩,
    ⟨2, (![14, 1, 17] : Fin 3 → Fin 21)⟩,
    ⟨2, (![15, 4, 18] : Fin 3 → Fin 21)⟩,
    ⟨0, (![2] : Fin 1 → Fin 21)⟩,
    ⟨2, (![5, 8, 19] : Fin 3 → Fin 21)⟩,
    ⟨0, (![10] : Fin 1 → Fin 21)⟩,
    ⟨0, (![13] : Fin 1 → Fin 21)⟩]

set_option maxRecDepth 100000 in
theorem cert21 : Cert6 thr21 (-4) 10 21 one21 two21 four21 eight21 sixteen21 rest21 where
  thread := by decide +kernel
  adv := by decide +kernel
  cyc := by decide +kernel
  count := by decide +kernel
  d0 := by decide +kernel
  d1 := by decide +kernel
  d2 := by decide +kernel
  d4 := by decide +kernel
  d8 := by decide +kernel
  d16 := by decide +kernel
  d32 := by decide +kernel
  full := by decide +kernel

/-- **Theorem.** `K_{21q}` splits into squares of Hamilton cycles for every prime `q ≥ 23` that does
not divide 21 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_21_mul {q : ℕ} (hp : q.Prime) (h23 : 23 ≤ q) (hq : q.Coprime 21)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (21 * q) :=
  cert21.sqDec hp h23 (by omega) hq h4

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_21_mul
