import HamiltonSquares.Family

namespace HamiltonSquares

/-! # The family `9 q` -/

def thr9 : Thread 9 where
  nxt := (![4, 7, 3, 1, 5, 8, 2, 0, 6] : Fin 9 → Fin 9)
  prv := (![7, 3, 6, 2, 0, 4, 8, 1, 5] : Fin 9 → Fin 9)
  stp := (![0, -1, 4, 0, -8, 0, 4, 1, -2] : Fin 9 → ℤ)

def one9 : List (Cyc 9) := [⟨4, (![0, 4, 1, 8, 7] : Fin 5 → Fin 9)⟩]
def two9 : List (Cyc 9) := [⟨0, (![1] : Fin 1 → Fin 9)⟩]
def four9 : List (Cyc 9) := [⟨4, (![0, 3, 6, 4, 7] : Fin 5 → Fin 9)⟩]
def rest9 : List (Cyc 9) := [⟨2, (![0, 6, 8] : Fin 3 → Fin 9)⟩,
    ⟨4, (![3, 1, 2, 7, 4] : Fin 5 → Fin 9)⟩,
    ⟨0, (![5] : Fin 1 → Fin 9)⟩]

set_option maxRecDepth 100000 in
theorem cert9 : Cert thr9 (-2) one9 two9 four9 rest9 where
  thread := by decide +kernel
  adv := by decide +kernel
  cyc := by decide +kernel
  count := by decide +kernel
  d0 := by decide +kernel
  d1 := by decide +kernel
  d2 := by decide +kernel
  d4 := by decide +kernel
  d8 := by decide +kernel
  full := by decide +kernel

/-- **Theorem.** `K_{9q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 9 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_9_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 9)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (9 * q) :=
  cert9.sqDec hp h11 hq h4

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_9_mul
