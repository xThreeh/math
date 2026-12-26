import HamiltonSquares.Family

namespace HamiltonSquares

/-! # The family `17 q` -/

def thr17 : Thread 17 where
  nxt := (![14, 7, 5, 4, 8, 13, 16, 3, 0, 6, 9, 15, 10, 11, 2, 12, 1] : Fin 17 → Fin 17)
  prv := (![8, 16, 14, 7, 3, 2, 9, 1, 4, 10, 12, 13, 15, 5, 0, 11, 6] : Fin 17 → Fin 17)
  stp := (![-2, 0, 1, 1, -2, 0, 0, 1, -2, 8, -8, 8, 8, -8, -2, -8, 4] : Fin 17 → ℤ)

def one17 : List (Cyc 17) := [⟨0, (![16] : Fin 1 → Fin 17)⟩,
    ⟨4, (![0, 6, 15, 7, 10] : Fin 5 → Fin 17)⟩,
    ⟨2, (![4, 5, 14] : Fin 3 → Fin 17)⟩,
    ⟨0, (![8] : Fin 1 → Fin 17)⟩]
def two17 : List (Cyc 17) := [⟨0, (![7] : Fin 1 → Fin 17)⟩,
    ⟨0, (![11] : Fin 1 → Fin 17)⟩]
def four17 : List (Cyc 17) := [⟨0, (![13] : Fin 1 → Fin 17)⟩,
    ⟨2, (![0, 6, 16] : Fin 3 → Fin 17)⟩,
    ⟨4, (![1, 7, 10, 3, 9] : Fin 5 → Fin 17)⟩]
def rest17 : List (Cyc 17) := [⟨2, (![0, 2, 15] : Fin 3 → Fin 17)⟩,
    ⟨4, (![1, 8, 14, 6, 10] : Fin 5 → Fin 17)⟩,
    ⟨2, (![3, 4, 9] : Fin 3 → Fin 17)⟩,
    ⟨4, (![5, 13, 12, 11, 16] : Fin 5 → Fin 17)⟩,
    ⟨0, (![7] : Fin 1 → Fin 17)⟩]

set_option maxRecDepth 100000 in
theorem cert17 : Cert thr17 (-1) one17 two17 four17 rest17 where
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

/-- **Theorem.** `K_{17q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 17 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_17_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 17)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (17 * q) :=
  cert17.sqDec hp h11 hq h4

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_17_mul
