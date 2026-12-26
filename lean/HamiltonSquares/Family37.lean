import HamiltonSquares.Family

namespace HamiltonSquares

/-! # The family `37 q` -/

def thr37 : Thread 37 where
  nxt := (![10, 4, 11, 1, 5, 16, 23, 31, 24, 36, 29, 26, 18, 12, 35, 6, 21, 13, 30, 32, 3, 14, 0, 2, 34, 33, 17, 8, 20, 9, 22, 28, 7, 15, 19, 25, 27] : Fin 37 → Fin 37)
  prv := (![22, 3, 23, 20, 1, 4, 15, 32, 27, 29, 0, 2, 13, 17, 21, 33, 5, 26, 12, 34, 28, 16, 30, 6, 8, 35, 11, 36, 31, 10, 18, 7, 19, 25, 24, 14, 9] : Fin 37 → Fin 37)
  stp := (![-8, 1, -8, -1, -2, -2, 0, -4, -8, 4, 0, 0, 0, 1, 1, 1, 2, 0, -2, 0, 2, -1, 4, 8, 8, 2, -1, 8, 0, -4, 4, 8, 8, -2, -8, -2, -8] : Fin 37 → ℤ)

def one37 : List (Cyc 37) := [⟨0, (![23] : Fin 1 → Fin 37)⟩,
    ⟨2, (![0, 6, 15] : Fin 3 → Fin 37)⟩,
    ⟨2, (![1, 10, 22] : Fin 3 → Fin 37)⟩,
    ⟨2, (![4, 29, 30] : Fin 3 → Fin 37)⟩,
    ⟨2, (![11, 16, 24] : Fin 3 → Fin 37)⟩,
    ⟨0, (![12] : Fin 1 → Fin 37)⟩,
    ⟨0, (![14] : Fin 1 → Fin 37)⟩,
    ⟨2, (![17, 20, 34] : Fin 3 → Fin 37)⟩,
    ⟨0, (![19] : Fin 1 → Fin 37)⟩,
    ⟨0, (![25] : Fin 1 → Fin 37)⟩]
def two37 : List (Cyc 37) := [⟨2, (![2, 7, 30] : Fin 3 → Fin 37)⟩,
    ⟨2, (![16, 29, 31] : Fin 3 → Fin 37)⟩]
def four37 : List (Cyc 37) := [⟨0, (![18] : Fin 1 → Fin 37)⟩,
    ⟨2, (![2, 4, 33] : Fin 3 → Fin 37)⟩,
    ⟨2, (![3, 26, 28] : Fin 3 → Fin 37)⟩,
    ⟨2, (![5, 6, 17] : Fin 3 → Fin 37)⟩,
    ⟨0, (![7] : Fin 1 → Fin 37)⟩,
    ⟨2, (![11, 30, 31] : Fin 3 → Fin 37)⟩,
    ⟨2, (![14, 16, 24] : Fin 3 → Fin 37)⟩,
    ⟨2, (![22, 34, 35] : Fin 3 → Fin 37)⟩]
def rest37 : List (Cyc 37) := [⟨2, (![0, 5, 13] : Fin 3 → Fin 37)⟩,
    ⟨2, (![1, 3, 33] : Fin 3 → Fin 37)⟩,
    ⟨2, (![2, 18, 22] : Fin 3 → Fin 37)⟩,
    ⟨2, (![4, 11, 21] : Fin 3 → Fin 37)⟩,
    ⟨2, (![6, 24, 29] : Fin 3 → Fin 37)⟩,
    ⟨2, (![7, 16, 31] : Fin 3 → Fin 37)⟩,
    ⟨2, (![8, 14, 25] : Fin 3 → Fin 37)⟩,
    ⟨2, (![9, 10, 19] : Fin 3 → Fin 37)⟩,
    ⟨2, (![12, 32, 36] : Fin 3 → Fin 37)⟩,
    ⟨2, (![15, 30, 34] : Fin 3 → Fin 37)⟩,
    ⟨2, (![17, 20, 26] : Fin 3 → Fin 37)⟩,
    ⟨2, (![23, 28, 35] : Fin 3 → Fin 37)⟩,
    ⟨0, (![27] : Fin 1 → Fin 37)⟩]

set_option maxRecDepth 100000 in
theorem cert37 : Cert thr37 (1) one37 two37 four37 rest37 where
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

/-- **Theorem.** `K_{37q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 37 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_37_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 37)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (37 * q) :=
  cert37.sqDec hp h11 hq h4

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_37_mul
