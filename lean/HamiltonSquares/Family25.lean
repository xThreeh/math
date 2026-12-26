import HamiltonSquares.Family

namespace HamiltonSquares

/-! # The family `25 q` -/

def thr25 : Thread 25 where
  nxt := (![19, 12, 3, 14, 24, 21, 2, 18, 1, 0, 16, 6, 22, 7, 10, 4, 9, 11, 8, 23, 13, 20, 17, 15, 5] : Fin 25 → Fin 25)
  prv := (![9, 8, 6, 2, 15, 24, 11, 13, 18, 16, 14, 17, 1, 20, 3, 23, 10, 22, 7, 0, 21, 5, 12, 19, 4] : Fin 25 → Fin 25)
  stp := (![4, -1, -8, 8, -1, 1, 4, 1, -1, 0, 8, 0, 0, -2, -8, 2, -8, 8, 1, 0, -2, 1, -8, -2, -1] : Fin 25 → ℤ)

def one25 : List (Cyc 25) := [⟨2, (![0, 2, 3] : Fin 3 → Fin 25)⟩,
    ⟨2, (![10, 6, 13] : Fin 3 → Fin 25)⟩,
    ⟨2, (![1, 17, 21] : Fin 3 → Fin 25)⟩,
    ⟨2, (![12, 22, 23] : Fin 3 → Fin 25)⟩,
    ⟨0, (![18] : Fin 1 → Fin 25)⟩]
def two25 : List (Cyc 25) := [⟨2, (![0, 12, 17] : Fin 3 → Fin 25)⟩]
def four25 : List (Cyc 25) := [⟨2, (![0, 18, 22] : Fin 3 → Fin 25)⟩,
    ⟨2, (![5, 7, 20] : Fin 3 → Fin 25)⟩,
    ⟨2, (![15, 6, 11] : Fin 3 → Fin 25)⟩,
    ⟨2, (![1, 2, 8] : Fin 3 → Fin 25)⟩,
    ⟨2, (![9, 14, 24] : Fin 3 → Fin 25)⟩]
def rest25 : List (Cyc 25) := [⟨2, (![0, 3, 21] : Fin 3 → Fin 25)⟩,
    ⟨2, (![5, 9, 11] : Fin 3 → Fin 25)⟩,
    ⟨2, (![10, 17, 19] : Fin 3 → Fin 25)⟩,
    ⟨2, (![15, 16, 22] : Fin 3 → Fin 25)⟩,
    ⟨2, (![20, 2, 23] : Fin 3 → Fin 25)⟩,
    ⟨2, (![1, 7, 8] : Fin 3 → Fin 25)⟩,
    ⟨2, (![4, 6, 13] : Fin 3 → Fin 25)⟩,
    ⟨2, (![12, 14, 18] : Fin 3 → Fin 25)⟩,
    ⟨0, (![24] : Fin 1 → Fin 25)⟩]

set_option maxRecDepth 100000 in
theorem cert25 : Cert thr25 (-4) one25 two25 four25 rest25 where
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

/-- **Theorem.** `K_{25q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 25 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_25_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 25)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (25 * q) :=
  cert25.sqDec hp h11 hq h4

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_25_mul
