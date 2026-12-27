import HamiltonSquares.Family

namespace HamiltonSquares

/-! # The family `29 q` -/

def thr29 : Thread 29 where
  nxt := (![28, 14, 4, 0, 26, 6, 2, 27, 19, 8, 13, 3, 5, 12, 24, 18, 15, 1, 25, 22, 9, 7, 11, 17, 10, 20, 16, 23, 21] : Fin 29 → Fin 29)
  prv := (![3, 17, 6, 11, 2, 12, 5, 21, 9, 20, 24, 22, 13, 10, 1, 16, 26, 23, 15, 8, 25, 28, 19, 27, 14, 18, 4, 7, 0] : Fin 29 → Fin 29)
  stp := (![2, 0, 8, 0, -8, -1, 0, 0, 4, 0, -1, -8, 1, -1, 1, 8, -8, 4, 0, -2, 2, -4, 4, -8, 0, -1, 8, 8, -4] : Fin 29 → ℤ)

def one29 : List (Cyc 29) := [⟨0, (![24] : Fin 1 → Fin 29)⟩,
    ⟨2, (![0, 15, 20] : Fin 3 → Fin 29)⟩,
    ⟨2, (![2, 8, 21] : Fin 3 → Fin 29)⟩,
    ⟨2, (![4, 7, 9] : Fin 3 → Fin 29)⟩,
    ⟨0, (![6] : Fin 1 → Fin 29)⟩,
    ⟨0, (![12] : Fin 1 → Fin 29)⟩,
    ⟨2, (![14, 16, 17] : Fin 3 → Fin 29)⟩,
    ⟨0, (![18] : Fin 1 → Fin 29)⟩,
    ⟨0, (![19] : Fin 1 → Fin 29)⟩]
def two29 : List (Cyc 29) := [⟨2, (![3, 5, 22] : Fin 3 → Fin 29)⟩]
def four29 : List (Cyc 29) := [⟨0, (![9] : Fin 1 → Fin 29)⟩,
    ⟨2, (![0, 15, 28] : Fin 3 → Fin 29)⟩,
    ⟨2, (![1, 4, 16] : Fin 3 → Fin 29)⟩,
    ⟨0, (![2] : Fin 1 → Fin 29)⟩,
    ⟨2, (![3, 6, 20] : Fin 3 → Fin 29)⟩,
    ⟨2, (![5, 17, 24] : Fin 3 → Fin 29)⟩,
    ⟨0, (![12] : Fin 1 → Fin 29)⟩,
    ⟨0, (![21] : Fin 1 → Fin 29)⟩]
def rest29 : List (Cyc 29) := [⟨2, (![0, 4, 12] : Fin 3 → Fin 29)⟩,
    ⟨2, (![1, 10, 18] : Fin 3 → Fin 29)⟩,
    ⟨2, (![2, 15, 20] : Fin 3 → Fin 29)⟩,
    ⟨2, (![3, 17, 21] : Fin 3 → Fin 29)⟩,
    ⟨2, (![5, 13, 24] : Fin 3 → Fin 29)⟩,
    ⟨2, (![6, 8, 26] : Fin 3 → Fin 29)⟩,
    ⟨2, (![7, 19, 23] : Fin 3 → Fin 29)⟩,
    ⟨2, (![9, 14, 22] : Fin 3 → Fin 29)⟩,
    ⟨2, (![11, 16, 28] : Fin 3 → Fin 29)⟩,
    ⟨0, (![25] : Fin 1 → Fin 29)⟩,
    ⟨0, (![27] : Fin 1 → Fin 29)⟩]

set_option maxRecDepth 100000 in
theorem cert29 : Cert thr29 (4) one29 two29 four29 rest29 where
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

/-- **Theorem.** `K_{29q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 29 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_29_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 29)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (29 * q) :=
  cert29.sqDec hp h11 hq h4

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_29_mul
