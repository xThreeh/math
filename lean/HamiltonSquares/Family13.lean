import HamiltonSquares.Family

namespace HamiltonSquares

/-! # The family `13 q` -/

def thr13 : Thread 13 where
  nxt := (![4, 6, 8, 10, 9, 7, 5, 3, 11, 1, 12, 0, 2] : Fin 13 → Fin 13)
  prv := (![11, 9, 12, 7, 0, 6, 1, 5, 2, 4, 3, 8, 10] : Fin 13 → Fin 13)
  stp := (![4, 0, 1, 0, -2, 8, 0, -8, 0, 1, -2, 4, -2] : Fin 13 → ℤ)

def one13 : List (Cyc 13) := [⟨0, (![8] : Fin 1 → Fin 13)⟩,
    ⟨4, (![0, 7, 11, 2, 12] : Fin 5 → Fin 13)⟩,
    ⟨0, (![1] : Fin 1 → Fin 13)⟩]
def two13 : List (Cyc 13) := [⟨0, (![6] : Fin 1 → Fin 13)⟩]
def four13 : List (Cyc 13) := [⟨0, (![6] : Fin 1 → Fin 13)⟩,
    ⟨4, (![0, 3, 10, 1, 7] : Fin 5 → Fin 13)⟩,
    ⟨0, (![9] : Fin 1 → Fin 13)⟩,
    ⟨0, (![11] : Fin 1 → Fin 13)⟩]
def rest13 : List (Cyc 13) := [⟨4, (![0, 2, 6, 3, 10] : Fin 5 → Fin 13)⟩,
    ⟨6, (![1, 4, 7, 12, 5, 9, 11] : Fin 7 → Fin 13)⟩,
    ⟨0, (![8] : Fin 1 → Fin 13)⟩]

set_option maxRecDepth 100000 in
theorem cert13 : Cert thr13 (4) one13 two13 four13 rest13 where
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

/-- **Theorem.** `K_{13q}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide 13 and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_13_mul {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime 13)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (13 * q) :=
  cert13.sqDec hp h11 hq h4

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_13_mul
