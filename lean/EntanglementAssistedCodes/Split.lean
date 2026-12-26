import EntanglementAssistedCodes.Basic

/-! One step of the search `go`, so that a long search can be checked as many short theorems.
The kernel frees its memory after each theorem. -/

namespace EaCodes

theorem go_step {r D P : Nat} {CX CZ : Nat → Pauli} {k j hx hz w x₁ z₁ x₂ z₂ x₃ z₃ : Nat}
    (hP : Nat.ble P (w + 1) = false)
    (e : (Nat.beq x₁ (hx ^^^ (CX j).1) && Nat.beq z₁ (hz ^^^ (CX j).2) &&
      Nat.beq x₂ (hx ^^^ (CZ j).1) && Nat.beq z₂ (hz ^^^ (CZ j).2) &&
      Nat.beq x₃ (hx ^^^ (CX j).1 ^^^ (CZ j).1) &&
      Nat.beq z₃ (hz ^^^ (CX j).2 ^^^ (CZ j).2)) = true)
    (h₀ : go r D P CX CZ k (j + 1) hx hz w = true)
    (h₁ : go r D P CX CZ k (j + 1) x₁ z₁ (w + 1) = true)
    (h₂ : go r D P CX CZ k (j + 1) x₂ z₂ (w + 1) = true)
    (h₃ : go r D P CX CZ k (j + 1) x₃ z₃ (w + 1) = true) :
    go r D P CX CZ (k + 1) j hx hz w = true := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at e
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := e
  subst e1 e2 e3 e4 e5 e6
  simp only [go, hP, force_eq, h₀, h₁, h₂, h₃, Bool.cond_false, Bool.and_self]

end EaCodes
