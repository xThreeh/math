import HamiltonSquares.Main
import HamiltonSquares.Mask

/-! From the checked tables of the files `Cycles<n>.lean` to the definition `SqDec`. -/

open Equiv

namespace HamiltonSquares

theorem addRight_one_pow {N : ℕ} (j : ℕ) (u : ZMod N) :
    ((Equiv.addRight (1 : ZMod N)) ^ j) u = u + j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Perm.mul_apply, ih]; simp; ring

theorem trans_addRight_one {N : ℕ} [NeZero N] : Trans (Equiv.addRight (1 : ZMod N)) := by
  intro u v
  exact ⟨(v - u).val, by rw [addRight_one_pow, ZMod.natCast_zmod_val]; ring⟩

/-- A bit of `mask` is `u` or a neighbour of `u`. -/
theorem of_testBit_mask {cyc pos : ℕ → ℕ → ℕ} {N u v : ℕ} : ∀ k, (mask cyc pos N u k).testBit v = true →
    v = u ∨ ∃ s < k, ∃ d, (d = 1 ∨ d = 2 ∨ d = N - 2 ∨ d = N - 1) ∧ cyc s ((pos s u + d) % N) = v
  | 0, h => by
    rw [mask, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    have h' : u = v := by simpa using h
    exact .inl h'.symm
  | s + 1, h => by
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | (h | h) | h | h
    · rcases of_testBit_mask s h with h | ⟨t, ht, h⟩
      · exact .inl h
      · exact .inr ⟨t, by omega, h⟩
    · exact .inr ⟨s, by omega, 1, by simp, h⟩
    · exact .inr ⟨s, by omega, 2, by simp, h⟩
    · exact .inr ⟨s, by omega, N - 2, by simp, h⟩
    · exact .inr ⟨s, by omega, N - 1, by simp, h⟩

/-- If `cyc s` and `pos s` are inverse and the neighbours of each vertex are all the others, then `N` splits in the
sense of `SqDec`. The `4 k = N - 1` neighbours of a vertex are then different, so no edge is used twice. -/
theorem sqDec_of_tables {N k : ℕ} (hN : 5 ≤ N) (hk : 4 * k + 1 = N) (cyc pos : ℕ → ℕ → ℕ)
    (ham : ∀ s < k, ∀ v < N, pos s v < N ∧ cyc s v < N ∧ cyc s (pos s v) = v ∧ pos s (cyc s v) = v)
    (full : ∀ u < N, mask cyc pos N u k = 2 ^ N - 1) : SqDec N := by
  have : NeZero N := ⟨by omega⟩
  let e : Fin k → (ZMod N ≃ ZMod N) := fun s =>
    { toFun := fun i => (cyc s i.val : ZMod N)
      invFun := fun v => (pos s v.val : ZMod N)
      left_inv := fun i => by
        obtain ⟨_, h2, _, h4⟩ := ham s s.2 i.val (ZMod.val_lt i)
        simp only [ZMod.val_natCast_of_lt h2, h4, ZMod.natCast_zmod_val]
      right_inv := fun v => by
        obtain ⟨h1, _, h3, _⟩ := ham s s.2 v.val (ZMod.val_lt v)
        simp only [ZMod.val_natCast_of_lt h1, h3, ZMod.natCast_zmod_val] }
  refine Dec.sqDec (V := ZMod N) (by omega) (ZMod.card N)
    ⟨k, fun s => (e s).permCongr (Equiv.addRight 1), by rw [ZMod.card]; exact hk,
      fun s => trans_addRight_one.conj (e s), ?_⟩
  intro u v huv
  have bit : (mask cyc pos N u.val k).testBit v.val = true := by
    rw [full _ (ZMod.val_lt u), Nat.testBit_two_pow_sub_one]; simpa using ZMod.val_lt v
  rcases of_testBit_mask k bit with h | ⟨s, hs, d, hd, hv⟩
  · exact absurd (ZMod.val_injective N h).symm huv
  refine ⟨⟨s, hs⟩, Near.conj _ ?_⟩
  have hp : pos s v.val = (pos s u.val + d) % N := by
    rw [← hv]; exact (ham s hs _ (Nat.mod_lt _ (by omega))).2.2.2
  have hN0 : ((N : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
  have key : (pos s v.val : ZMod N) = pos s u.val + d := by rw [hp, ZMod.natCast_mod]; push_cast; ring
  show Near _ (pos s u.val : ZMod N) (pos s v.val : ZMod N)
  unfold Near
  simp only [Equiv.coe_addRight]
  rcases hd with h | h | h | h
  · left; rw [key, h]; push_cast; ring
  · right; left; rw [key, h]; push_cast; ring
  · right; right; right
    rw [key, h, Nat.cast_sub (by omega), hN0]; push_cast; ring
  · right; right; left
    rw [key, h, Nat.cast_sub (by omega), hN0]; push_cast; ring

end HamiltonSquares
