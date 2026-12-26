import Mathlib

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

def Trans (σ : Perm V) : Prop := ∀ u v, ∃ j : ℕ, (σ ^ j) u = v

def Near (σ : Perm V) (u v : V) : Prop := σ u = v ∨ σ (σ u) = v ∨ σ v = u ∨ σ (σ v) = u

theorem Near.symm {σ : Perm V} {u v : V} (h : Near σ u v) : Near σ v u := by
  unfold Near at *; tauto

/-- The same thing with successor maps and a count instead of uniqueness. -/
def Dec (V : Type*) [Fintype V] : Prop :=
  ∃ (k : ℕ) (S : Fin k → Perm V), 4 * k + 1 = Fintype.card V ∧ (∀ i, Trans (S i)) ∧
    ∀ u v, u ≠ v → ∃ i, Near (S i) u v

theorem conj_pow (e : V ≃ U) (σ : Perm V) (j : ℕ) (u : U) :
    ((e.permCongr σ) ^ j) u = e ((σ ^ j) (e.symm u)) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih => rw [pow_succ, Perm.mul_apply, ih, pow_succ, Perm.mul_apply]; simp

theorem Trans.conj {σ : Perm V} (h : Trans σ) (e : V ≃ U) : Trans (e.permCongr σ) := by
  intro u v
  obtain ⟨j, hj⟩ := h (e.symm u) (e.symm v)
  exact ⟨j, by rw [conj_pow, hj]; simp⟩

theorem Near.conj {σ : Perm V} (e : V ≃ U) {u v : U} (h : Near σ (e.symm u) (e.symm v)) :
    Near (e.permCongr σ) u v := by
  unfold Near at *
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases h with h | h | h | h <;> simp [h]

theorem val_succ {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : ZMod n) :
    (c + 1).val = if c.val + 1 = n then 0 else c.val + 1 := by
  have : Fact (1 < n) := ⟨hn⟩
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one n
  have h2 := ZMod.val_lt c
  rw [ZMod.val_add, h1]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- A transitive permutation of `n` points is the shift of `ZMod n`. -/
theorem Trans.coord [Fintype V] {σ : Perm V} (h : Trans σ) {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hc : Fintype.card V = n) : ∃ e : ZMod n ≃ V, ∀ x, e (x + 1) = σ (e x) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v0 : V := Classical.arbitrary V
  have hp : (σ ^ n) v0 = v0 := by
    have h1 := MulAction.minimalPeriod_eq_card (a := σ) (b := v0)
    have h2 : MulAction.orbit (Subgroup.zpowers σ) v0 = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := h v0 v
      exact ⟨⟨σ ^ j, Subgroup.npow_mem_zpowers σ j⟩, hj⟩
    have h3 : Function.minimalPeriod (σ • ·) v0 = n := by
      rw [h1, ← Nat.card_eq_fintype_card, h2, ← hc, Nat.card_univ, Nat.card_eq_fintype_card]
    have h4 := Function.isPeriodicPt_minimalPeriod (σ • ·) v0
    rw [h3] at h4
    have h5 : (fun x => σ • x)^[n] v0 = v0 := h4
    rw [smul_iterate] at h5
    exact h5
  have hq : ∀ q, (σ ^ (n * q)) v0 = v0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hp, ih]
  let f : ZMod n → V := fun x => (σ ^ x.val) v0
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨j, hj⟩ := h v0 v
    refine ⟨(j : ZMod n), ?_⟩
    show (σ ^ (j : ZMod n).val) v0 = v
    rw [ZMod.val_natCast, ← hj]
    conv_rhs => rw [← Nat.mod_add_div j n, pow_add, Perm.mul_apply, hq]
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).2 ⟨hs, by rw [ZMod.card, hc]⟩
  refine ⟨Equiv.ofBijective f hb, fun x => ?_⟩
  show (σ ^ (x + 1).val) v0 = σ ((σ ^ x.val) v0)
  rw [← Perm.mul_apply, ← pow_succ', val_succ hn]
  split_ifs with h1
  · rw [h1, hp]; simp
  · rfl

/-! ### Skew products -/

def skew {n : ℕ} (f : ZMod n → ZMod 13) : Perm (ZMod n × ZMod 13) where
  toFun p := (p.1 + 1, p.2 + f p.1)
  invFun p := (p.1 - 1, p.2 - f (p.1 - 1))
  left_inv p := by simp
  right_inv p := by simp

theorem skew_pow {n : ℕ} (f : ZMod n → ZMod 13) (j : ℕ) (c : ZMod n) (y : ZMod 13) :
    ((skew f) ^ j) (c, y) = (c + j, y + ∑ i ∈ range j, f (c + i)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, sum_range_succ]
    simp only [skew, Equiv.coe_fn_mk, Prod.mk.injEq]
    constructor
    · push_cast; ring
    · ring

theorem sum_zmod {n : ℕ} [NeZero n] (g : ZMod n → ZMod 13) :
    ∑ i ∈ range n, g (i : ZMod n) = ∑ x, g x := by
  refine sum_nbij' (fun i => (i : ZMod n)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro x _; simpa using ZMod.val_lt x
  · intro i hi; exact ZMod.val_cast_of_lt (by simpa using hi)
  · intro x _; simp
  · intros; rfl

instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

theorem skew_trans {n : ℕ} [NeZero n] (f : ZMod n → ZMod 13) (hf : ∑ x, f x ≠ 0) :
    Trans (skew f) := by
  have hn : ∀ c y, ((skew f) ^ n) (c, y) = (c, y + ∑ x, f x) := by
    intro c y
    have h := Equiv.sum_comp (Equiv.addLeft c) f
    simp only [Equiv.coe_addLeft] at h
    rw [skew_pow, sum_zmod (fun i => f (c + i)), h]; simp
  have hq : ∀ q c y, ((skew f) ^ (n * q)) (c, y) = (c, y + q * ∑ x, f x) := by
    intro q
    induction q with
    | zero => intros; simp
    | succ q ih =>
      intro c y
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, hn, ih]
      simp only [Prod.mk.injEq, true_and]; push_cast; ring
  rintro ⟨c, y⟩ ⟨c', y'⟩
  let j0 := (c' - c).val
  let y1 := y + ∑ i ∈ range j0, f (c + i)
  refine ⟨n * ((y' - y1) / ∑ x, f x).val + j0, ?_⟩
  have h0 : ((skew f) ^ j0) (c, y) = (c', y1) := by
    rw [skew_pow]; simp [j0, y1]
  rw [pow_add, Perm.mul_apply, h0, hq]
  simp only [Prod.mk.injEq, true_and]
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hf]; ring

end HamiltonSquares
