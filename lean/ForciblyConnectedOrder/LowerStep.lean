import ForciblyConnectedOrder.UpperBound

/-!
# The counting step of the lower bound

Let `s` be the least slack of a graphical partition and `a = ⌊s / 2⌋`. If the partition has at least
`a` parts equal to `1` below its square, move `a` of them to the largest part. The size does not
change and every slack goes down by `2 a`, so the result has least slack `0` or `1` and is forcibly
connected. The original comes back from the result and `a`. Hence the graphical partitions of `2 n`
with `a ≤ T` and at least `a` such ones are at most `(T + 1) F(n)`.

That a positive fraction of the graphical partitions satisfies this with `T` of order `√n` is
in `LowerBound.lean`.
-/

open Finset

namespace Forcibly

/-- The parts equal to `1` below the square. -/
def unitParts (t : WalkData) : ℕ := if h : 0 < t.1 then t.2.2 ⟨0, h⟩ + (t.2.1 ⟨0, h⟩).toNat else 0

/-- Move `a` parts equal to `1` to the largest part. -/
def drop (t : WalkData) (a : ℕ) : WalkData :=
  ⟨t.1, fun i => if (i : ℕ) = 0 then t.2.1 i - 2 * a else t.2.1 i,
    fun i => if (i : ℕ) = 0 then min (t.2.2 i + (t.2.1 i).toNat - a) (t.2.2 i + (-t.2.1 i).toNat + a)
      else t.2.2 i⟩

theorem walk_drop (t : WalkData) (a : ℕ) {i : ℕ} (hi : i < t.1) :
    walk (drop t a).2.1 i = walk t.2.1 i - 2 * a := by
  obtain ⟨D, ξ, k⟩ := t
  simp only at hi
  have h0 : 0 < D := by omega
  simp only [walk, drop]
  have a1 : (2 * a : ℤ) = ∑ j : Fin D, if j = ⟨0, h0⟩ then (2 * a : ℤ) else 0 := by simp
  conv_rhs => rw [a1]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = ⟨0, h0⟩
  · subst hj; simp
  · have : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
    simp [hj, this]

theorem wsize_drop {t : WalkData} {a : ℕ} (h : a ≤ unitParts t) : wsize (drop t a) = wsize t := by
  obtain ⟨D, ξ, k⟩ := t
  rw [drop, wsize_mk, wsize_mk, add_assoc, add_assoc]
  congr 1
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) = 0
  · have h0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi' : i = ⟨0, h0⟩ := Fin.ext hi
    subst hi'
    simp only [unitParts, h0, dif_pos] at h
    simp only [if_true]
    omega
  · simp only [hi, if_false]

theorem drop_inj {t t' : WalkData} {a : ℕ} (h : a ≤ unitParts t) (h' : a ≤ unitParts t')
    (e : drop t a = drop t' a) : t = t' := by
  obtain ⟨D, ξ, k⟩ := t
  obtain ⟨D', ξ', k'⟩ := t'
  simp only [drop, Sigma.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨e1, e2⟩ := Prod.mk.inj (eq_of_heq e)
  have key : ∀ i, ξ i = ξ' i ∧ k i = k' i := by
    intro i
    have a1 := congrFun e1 i
    have a2 := congrFun e2 i
    by_cases hi : (i : ℕ) = 0
    · have h0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hi' : i = ⟨0, h0⟩ := Fin.ext hi
      subst hi'
      simp only [unitParts, h0, dif_pos] at h h'
      simp only [if_true] at a1 a2
      omega
    · simp only [hi, if_false] at a1 a2
      exact ⟨a1, a2⟩
  obtain rfl : ξ = ξ' := funext fun i => (key i).1
  obtain rfl : k = k' := funext fun i => (key i).2
  rfl

/-- `a` is half the least slack, rounded down, and there are at least `a` parts `1` to move. -/
def Droppable (t : WalkData) (a : ℕ) : Prop :=
  a ≤ unitParts t ∧ (∀ i < t.1, (i : ℤ) + 1 + 2 * a ≤ walk t.2.1 i) ∧
    ∃ i < t.1, walk t.2.1 i ≤ (i : ℤ) + 1 + 2 * a + 1

theorem droppable_unique {t : WalkData} {a b : ℕ} (ha : Droppable t a) (hb : Droppable t b) :
    a = b := by
  obtain ⟨-, h1, i, hi, h2⟩ := ha
  obtain ⟨-, h3, j, hj, h4⟩ := hb
  have := h1 j hj
  have := h3 i hi
  omega

open Classical in
/-- The counting step: the graphical partitions that can be lowered with `a ≤ T` are at most
`(T + 1) F(n)`. -/
theorem lower_step (n T : ℕ) :
    ((walks n).filter fun t => ∃ a ≤ T, Droppable t a).card ≤ (T + 1) * F n := by
  have h1 : ((walks n).filter Touches).card ≤ F n := by
    refine le_trans ?_ (card_typeII_le n)
    refine card_le_card_of_injOn ofWalk ?_ ofWalk_bijective.1.injOn
    intro t ht
    obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨a1, a2⟩ := mem_walks.1 a
    refine mem_coe.2 (mem_filter.2 ⟨mem_GP.2 ⟨(card_ofWalk t).trans a1, ?_⟩, (typeII_ofWalk t).2 b⟩)
    exact (graphical_ofWalk t).2 ⟨a1 ▸ even_two_mul n, a2⟩
  refine le_trans ?_ (Nat.mul_le_mul_left (T + 1) h1)
  rw [← card_range (T + 1), ← card_product]
  let φ : WalkData → ℕ × WalkData := fun t =>
    if h : ∃ a ≤ T, Droppable t a then (h.choose, drop t h.choose) else (0, t)
  have hφ : ∀ t, (∃ a ≤ T, Droppable t a) →
      ∃ a ≤ T, Droppable t a ∧ φ t = (a, drop t a) := by
    intro t h
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [φ, dif_pos h]⟩
  refine card_le_card_of_injOn φ ?_ ?_
  · intro t ht
    obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨a, haT, ⟨b1, b2, i, hi, b3⟩, e⟩ := hφ t h3
    rw [e]
    refine mem_coe.2 (mem_product.2 ⟨mem_range.2 (by simp only; omega), mem_filter.2 ⟨?_, i, hi, ?_⟩⟩)
    · refine mem_walks.2 ⟨(wsize_drop b1).trans (mem_walks.1 h2).1, fun j hj => ?_⟩
      have := b2 j hj
      rw [walk_drop t a hj]
      omega
    · simp only
      rw [walk_drop t a hi]
      omega
  · intro t ht t' ht' e
    obtain ⟨a, -, hd, e1⟩ := hφ t (mem_filter.1 (mem_coe.1 ht)).2
    obtain ⟨a', -, hd', e2⟩ := hφ t' (mem_filter.1 (mem_coe.1 ht')).2
    rw [e1, e2] at e
    obtain ⟨rfl, e3⟩ := Prod.mk.inj e
    exact drop_inj hd.1 hd'.1 e3

end Forcibly
