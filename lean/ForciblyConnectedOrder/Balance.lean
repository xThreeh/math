import ForciblyConnectedOrder.Flip
import ForciblyConnectedOrder.Uniform
import ForciblyConnectedOrder.Resample
import ForciblyConnectedOrder.TailA

/-!
# One scale of the lower bound, with explicit constants

`Tm j t` is the difference of the totals of the parts at most `j`. A large value at `j` together
with a moderate value at `2 j` forces one of the two families to be unbalanced between `[1, j]` and
`(j, 2 j]`, and `Uniform` says that this is rare.
-/

open Finset Real Filter

namespace Forcibly

/-- The columns `g` seldom have a large total. -/
theorem good_g : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (L : ℕ) (y : ℝ), 1 ≤ L → (L : ℝ) ≤ y →
    (((U n).filter fun t => L * y < mom L t.2.2).card : ℝ) ≤ 2 * L * exp (-(c * y / √n)) * A n := by
  classical
  obtain ⟨c, hc, h⟩ := A_decay
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1 L y hL hy
  have hn0 : 0 < √(n : ℝ) := sqrt_pos.2 (by exact_mod_cast hn1)
  have hy0 : 0 < y := lt_of_lt_of_le (by exact_mod_cast hL) hy
  let q : ℕ → ℕ := fun i => ⌈y / (4 * i)⌉₊
  have hsub : ((U n).filter fun t => L * y < mom L t.2.2) ⊆
      (Icc 1 L).biUnion fun i => (U n).filter fun t => 2 * q i ≤ t.2.2 i := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    have : ∃ i ∈ Icc 1 L, y < ((i * t.2.2 i : ℕ) : ℝ) := by
      by_contra hcon
      push Not at hcon
      have h3 : (mom L t.2.2 : ℝ) ≤ L * y := by
        rw [mom, Nat.cast_sum]
        refine (sum_le_sum hcon).trans ?_
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      linarith
    obtain ⟨i, hi, hyi⟩ := this
    refine mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨h1, ?_⟩⟩
    have i1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
    have i2 : (i : ℝ) ≤ y := le_trans (by exact_mod_cast (mem_Icc.1 hi).2) hy
    set r := y / i with hr
    have r1 : 1 ≤ r := by rw [hr, le_div_iff₀ (by linarith)]; linarith
    have r2 : r < t.2.2 i := by
      rw [hr, div_lt_iff₀ (by linarith)]; push_cast at hyi; linarith
    have e : y / (4 * i) = r / 4 := by rw [hr]; field_simp
    change 2 * ⌈y / (4 * i)⌉₊ ≤ _
    rw [e]
    rcases le_or_gt r 4 with h4 | h4
    · have : ⌈r / 4⌉₊ ≤ 1 := Nat.ceil_le.2 (by push_cast; linarith)
      have h5 : (1 : ℝ) < t.2.2 i := by linarith
      have : 1 < t.2.2 i := by exact_mod_cast h5
      omega
    · have h5 := Nat.ceil_lt_add_one (show 0 ≤ r / 4 by linarith)
      have h6 : ((2 * ⌈r / 4⌉₊ : ℕ) : ℝ) < t.2.2 i := by push_cast; linarith
      exact le_of_lt (by exact_mod_cast h6)
  have one : ∀ i ∈ Icc 1 L, (((U n).filter fun t => 2 * q i ≤ t.2.2 i).card : ℝ) ≤
      2 * exp (-(c / 4 * y / √n)) * A n := by
    intro i hi
    have i1 := (mem_Icc.1 hi).1
    have i1R : (1 : ℝ) ≤ i := by exact_mod_cast i1
    have q1 : 1 ≤ q i := Nat.ceil_pos.2 (by positivity)
    by_cases hq : i * q i ≤ n
    · refine le_trans (by exact_mod_cast remove_g i1 q1) ((hn _ hq).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
      refine div_le_div_of_nonneg_right ?_ hn0.le
      have h1 : y / (4 * i) ≤ q i := Nat.le_ceil _
      rw [div_le_iff₀ (by positivity)] at h1
      push_cast
      have := mul_le_mul_of_nonneg_left h1 hc.le
      linarith
    · have : ((U n).filter fun t => 2 * q i ≤ t.2.2 i) = ∅ := by
        refine filter_eq_empty_iff.2 fun t ht h2 => hq ?_
        obtain ⟨a1, a2, -⟩ := mem_UL.1 ht
        have h3 := mom_le_size a1 i
        have h4 : i * t.2.2 i ≤ mom i t.2.2 :=
          single_le_sum (f := fun k => k * t.2.2 k) (fun _ _ => Nat.zero_le _)
            (mem_Icc.2 ⟨i1, le_rfl⟩)
        have h5 := Nat.mul_le_mul_left i h2
        have h6 : i * (2 * q i) = 2 * (i * q i) := by ring
        omega
      rw [this, card_empty, Nat.cast_zero]; positivity
  have h1 : (((U n).filter fun t => L * y < mom L t.2.2).card : ℝ) ≤
      ∑ i ∈ Icc 1 L, (((U n).filter fun t => 2 * q i ≤ t.2.2 i).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine h1.trans ((sum_le_sum one).trans (le_of_eq ?_))
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; ring

/-- Configurations of moderate total up to `L`. -/
noncomputable def PL (L n Y : ℕ) : Finset Cf :=
  (UL L n).filter fun t => L ≤ t.1 ∧ mom L t.2.1 ≤ Y ∧ mom L t.2.2 ≤ Y

def Unb (j : ℕ) (δ : ℝ) (m : ℕ →₀ ℕ) : Prop := δ ≤ |(mom j m : ℝ) - mom (2 * j) m / 2|

theorem resampled {L : ℕ} (m m' : ℕ →₀ ℕ) (h : m'.support ⊆ Icc 1 L ∧ mom L m' = mom L m) :
    mom L (m' + m.filter (· ∉ Icc 1 L)) = mom L m ∧
      ∀ k, k ∉ Icc 1 L → (m' + m.filter (· ∉ Icc 1 L)) k = m k := by
  constructor
  · rw [mom_add, h.2]
    have : mom L (m.filter (· ∉ Icc 1 L)) = 0 :=
      sum_eq_zero fun k hk => by
        rw [Finsupp.filter_apply_neg (fun x => x ∉ Icc 1 L) _ (not_not.2 hk), mul_zero]
    rw [this, add_zero]
  · intro k hk
    rw [Finsupp.add_apply, zero_of_supp h.1 hk, zero_add,
      Finsupp.filter_apply_pos (fun x => x ∉ Icc 1 L) _ hk]

noncomputable def th (j Y : ℕ) (δ : ℝ) : ℝ :=
  8 * j ^ 2 * exp 8 * exp (-(δ ^ 2 * (j - 1) / Y ^ 2))

open Classical in
theorem unb_aux {j Y : ℕ} {δ : ℝ} (hj : 4 ≤ j) (hδ : (j : ℝ) ^ 3 ≤ 2 * δ) (S : Finset Cf)
    (hY : ∀ t ∈ S, mom (2 * j) t.2.1 ≤ Y)
    (hS : ∀ D m g, (D, m, g) ∈ S → ∀ m' ∈ PM (2 * j) (mom (2 * j) m),
      (D, m' + m.filter (· ∉ Icc 1 (2 * j)), g) ∈ S) :
    ((S.filter fun t => Unb j δ t.2.1).card : ℝ) ≤ th j Y δ * S.card := by
  have hj1 : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hδ0 : 0 < δ := by have : 0 < (j : ℝ) ^ 3 := by positivity
                         linarith
  have hmf : ∀ i ≤ 2 * j, ∀ m : ℕ →₀ ℕ, mom i (m.filter (· ∈ Icc 1 (2 * j))) = mom i m := by
    intro i hi m
    refine sum_congr rfl fun k hk => ?_
    rw [Finsupp.filter_apply_pos (fun x => x ∈ Icc 1 (2 * j)) _ (Icc_subset_Icc le_rfl hi hk)]
  refine resample (fun M m => mem_PM) S hS (Unb j δ) (fun m => ?_) (by unfold th; positivity) ?_
  · rw [Unb, Unb, hmf j (by omega), hmf _ le_rfl]
  · intro t ht hR
    set M := mom (2 * j) t.2.1 with hM
    have h1 : (mom j t.2.1 : ℝ) ≤ M := by exact_mod_cast mom_mono (by omega) _
    have h2 : (0 : ℝ) ≤ mom j t.2.1 := Nat.cast_nonneg _
    have h3 : |(mom j t.2.1 : ℝ) - M / 2| ≤ M / 2 := by rw [abs_le]; constructor <;> linarith
    have h4 : (j : ℝ) ^ 3 ≤ M := by
      have : δ ≤ |(mom j t.2.1 : ℝ) - M / 2| := hR
      linarith
    have h5 := uniform (δ := δ) hj (by exact_mod_cast h4) hδ0.le
    have e : ((PM (2 * j) M).filter (Unb j δ)) =
        (PM (2 * j) M).filter fun m => δ ≤ |(mom j m : ℝ) - M / 2| := by
      refine filter_congr fun m hm => ?_
      rw [Unb, (mem_PM.1 hm).2]
    rw [e]
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) h4
    have hMY : (M : ℝ) ≤ Y := by exact_mod_cast hY t ht
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
      (pow_le_pow_left₀ hM0.le hMY 2)

open Classical in
theorem unb_m {j n Y : ℕ} {δ : ℝ} (hj : 4 ≤ j) (hδ : (j : ℝ) ^ 3 ≤ 2 * δ) :
    (((PL (2 * j) n Y).filter fun t => Unb j δ t.2.1).card : ℝ) ≤
      th j Y δ * (PL (2 * j) n Y).card := by
  refine unb_aux hj hδ _ (fun t ht => (mem_filter.1 ht).2.2.1) ?_
  intro D m g h m' hm'
  obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 h
  obtain ⟨a, b⟩ := resampled m m' (mem_PM.1 hm')
  exact mem_filter.2 ⟨UL_agree h2 h1 a rfl b fun _ _ => rfl, h2, a.le.trans h3, h4⟩

open Classical in
theorem unb_g {j n Y : ℕ} {δ : ℝ} (hj : 4 ≤ j) (hδ : (j : ℝ) ^ 3 ≤ 2 * δ) :
    (((PL (2 * j) n Y).filter fun t => Unb j δ t.2.2).card : ℝ) ≤
      th j Y δ * (PL (2 * j) n Y).card := by
  have hm : ∀ {t : Cf}, t ∈ (PL (2 * j) n Y).image swp ↔ swp t ∈ PL (2 * j) n Y := by
    intro t
    constructor
    · intro h; obtain ⟨s, hs, rfl⟩ := mem_image.1 h; exact hs
    · intro h; exact mem_image.2 ⟨_, h, rfl⟩
  have h := unb_aux (Y := Y) hj hδ ((PL (2 * j) n Y).image swp)
    (fun t ht => (mem_filter.1 (hm.1 ht)).2.2.2) (fun D m g h m' hm' => by
      obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 (hm.1 h)
      obtain ⟨a, b⟩ := resampled m m' (mem_PM.1 hm')
      exact hm.2 (mem_filter.2 ⟨UL_agree h2 h1 rfl a (fun _ _ => rfl) b, h2, h3, a.le.trans h4⟩))
  rw [card_image_of_injective _ swp_inj] at h
  refine le_trans ?_ h
  exact_mod_cast card_le_card_of_injOn swp (fun t ht => by
    obtain ⟨a, b⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨hm.2 a, b⟩) swp_inj.injOn

open Classical in
/-- One scale. -/
theorem one_scale {j n Y s q : ℕ} {h : ℝ} (hj : 4 ≤ j) (hh : (j : ℝ) ^ 3 ≤ 2 * (h / 25))
    (hs : 1 ≤ s) (hq : 3 * Y ≤ s * q) :
    (((U n).filter fun t => 2 * j ≤ t.1 ∧ h < Tm j t ∧ Tm (2 * j) t ≤ 46 / 25 * h ∧
      mom (2 * j) t.2.1 ≤ Y ∧ mom (2 * j) t.2.2 ≤ Y).card : ℝ) ≤
      2 * th j Y (h / 25) * (2 ^ ((Nat.log 2 (2 * j) + 1) * (2 * s)) * A (n + q)) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (4 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hth : 0 ≤ th j Y (h / 25) := by unfold th; positivity
  have hsub : ((U n).filter fun t => 2 * j ≤ t.1 ∧ h < Tm j t ∧ Tm (2 * j) t ≤ 46 / 25 * h ∧
      mom (2 * j) t.2.1 ≤ Y ∧ mom (2 * j) t.2.2 ≤ Y) ⊆
      ((PL (2 * j) n Y).filter fun t => Unb j (h / 25) t.2.1) ∪
        (PL (2 * j) n Y).filter fun t => Unb j (h / 25) t.2.2 := by
    intro t ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_filter.1 ht
    have hP : t ∈ PL (2 * j) n Y := mem_filter.2 ⟨UL_mono (by omega) h1, h2, h5, h6⟩
    unfold Tm at h3 h4
    rw [mem_union, mem_filter, mem_filter]
    by_cases hc : h / 25 ≤ (mom j t.2.1 : ℝ) - mom (2 * j) t.2.1 / 2
    · exact Or.inl ⟨hP, hc.trans (le_abs_self _)⟩
    · refine Or.inr ⟨hP, le_trans ?_ (neg_abs_le _ |> neg_le.1)⟩
      push Not at hc
      linarith
  have hP : ((PL (2 * j) n Y).card : ℝ) ≤
      2 ^ ((Nat.log 2 (2 * j) + 1) * (2 * s)) * A (n + q) := by
    have h1 := block_count (L := 2 * j) (n := n) (W := 2 * Y) (s := s) (q := q) (by omega) hs
      (by nlinarith)
    have h1' := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h1'
    refine le_trans ?_ h1'
    refine Nat.cast_le.2 (card_le_card fun t ht => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, h2, by omega⟩
  have h1 : (((U n).filter fun t => 2 * j ≤ t.1 ∧ h < Tm j t ∧ Tm (2 * j) t ≤ 46 / 25 * h ∧
      mom (2 * j) t.2.1 ≤ Y ∧ mom (2 * j) t.2.2 ≤ Y).card : ℝ) ≤
      ((PL (2 * j) n Y).filter fun t => Unb j (h / 25) t.2.1).card +
        ((PL (2 * j) n Y).filter fun t => Unb j (h / 25) t.2.2).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h2 := unb_m (n := n) (Y := Y) hj hh
  have h3 := unb_g (n := n) (Y := Y) hj hh
  have h4 := mul_le_mul_of_nonneg_left hP hth
  linarith

end Forcibly
