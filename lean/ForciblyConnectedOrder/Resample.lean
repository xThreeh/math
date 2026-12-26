import ForciblyConnectedOrder.Configs

/-!
# Resampling the small parts, and removing equal columns

A set of configurations that is stable when the parts at most `L` are replaced by any others of the
same total inherits every proportion that holds for the partitions of that total. Removing equal
columns `i` to the right of the square only raises the inequalities `V i ≥ i`.
-/

open Finset

namespace Forcibly

/-- The difference between the totals of the parts at most `j`. -/
noncomputable def Tm (j : ℕ) (t : Cf) : ℝ := (mom j t.2.1 : ℝ) - mom j t.2.2

open Classical in
/-- `PMs M` stands for the partitions of `M` into parts at most `L`. -/
theorem resample {PMs : ℕ → Finset (ℕ →₀ ℕ)} {L : ℕ}
    (hPM : ∀ M m, m ∈ PMs M ↔ m.support ⊆ Icc 1 L ∧ mom L m = M)
    (S : Finset Cf) (hS : ∀ D m g, (D, m, g) ∈ S → ∀ m' ∈ PMs (mom L m),
      (D, m' + m.filter (· ∉ Icc 1 L), g) ∈ S)
    (R : (ℕ →₀ ℕ) → Prop) (hR : ∀ m, R m ↔ R (m.filter (· ∈ Icc 1 L))) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ t ∈ S, R t.2.1 → (((PMs (mom L t.2.1)).filter R).card : ℝ) ≤
      θ * (PMs (mom L t.2.1)).card) :
    ((S.filter fun t => R t.2.1).card : ℝ) ≤ θ * S.card := by
  have hmom : ∀ m : ℕ →₀ ℕ, mom L (m.filter (· ∈ Icc 1 L)) = mom L m := fun m =>
    sum_congr rfl fun k hk => by rw [Finsupp.filter_apply_pos _ _ hk]
  let κ : Cf → ℕ × (ℕ →₀ ℕ) × (ℕ →₀ ℕ) × ℕ := fun t =>
    (t.1, t.2.1.filter (· ∉ Icc 1 L), t.2.2, mom L t.2.1)
  have hsplit : ∀ m : ℕ →₀ ℕ, m.filter (· ∈ Icc 1 L) + m.filter (· ∉ Icc 1 L) = m := fun m =>
    Finsupp.filter_add_filter_not m _
  rw [card_eq_sum_card_fiberwise (f := κ) (t := S.image κ) (s := S)
      (fun t ht => mem_coe.2 (mem_image_of_mem _ ht)),
    card_eq_sum_card_fiberwise (f := κ) (t := S.image κ) (s := S.filter fun t => R t.2.1)
      (fun t ht => mem_coe.2 (mem_image_of_mem _ (mem_filter.1 ht).1))]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rcases ((S.filter fun t => R t.2.1).filter fun t => κ t = x).eq_empty_or_nonempty with he | ⟨t, ht⟩
  · rw [he]; rw [card_empty, Nat.cast_zero]; exact mul_nonneg hθ (Nat.cast_nonneg _)
  obtain ⟨ht1, rfl⟩ := mem_filter.1 ht
  obtain ⟨htS, htR⟩ := mem_filter.1 ht1
  have a1 : ((S.filter fun t => R t.2.1).filter fun s => κ s = κ t).card ≤
      ((PMs (mom L t.2.1)).filter R).card := by
    refine card_le_card_of_injOn (fun s => s.2.1.filter (· ∈ Icc 1 L)) ?_ ?_
    · intro s hs
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      simp only [κ, Prod.mk.injEq] at h2
      refine mem_filter.2 ⟨(hPM _ _).2 ⟨?_, (hmom _).trans h2.2.2.2⟩,
        (hR _).1 (mem_filter.1 h1).2⟩
      intro k hk; rw [Finsupp.support_filter] at hk; exact (mem_filter.1 hk).2
    · intro s hs s' hs' e
      have h2 := (mem_filter.1 hs).2.trans (mem_filter.1 hs').2.symm
      simp only [κ, Prod.mk.injEq] at h2
      refine Prod.ext h2.1 (Prod.ext ?_ h2.2.2.1)
      rw [← hsplit s.2.1, ← hsplit s'.2.1, h2.2.1]
      exact congrArg (· + _) e
  have a2 : (PMs (mom L t.2.1)).card ≤ (S.filter fun s => κ s = κ t).card := by
    refine card_le_card_of_injOn (fun m' => (t.1, m' + t.2.1.filter (· ∉ Icc 1 L), t.2.2)) ?_ ?_
    · intro m' hm'
      obtain ⟨b1, b2⟩ := (hPM _ _).1 hm'
      refine mem_filter.2 ⟨hS t.1 t.2.1 t.2.2 htS m' hm', ?_⟩
      simp only [κ, Prod.mk.injEq, true_and]
      constructor
      · ext k
        by_cases hk : k ∈ Icc 1 L
        · rw [Finsupp.filter_apply_neg (fun x => x ∉ Icc 1 L) _ (not_not.2 hk), Finsupp.filter_apply_neg (fun x => x ∉ Icc 1 L) _ (not_not.2 hk)]
        · rw [Finsupp.filter_apply_pos (fun x => x ∉ Icc 1 L) _ hk, Finsupp.add_apply, zero_of_supp b1 hk, zero_add]
      · rw [mom_add, b2]
        have : mom L (t.2.1.filter (· ∉ Icc 1 L)) = 0 :=
          sum_eq_zero fun k hk => by rw [Finsupp.filter_apply_neg (fun x => x ∉ Icc 1 L) _ (not_not.2 hk), mul_zero]
        rw [this, add_zero]
    · intro m' _ m'' _ e
      simpa using e
  have a1' : (((S.filter fun t => R t.2.1).filter fun s => κ s = κ t).card : ℝ) ≤
      ((PMs (mom L t.2.1)).filter R).card := by exact_mod_cast a1
  have a2' : ((PMs (mom L t.2.1)).card : ℝ) ≤ (S.filter fun s => κ s = κ t).card := by
    exact_mod_cast a2
  exact a1'.trans ((h t htS htR).trans (mul_le_mul_of_nonneg_left a2' hθ))

theorem sum_agree {D L : ℕ} (hL : L ≤ D) {m m' : ℕ →₀ ℕ} (h : mom L m' = mom L m)
    (ho : ∀ k, k ∉ Icc 1 L → m' k = m k) {i : ℕ} (hi : L ≤ i) :
    ∑ k ∈ Icc 1 D, min i k * m' k = ∑ k ∈ Icc 1 D, min i k * m k := by
  have e : Icc 1 D = Icc 1 L ∪ Ioc L D := by ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 L) (Ioc L D) := by
    rw [disjoint_left]; intro x; simp only [mem_Icc, mem_Ioc]; omega
  have h1 : ∀ m : ℕ →₀ ℕ, ∑ k ∈ Icc 1 L, min i k * m k = mom L m := fun m =>
    sum_congr rfl fun k hk => by rw [min_eq_right ((mem_Icc.1 hk).2.trans hi)]
  rw [e, sum_union hd, sum_union hd, h1, h1, h]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [ho k (by have := (mem_Ioc.1 hk).1; simp only [mem_Icc]; omega)]

theorem V_split (D : ℕ) (m g : ℕ →₀ ℕ) (i : ℕ) : V (D, m, g) i =
    ((∑ k ∈ Icc 1 D, min i k * m k : ℕ) : ℤ) - (∑ k ∈ Icc 1 D, min i k * g k : ℕ) := by
  push_cast; rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by push_cast; ring

/-- Replacing the small parts by others of the same total keeps the constraints beyond `L`. -/
theorem UL_agree {D L n : ℕ} {m g m' g' : ℕ →₀ ℕ} (hL : L ≤ D) (h : (D, m, g) ∈ UL L n)
    (h1 : mom L m' = mom L m) (h2 : mom L g' = mom L g) (o1 : ∀ k, k ∉ Icc 1 L → m' k = m k)
    (o2 : ∀ k, k ∉ Icc 1 L → g' k = g k) : (D, m', g') ∈ UL L n := by
  obtain ⟨a1, a2, a3⟩ := mem_UL.1 h
  have key : ∀ i, L ≤ i → i ≤ D → V (D, m', g') i = V (D, m, g) i := fun i i1 _ => by
    rw [V_split, V_split, sum_agree hL h1 o1 i1, sum_agree hL h2 o2 i1]
  have hs : ∀ {a b : ℕ →₀ ℕ}, a.support ⊆ Icc 1 D → (∀ k, k ∉ Icc 1 L → b k = a k) →
      b.support ⊆ Icc 1 D := by
    intro a b ha hab k hk
    by_cases h3 : k ∈ Icc 1 L
    · exact Icc_subset_Icc le_rfl hL h3
    · refine ha (Finsupp.mem_support_iff.2 ?_)
      rw [← hab k h3]; exact Finsupp.mem_support_iff.1 hk
  have hm : ∀ a : ℕ →₀ ℕ, mom D a = ∑ k ∈ Icc 1 D, min D k * a k := fun a =>
    sum_congr rfl fun k hk => by rw [min_eq_right (mem_Icc.1 hk).2]
  refine mem_UL.2 ⟨⟨hs a1.1 o1, hs a1.2 o2⟩, ?_, fun i i1 i2 => ?_⟩
  · rw [← a2]
    simp only [size]
    rw [hm, hm, hm m, hm g, sum_agree hL h1 o1 hL, sum_agree hL h2 o2 hL]
  · rw [key i i1 i2]; exact a3 i i1 i2

/-! ### Removing equal columns or rows -/

theorem remove_g {n i q : ℕ} (hi : 1 ≤ i) (hq : 1 ≤ q) :
    ((U n).filter fun t => 2 * q ≤ t.2.2 i).card ≤ A (n - i * q) := by
  classical
  rw [← card_U]
  refine card_le_card_of_injOn (fun t => (t.1, t.2.1, t.2.2 - Finsupp.single i (2 * q))) ?_ ?_
  · rintro ⟨D, m, g⟩ ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨a1, a2, a3⟩ := mem_UL.1 h1
    dsimp only at h2 a3
    have hD : i ≤ D := by
      have : i ∈ g.support := Finsupp.mem_support_iff.2 (by omega)
      exact (mem_Icc.1 (a1.2 this)).2
    have hg := sub_single_add h2
    have hsz := size_add m (g - Finsupp.single i (2 * q)) hi hD 0 (2 * q)
    rw [hg, Finsupp.single_zero, add_zero, a2] at hsz
    have hz : i * (0 + 2 * q) = 2 * (i * q) := by ring
    refine mem_UL.2 ⟨⟨a1.1, (a1.sub 0 (2 * q)).2⟩, by dsimp only; omega, fun j j1 j2 => ?_⟩
    have hv := V_add m (g - Finsupp.single i (2 * q)) hi hD 0 (2 * q) j
    rw [hg, Finsupp.single_zero, add_zero] at hv
    have h3 := a3 j j1 j2
    have h4 : (0 : ℤ) ≤ (min j i : ℕ) * (2 * q : ℕ) := by positivity
    dsimp only
    push_cast at hv h4 ⊢
    linarith
  · rintro ⟨D, m, g⟩ ht ⟨D', m', g'⟩ ht' e
    have h2 := (mem_filter.1 ht).2
    have h2' := (mem_filter.1 ht').2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    have := congrArg (· + Finsupp.single i (2 * q)) e
    simp only [sub_single_add h2, sub_single_add h2'] at this
    rw [this]

theorem remove_g_all {n i q : ℕ} (hi : 1 ≤ i) (hq : 1 ≤ q) :
    ((Cs (2 * n)).filter fun t => 2 * q ≤ t.2.2 i).card ≤ p (2 * (n - i * q)) := by
  classical
  rw [← card_Cs]
  refine card_le_card_of_injOn (fun t => (t.1, t.2.1, t.2.2 - Finsupp.single i (2 * q))) ?_ ?_
  · rintro ⟨D, m, g⟩ ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨a1, a2⟩ := mem_Cs.1 h1
    dsimp only at h2
    have hD : i ≤ D := by
      have : i ∈ g.support := Finsupp.mem_support_iff.2 (by omega)
      exact (mem_Icc.1 (a1.2 this)).2
    have hsz := size_add m (g - Finsupp.single i (2 * q)) hi hD 0 (2 * q)
    rw [sub_single_add h2, Finsupp.single_zero, add_zero, a2] at hsz
    have hz : i * (0 + 2 * q) = 2 * (i * q) := by ring
    exact mem_Cs.2 ⟨⟨a1.1, (a1.sub 0 (2 * q)).2⟩, by dsimp only; omega⟩
  · rintro ⟨D, m, g⟩ ht ⟨D', m', g'⟩ ht' e
    have h2 := (mem_filter.1 ht).2
    have h2' := (mem_filter.1 ht').2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    have := congrArg (· + Finsupp.single i (2 * q)) e
    simp only [sub_single_add h2, sub_single_add h2'] at this
    rw [this]

/-- Rows and columns exchanged. -/
def swp (t : Cf) : Cf := (t.1, t.2.2, t.2.1)

theorem swp_swp (t : Cf) : swp (swp t) = t := rfl

theorem swp_inj : Function.Injective swp := fun a b h => by
  rw [← swp_swp a, h, swp_swp]

theorem swp_mem {N : ℕ} {t : Cf} (h : t ∈ Cs N) : swp t ∈ Cs N := by
  obtain ⟨a, b⟩ := mem_Cs.1 h
  refine mem_Cs.2 ⟨⟨a.2, a.1⟩, ?_⟩
  rw [← b]; simp only [size, swp]; ring

theorem remove_m_all {n i q : ℕ} (hi : 1 ≤ i) (hq : 1 ≤ q) :
    ((Cs (2 * n)).filter fun t => 2 * q ≤ t.2.1 i).card ≤ p (2 * (n - i * q)) := by
  classical
  refine le_trans ?_ (remove_g_all hi hq)
  refine card_le_card_of_injOn swp (fun t ht => ?_) swp_inj.injOn
  obtain ⟨a, b⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨swp_mem a, b⟩

end Forcibly
