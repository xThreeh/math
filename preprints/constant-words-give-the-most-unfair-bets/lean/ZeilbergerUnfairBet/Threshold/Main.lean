import ZeilbergerUnfairBet.Threshold.Limit
import ZeilbergerUnfairBet.Threshold.Count

/-!
# The time from which the conjectured bets in Litt's game are the most unfair ones

Two words of length `l` over an alphabet of `q` letters are chosen, and a uniform word of length `n` is written. The player
whose word occurs more times wins. `settled q l n` says that from `n` on the most unfair bets are the conjectured ones and no
other. The first such `n`, divided by `q ^ l`, tends to the only positive solution of `J q x = J q ((1 + 1 / q) x)`.
-/

open Finset Filter Topology MeasureTheory

namespace LittThreshold

/-- The pair is one of the most unfair ones at time `n`. -/
def MostUnfair {q l : ℕ} (n : ℕ) (A B : Fin l → Fin q) : Prop :=
  A ≠ B ∧ ∀ A' B' : Fin l → Fin q, A' ≠ B' → |bias n A' B'| ≤ |bias n A B|

/-- `B = c c … c` and `A = d c … c` or `A = c … c d`, with `c ≠ d`. -/
def LittPair {q l : ℕ} (A B : Fin l → Fin q) : Prop :=
  ∃ c d : Fin q, c ≠ d ∧ (∀ i, B i = c) ∧
    ((∀ i : Fin l, A i = if i.val = 0 then d else c) ∨ ∀ i : Fin l, A i = if i.val + 1 = l then d else c)

/-- From `n` on, the most unfair bets are the conjectured ones, in any order, and no other. -/
def settled (q l n : ℕ) : Prop :=
  ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfair m A B ↔ LittPair A B ∨ LittPair B A

/-- The first time from which the bets are settled. -/
noncomputable def n0 (q l : ℕ) : ℕ := sInf {n | settled q l n}

/-- The limit function of the conjectured bet, with `G = 1 / (q - 1)`. -/
noncomputable def J (q : ℕ) (x : ℝ) : ℝ :=
  1 / (2 * Real.pi) * ∫ s : ℝ,
    (Real.exp (-(4 * x / ((1 + 1 / ((q:ℝ) - 1)) ^ 2 * (1 + s ^ 2)))) -
      Real.exp (-(4 * x / ((1 + 1 / ((q:ℝ) - 1)) ^ 2 + (1 - 1 / ((q:ℝ) - 1)) ^ 2 * s ^ 2)))) / (1 + s ^ 2)

theorem J_eq (q : ℕ) (x : ℝ) : J q x = gap (1 / ((q:ℝ) - 1)) (1 + 1 / ((q:ℝ) - 1)) x := by
  rw [J, gap, integral_cauchy, one_div (2 * Real.pi)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [div_eq_inv_mul]
  congr 3
  · rw [mul_add, mul_one, mul_comm 4 x, mul_div_assoc]
  · rw [mul_comm 4 x, mul_div_assoc]

/-! ### Symmetry -/

theorem exists_perm {q : ℕ} {a b c d : Fin q} (hab : a ≠ b) (hcd : c ≠ d) : ∃ σ : Equiv.Perm (Fin q), σ a = c ∧ σ b = d := by
  refine ⟨(Equiv.swap a c).trans (Equiv.swap (Equiv.swap a c b) d), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => hab ?_) hcd
    have : Equiv.swap a c a = Equiv.swap a c b := by rw [Equiv.swap_apply_left]; exact h
    exact (Equiv.swap a c).injective this
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

theorem litt_first {q l : ℕ} (hl : 0 < l) {A B : Fin l → Fin q} (h : LittPair A B) (n : ℕ) :
    ∃ A' B' : Fin l → Fin q, bias n A' B' = bias n A B ∧ ∃ c d, c ≠ d ∧ (∀ i, B' i = c) ∧ ∀ i : Fin l, A' i = if i.val = 0 then d else c := by
  obtain ⟨c, d, hcd, hB, hA | hA⟩ := h
  · exact ⟨A, B, rfl, c, d, hcd, hB, hA⟩
  · refine ⟨A ∘ Fin.rev, B ∘ Fin.rev, bias_rev hl n A B, c, d, hcd, fun i => hB _, fun i => ?_⟩
    simp only [Function.comp, hA, Fin.val_rev]
    have := i.2
    by_cases h : i.val = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

/-- All the conjectured pairs have the same bias. -/
theorem litt_bias {q l : ℕ} (hl : 0 < l) {A B A' B' : Fin l → Fin q} (h : LittPair A B) (h' : LittPair A' B') (n : ℕ) :
    bias n A B = bias n A' B' := by
  obtain ⟨A1, B1, e1, c, d, hcd, hB, hA⟩ := litt_first hl h n
  obtain ⟨A2, B2, e2, c', d', hcd', hB', hA'⟩ := litt_first hl h' n
  obtain ⟨σ, s1, s2⟩ := exists_perm hcd hcd'
  rw [← e1, ← e2, ← bias_perm n σ A1 B1]
  congr 1
  · ext i; simp only [Function.comp, hA, hA']; split_ifs
    · rw [s2]
    · rw [s1]
  · ext i; simp only [Function.comp, hB, hB', s1]

theorem litt_ne {q l : ℕ} (hl : 0 < l) {A B : Fin l → Fin q} (h : LittPair A B) : A ≠ B := by
  obtain ⟨c, d, hcd, hB, hA | hA⟩ := h
  · intro h; have h1 := hA ⟨0, hl⟩; rw [h, hB, if_pos rfl] at h1; exact hcd h1
  · intro h; have h1 := hA ⟨l - 1, by omega⟩; rw [h, hB, if_pos (by simp only; omega)] at h1; exact hcd h1

variable {q : ℕ} [NeZero q]

theorem ext0_apply {l : ℕ} (A : Fin l → Fin q) {i : ℕ} (h : i < l) : ext0 A i = A ⟨i, h⟩ := by simp [ext0, h]

theorem ne_iff {l : ℕ} {A B : Fin l → Fin q} : A ≠ B ↔ ∃ i < l, ext0 A i ≠ ext0 B i := by
  rw [Function.ne_iff]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, i.2, by rwa [ext0_apply _ i.2, ext0_apply _ i.2]⟩
  · rintro ⟨i, h, hi⟩; exact ⟨⟨i, h⟩, by rwa [ext0_apply _ h, ext0_apply _ h] at hi⟩

/-- The two definitions of a conjectured pair agree. -/
theorem conj_iff {l : ℕ} (hl : 2 ≤ l) {A B : Fin l → Fin q} : Conj l (ext0 A) (ext0 B) ∧ A ≠ B ↔ LittPair A B := by
  constructor
  · rintro ⟨⟨c, hB, h⟩, hne⟩
    have hB' : ∀ i, B i = c := fun i => by have := hB i i.2; rwa [ext0_apply _ i.2] at this
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [hB'] at hi
    rcases h with h | h
    · rw [shift_BA hB] at h
      have h1 : ∀ j : Fin l, j.val + 1 < l → A j = c := fun j hj => by have := h j hj; rwa [ext0_apply _ j.2] at this
      have h2 : i.val + 1 = l := by by_contra h'; exact hi (h1 i (by have := i.2; omega))
      refine ⟨c, A i, fun h => hi h.symm, hB', Or.inr fun j => ?_⟩
      split_ifs with h3
      · congr 1; ext; omega
      · exact h1 j (by have := j.2; omega)
    · rw [shift_AB hB] at h
      have h1 : ∀ j : Fin l, 0 < j.val → A j = c := fun j hj => by
        have := h (j.val - 1) (by have := j.2; omega)
        rwa [Nat.sub_add_cancel hj, ext0_apply _ j.2] at this
      have h2 : i.val = 0 := by by_contra h'; exact hi (h1 i (by omega))
      refine ⟨c, A i, fun h => hi h.symm, hB', Or.inl fun j => ?_⟩
      split_ifs with h3
      · congr 1; ext; omega
      · exact h1 j (by omega)
  · intro h
    refine ⟨?_, litt_ne (by omega) h⟩
    obtain ⟨c, d, hcd, hB, hA⟩ := h
    have hB' : ∀ i < l, ext0 B i = c := fun i hi => by rw [ext0_apply _ hi, hB]
    refine ⟨c, hB', ?_⟩
    rcases hA with hA | hA
    · right; rw [shift_AB hB']; intro i hi; rw [ext0_apply _ hi, hA, if_neg (by simp)]
    · left; rw [shift_BA hB']; intro i hi; rw [ext0_apply _ (by omega), hA, if_neg (by simp only; omega)]

theorem abs_bias {l : ℕ} (hl : 0 < l) (A B : Fin l → Fin q) (n : ℕ) : |bias n A B| = ‖dlt l (ext0 A) (ext0 B) n‖ := by
  rw [dlt_bias hl, Complex.norm_real, Real.norm_eq_abs]

theorem exists_litt (hq : 2 ≤ q) (l : ℕ) : ∃ A B : Fin l → Fin q, LittPair A B :=
  ⟨fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩,
    by simp [Fin.ext_iff], fun _ => rfl, Or.inl fun _ => rfl⟩

/-- Upper bound: the bets are settled after `(x0 + ε) q ^ l`. -/
theorem upper (hq : 2 ≤ q) {x0 ε : ℝ} (hx0 : IsThr (1 / ((q:ℝ) - 1)) (1 + (q:ℝ)⁻¹) x0) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ n : ℕ, (x0 + ε) * (q:ℝ) ^ l ≤ n → settled q l n := by
  obtain ⟨η, hη, hriv⟩ := rival_bound hq hx0 hε
  have hx00 := hx0.1
  have hqr : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hs0 : 0 < Real.sqrt (x0 + ε) := Real.sqrt_pos.2 (by linarith)
  have hsm := (c0_mul_tendsto hq).eventually (gt_mem_nhds (show (0:ℝ) < η * Real.sqrt (x0 + ε) / (2 * 10 ^ 31) by positivity))
  filter_upwards [hriv, large_ev hq, eventually_ge_atTop 2, hsm] with l h1 hl hl2 hsm n hn m hm
  have hc : 0 < c0 q l := c0_pos
  have hcq : (q:ℝ) ^ l * c0 q l = 1 := by unfold c0; rw [← mul_pow, mul_inv_cancel₀ hqr.ne', one_pow]
  have hmn : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hx : x0 + ε ≤ m * c0 q l := by
    calc x0 + ε = (x0 + ε) * (q:ℝ) ^ l * c0 q l := by rw [mul_assoc, hcq, mul_one]
      _ ≤ m * c0 q l := by gcongr; linarith
  have hmR : (0:ℝ) < m := by
    refine lt_of_lt_of_le ?_ (hn.trans hmn); have : 0 < x0 + ε := by linarith
    positivity
  have hm0 : 0 < m := by exact_mod_cast hmR
  set x := m * c0 q l with hxd
  have hx' : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx'
  -- the error is smaller than the margin
  have herr : 2 * (10 ^ 31 * (l + 4) / m) < η / Real.sqrt x := by
    rw [lt_div_iff₀ (by positivity)] at hsm
    have e1 : 2 * (10 ^ 31 * ((l:ℝ) + 4) / m) = c0 q l * (l + 4) * (2 * 10 ^ 31) / x := by rw [hxd]; field_simp
    rw [e1, div_lt_div_iff₀ hx' hsx]
    have h3 : Real.sqrt (x0 + ε) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have h4 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx'.le
    calc _ < η * Real.sqrt (x0 + ε) * Real.sqrt x := by gcongr
      _ ≤ η * Real.sqrt x * Real.sqrt x := by gcongr
      _ = _ := by rw [mul_assoc, h4]
  obtain ⟨C, D, hCD⟩ := exists_litt hq l
  have hCne := litt_ne (by omega) hCD
  have hmain := conj_bound hq hl hl2 (ne_iff.1 hCne) ((conj_iff hl2).2 hCD).1 hm0
  rw [← hxd] at hmain
  have hlow : gap (Gl q l) (1 + Gl q l) x - 10 ^ 31 * (l + 4) / m ≤ |bias m C D| := by
    rw [abs_bias (by omega)]
    have h3 : gap (Gl q l) (1 + Gl q l) x ≤ ‖(gap (Gl q l) (1 + Gl q l) x : ℂ)‖ := by
      rw [Complex.norm_real]; exact le_abs_self _
    have h4 := norm_sub_norm_le (gap (Gl q l) (1 + Gl q l) x : ℂ) (dlt l (ext0 C) (ext0 D) m)
    rw [norm_sub_rev] at h4
    linarith
  have hother : ∀ A B : Fin l → Fin q, A ≠ B → ¬ (LittPair A B ∨ LittPair B A) → |bias m A B| < |bias m C D| := by
    intro A B hne hn'
    push Not at hn'
    have key : ∀ A B : Fin l → Fin q, A ≠ B → ¬ LittPair A B → 0 ≤ gW l (ext0 A) (ext0 B) → |bias m A B| < |bias m C D| := by
      intro A B hne hn' hg
      have h5 := h1 _ _ (ne_iff.1 hne) hg (fun h => hn' ((conj_iff hl2).1 ⟨h, hne⟩)) m hm0 hx
      rw [← hxd, ← abs_bias (by omega)] at h5
      linarith
    rcases le_total 0 (gW l (ext0 A) (ext0 B)) with h | h
    · exact key A B hne hn'.1 h
    · have := key B A hne.symm hn'.2 (by unfold gW at *; linarith)
      rwa [bias_swap, abs_neg] at this
  have heq : ∀ A B : Fin l → Fin q, LittPair A B ∨ LittPair B A → |bias m A B| = |bias m C D| := by
    rintro A B (h | h)
    · rw [litt_bias (by omega) h hCD]
    · rw [← litt_bias (by omega) h hCD m, bias_swap m A B, abs_neg]
  intro A B
  constructor
  · rintro ⟨hne, h⟩
    by_contra h'
    exact absurd (h C D hCne) (not_le.2 (hother A B hne h'))
  · intro h
    refine ⟨?_, fun A' B' hne => ?_⟩
    · rcases h with h | h
      · exact litt_ne (by omega) h
      · exact (litt_ne (by omega) h).symm
    · rw [heq A B h]
      by_cases h' : LittPair A' B' ∨ LittPair B' A'
      · exact (heq A' B' h').le
      · exact (hother A' B' hne h').le

omit [NeZero q] in
theorem gap_tendsto {h x : ℕ → ℝ} {G y : ℝ} (hh : Tendsto h atTop (𝓝 G)) (hx : Tendsto x atTop (𝓝 y)) (hG : -1 < G) (hy : 0 < y) :
    Tendsto (fun l => gap (h l) (1 + h l) (x l)) atTop (𝓝 (gap G (1 + G) y)) := by
  have h1 := (gap_continuousAt hG hy).tendsto
  generalize gap = f at h1 ⊢
  have h2 : Tendsto (fun l => (h l, x l)) atTop (𝓝 (G, y)) := hh.prodMk_nhds hx
  exact h1.comp h2

/-- The two functions at a time a little before the threshold. -/
theorem lower_aux (hq : 2 ≤ q) {x0 x : ℝ} (hx0 : IsThr (1 / ((q:ℝ) - 1)) (1 + (q:ℝ)⁻¹) x0) (hx : 0 < x) (hxx : x < x0) :
    ∃ d, 0 < d ∧ ∀ᶠ l : ℕ in atTop, ∃ N : ℕ, 0 < N ∧ (∀ n : ℕ, (n:ℝ) ≤ x * (q:ℝ) ^ l → n ≤ N) ∧
      10 ^ 31 * ((l:ℝ) + 4) / N < d / 8 ∧
      gap (Gl q l) (1 + Gl q l) (N * c0 q l) + d / 2 < gap (Gl q l) (1 + Gl q l) (N * c0 q l * (1 + (q:ℝ)⁻¹)) := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hqr : (0:ℝ) < q := by linarith
  set G := 1 / ((q:ℝ) - 1) with hG
  set c := 1 + (q:ℝ)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hG0 : 0 < G := div_pos one_pos (by linarith)
  have hlt := hx0.2.2.2 x hx hxx
  have hcq : ∀ l, (q:ℝ) ^ l * c0 q l = 1 := fun l => by unfold c0; rw [← mul_pow, mul_inv_cancel₀ hqr.ne', one_pow]
  have hcp : ∀ l, 0 < c0 q l := fun l => c0_pos
  have hc00 : Tendsto (c0 q) atTop (𝓝 0) := by
    obtain ⟨h0, h1⟩ := inv_bounds hq
    exact tendsto_pow_atTop_nhds_zero_of_lt_one h0.le (by linarith)
  let N : ℕ → ℕ := fun l => ⌊x * (q:ℝ) ^ l⌋₊
  have hNle : ∀ l, (N l : ℝ) ≤ x * (q:ℝ) ^ l := fun l => Nat.floor_le (by positivity)
  have hNge : ∀ l, x * (q:ℝ) ^ l - 1 ≤ N l := fun l => by have := Nat.lt_floor_add_one (x * (q:ℝ) ^ l); linarith
  have hxt : Tendsto (fun l => (N l : ℝ) * c0 q l) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun l => x - c0 q l) (h := fun _ => x) ?_ tendsto_const_nhds (fun l => ?_) fun l => ?_
    · simpa using hc00.const_sub x
    · calc x - c0 q l = (x * (q:ℝ) ^ l - 1) * c0 q l := by rw [sub_mul, mul_assoc, hcq]; ring
        _ ≤ _ := by have := hcp l; gcongr; exact hNge l
    · calc _ ≤ x * (q:ℝ) ^ l * c0 q l := by have := hcp l; gcongr; exact hNle l
        _ = x := by rw [mul_assoc, hcq, mul_one]
  have hGt := Gl_tendsto (q := q) hq
  have t1 : Tendsto (fun l => gap (Gl q l) (1 + Gl q l) (N l * c0 q l)) atTop (𝓝 (gap G (1 + G) x)) :=
    gap_tendsto hGt hxt (by linarith) hx
  have t2 : Tendsto (fun l => gap (Gl q l) (1 + Gl q l) (N l * c0 q l * c)) atTop (𝓝 (gap G (1 + G) (c * x))) := by
    have := hxt.mul_const c
    rw [mul_comm x c] at this
    exact gap_tendsto hGt this (by linarith) (by positivity)
  set d := gap G (1 + G) (c * x) - gap G (1 + G) x with hd
  have hd0 : 0 < d := sub_pos.2 hlt
  have hsm := (c0_mul_tendsto hq).eventually (gt_mem_nhds (show (0:ℝ) < d / 8 * (x / 2) / 10 ^ 31 by positivity))
  refine ⟨d, hd0, ?_⟩
  filter_upwards [t1.eventually (gt_mem_nhds (show gap G (1 + G) x < gap G (1 + G) x + d / 4 by linarith)),
    t2.eventually (lt_mem_nhds (show gap G (1 + G) (c * x) - d / 4 < gap G (1 + G) (c * x) by linarith)),
    hxt.eventually (lt_mem_nhds (show x / 2 < x by linarith)), hsm] with l a1 a2 a3 hsm
  have hNR : (0:ℝ) < N l := by
    by_contra h
    have : (N l : ℝ) * c0 q l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hcp l).le
    linarith
  have hN0 : 0 < N l := by exact_mod_cast hNR
  have herr : 10 ^ 31 * ((l:ℝ) + 4) / N l < d / 8 := by
    rw [lt_div_iff₀ (by positivity)] at hsm
    have := hcp l
    have e1 : 10 ^ 31 * ((l:ℝ) + 4) / N l = c0 q l * (l + 4) * 10 ^ 31 / (N l * c0 q l) := by field_simp
    rw [e1, div_lt_iff₀ (by positivity)]
    calc _ < d / 8 * (x / 2) := hsm
      _ ≤ _ := by gcongr
  exact ⟨N l, hN0, fun n hn => Nat.le_floor hn, herr, by linarith⟩

/-- Lower bound: the bets are not settled at `(x0 - ε) q ^ l`. -/
theorem lower (hq : 2 ≤ q) {x0 x : ℝ} (hx0 : IsThr (1 / ((q:ℝ) - 1)) (1 + (q:ℝ)⁻¹) x0) (hx : 0 < x) (hxx : x < x0) :
    ∀ᶠ l in atTop, ∀ n : ℕ, settled q l n → x * (q:ℝ) ^ l < n := by
  obtain ⟨d, hd0, hev⟩ := lower_aux hq hx0 hx hxx
  filter_upwards [hev, large_ev hq, eventually_ge_atTop 3] with l ⟨N, hN0, hle, herr, hgap⟩ hl hl3 n hn
  by_contra hnot
  push Not at hnot
  have hnN : n ≤ N := hle n hnot
  have hyp : 0 < (q:ℝ)⁻¹ := (inv_bounds hq).1
  have hc0 : 0 < c0 q l := c0_pos
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  -- the conjectured pair
  obtain ⟨C, D, hCD⟩ := exists_litt hq l
  have hCne := litt_ne (by omega) hCD
  have b1 := conj_bound hq hl (by omega) (ne_iff.1 hCne) ((conj_iff (by omega)).2 hCD).1 hN0
  -- the rival
  let zero : Fin q := ⟨0, by omega⟩
  let one : Fin q := ⟨1, by omega⟩
  have h01 : one ≠ zero := by simp [one, zero, Fin.ext_iff]
  let A : Fin l → Fin q := fun i => if i.val < 2 then one else zero
  let B : Fin l → Fin q := fun _ => zero
  have hz : zero = 0 := by ext; simp [zero]
  have hB : ∀ i < l, ext0 B i = zero := fun i hi => ext0_apply _ hi
  have hA0 : ext0 A 0 = one := by rw [ext0_apply _ (by omega)]; simp [A]
  have hA1 : ext0 A 1 = one := by rw [ext0_apply _ (by omega)]; simp [A]
  have hA2 : ∀ i, 2 ≤ i → ext0 A i = zero := fun i hi => by
    by_cases h : i < l
    · rw [ext0_apply _ h]; simp only [A]; rw [if_neg (by omega)]
    · simp [ext0, h, hz]
  have hABne : A ≠ B := fun h => by have := congrFun h ⟨0, by omega⟩; simp [A, B] at this; exact h01 this
  obtain ⟨v1, v2, v3⟩ := rival_values hl3 h01 hB hA0 hA1 hA2
  have hGl0 : 0 ≤ Gl q l := by rw [← vv_const hB]; exact vv_nonneg _ _ _
  have b2 := delta_gap hq hl (ne_iff.1 hABne) (by rw [v3]; linarith) (by rw [v1]; exact hGl0) hN0
  rw [v1, v2, v3, Real.sqrt_sq (by linarith), ← mul_assoc] at b2
  -- comparison
  have b3 := ((hn N hnN C D).2 (Or.inl hCD)).2 A B hABne
  rw [abs_bias (by omega), abs_bias (by omega)] at b3
  have b4 := norm_sub_norm_le (gap (Gl q l) (1 + Gl q l) (N * c0 q l * (1 + (q:ℝ)⁻¹)) : ℂ) (dlt l (ext0 A) (ext0 B) N)
  rw [norm_sub_rev, Complex.norm_real] at b4
  have b5 := norm_sub_norm_le (dlt l (ext0 C) (ext0 D) N) (gap (Gl q l) (1 + Gl q l) (N * c0 q l) : ℂ)
  rw [Complex.norm_real] at b5
  have b6 := le_abs_self (gap (Gl q l) (1 + Gl q l) (N * c0 q l * (1 + (q:ℝ)⁻¹)))
  have hh1 := Gl_lt_one hq l
  have b7 : 0 ≤ gap (Gl q l) (1 + Gl q l) (N * c0 q l) := by
    rw [gap_parts hGl0 hh1 (by linarith) (by positivity)]
    exact mul_nonneg (by have := Real.pi_pos; positivity) (integral_nonneg fun v => dens_nonneg hGl0 hh1 v)
  rw [Real.norm_eq_abs] at b4 b5
  rw [abs_of_nonneg b7] at b5
  linarith

omit [NeZero q] in
/-- **The threshold in Litt's game.** For every alphabet of `q ≥ 2` letters there is one and only one `x > 0` with
`J q x = J q ((1 + 1 / q) x)`. For long words the bets are settled from some time on, and the first such time divided by
`q ^ l` tends to `x`. -/
theorem litt_threshold (q : ℕ) (hq : 2 ≤ q) :
    ∃ x : ℝ, (0 < x ∧ J q x = J q ((1 + 1 / (q:ℝ)) * x)) ∧ (∀ y : ℝ, 0 < y → J q y = J q ((1 + 1 / (q:ℝ)) * y) → y = x) ∧
      (∀ᶠ l in atTop, ∃ n, settled q l n) ∧ Tendsto (fun l => (n0 q l : ℝ) / (q:ℝ) ^ l) atTop (𝓝 x) := by
  have : NeZero q := ⟨by omega⟩
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hqr : (0:ℝ) < q := by linarith
  have hyp : 0 < (q:ℝ)⁻¹ := by positivity
  obtain ⟨x, hx⟩ := exists_thr (G := 1 / ((q:ℝ) - 1)) (c := 1 + (q:ℝ)⁻¹) (div_pos one_pos (by linarith))
    (by rw [div_le_one (by linarith)]; linarith) (by linarith)
  have hx' := hx
  obtain ⟨h1, h2, h3, h4⟩ := hx'
  have hset : ∀ᶠ l in atTop, ∃ n, settled q l n := by
    filter_upwards [upper hq hx one_pos] with l hl
    obtain ⟨n, hn⟩ := exists_nat_ge ((x + 1) * (q:ℝ) ^ l)
    exact ⟨n, hl n hn⟩
  refine ⟨x, ⟨h1, ?_⟩, fun y hy he => ?_, hset, ?_⟩
  · rw [J_eq, J_eq, one_div (q:ℝ)]; exact h2
  · rw [J_eq, J_eq, one_div (q:ℝ)] at he
    rcases lt_trichotomy y x with h | h | h
    · exact absurd he (h4 y hy h).ne
    · exact h
    · exact absurd he (h3 y h _ le_rfl).ne'
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set e := min (ε / 2) (x / 2) with he
    have he0 : 0 < e := lt_min (by linarith) (by linarith)
    have e1 : e ≤ ε / 2 := min_le_left _ _
    have e2 : e ≤ x / 2 := min_le_right _ _
    have hc00 : Tendsto (fun l : ℕ => ((q:ℝ)⁻¹) ^ l) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hyp.le (by linarith [(inv_bounds hq).2])
    filter_upwards [upper hq hx he0, lower hq hx (show 0 < x - e by linarith) (by linarith), hset,
      hc00.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))] with l u1 u2 u3 u4
    have hql : (0:ℝ) < (q:ℝ) ^ l := by positivity
    have f1 : settled q l (n0 q l) := by
      obtain ⟨n, hn⟩ := u3
      exact Nat.sInf_mem (s := {n | settled q l n}) ⟨n, hn⟩
    have f2 := u2 _ f1
    have f3 : (n0 q l : ℝ) < (x + e) * (q:ℝ) ^ l + 1 := by
      have g1 : n0 q l ≤ ⌈(x + e) * (q:ℝ) ^ l⌉₊ := Nat.sInf_le (u1 _ (Nat.le_ceil _))
      have g2 := Nat.ceil_lt_add_one (show 0 ≤ (x + e) * (q:ℝ) ^ l by positivity)
      have g3 : (n0 q l : ℝ) ≤ ⌈(x + e) * (q:ℝ) ^ l⌉₊ := by exact_mod_cast g1
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : x - e < (n0 q l : ℝ) / (q:ℝ) ^ l := by rwa [lt_div_iff₀ hql]
      linarith
    · have h5 : (n0 q l : ℝ) / (q:ℝ) ^ l < x + e + ((q:ℝ)⁻¹) ^ l := by
        rw [div_lt_iff₀ hql, add_mul, ← mul_pow, inv_mul_cancel₀ hqr.ne', one_pow]; exact f3
      linarith

end LittThreshold
