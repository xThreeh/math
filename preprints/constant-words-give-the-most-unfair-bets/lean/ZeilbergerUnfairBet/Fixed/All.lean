import ZeilbergerUnfairBet.Fixed.Bound
import ZeilbergerUnfairBet.Fixed.Tail
import ZeilbergerUnfairBet.Fixed.Fair
import ZeilbergerUnfairBet.Threshold.Main

/-!
# The conjecture of Ekhad and Zeilberger for every length and every alphabet

The asymptotic formula of Janson, Nica and Segert for two words of the same length, and the most unfair bets from some
number of letters on.
-/

open Finset LittThreshold ZeilbergerUnfairBet Filter Topology

namespace LittFixed

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ}

theorem res_ext0 (A : Fin l → Fin q) : res l (ext0 A) = A := by funext i; simp [res, ext0]

/-- The value `D(A, B)`. -/
theorem denom_eW (hl : 0 < l) (A B : Fin l → Fin q) : (denomInt q l A B : ℝ) = (q:ℝ) ^ l * eW l (ext0 A) (ext0 B) := by
  rw [denomInt]; push_cast
  rw [corr_vv hl, corr_vv hl, corr_vv hl, corr_vv hl, eW]; ring

theorem denomInt_swap (A B : Fin l → Fin q) : denomInt q l B A = denomInt q l A B := by unfold denomInt; ring

theorem asymptotic_pos (hq : 2 ≤ q) (hl : 0 < l) {A B : Fin l → Fin q} (hAB : A ≠ B) (hgt : corr q l A A < corr q l B B) :
    Tendsto (fun n : ℕ => Real.sqrt n * bias n A B) atTop
      (𝓝 (((corr q l B B : ℝ) - corr q l A A) / (2 * Real.sqrt (Real.pi * denomInt q l A B)))) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hql : (0:ℝ) < (q:ℝ) ^ l := by positivity
  have hne := ne_iff.1 hAB
  have hg : 0 < gW l (ext0 A) (ext0 B) := by
    have h1 : (corr q l A A : ℝ) < corr q l B B := by exact_mod_cast hgt
    rw [corr_vv hl, corr_vv hl] at h1
    rw [gW]; linarith [lt_of_mul_lt_mul_left h1 hql.le]
  have hE := eW_pos hl hne hg.ne'
  have hT := gap_pos hl hne hg.ne'
  have hT0 : 0 < tW l (ext0 A) (ext0 B) := by nlinarith [sq_nonneg (gW l (ext0 A) (ext0 B))]
  have hc := c0_pos (q := q) (l := l)
  have hcq : (q:ℝ) ^ l * c0 q l = 1 := by unfold c0; rw [← mul_pow, mul_inv_cancel₀ hqr.ne', one_pow]
  have hd : ∃ d : Fin q, (fun _ => d) ≠ res l (ext0 A) ∧ (fun _ => d) ≠ res l (ext0 B) := by
    rw [res_ext0, res_ext0]
    by_contra h
    push Not at h
    have hconst : ∀ (C : Fin l → Fin q) d, (fun _ => d) = C → vv l (ext0 C) (ext0 C) = Gl q l := by
      rintro C d rfl
      rw [vv, Gl]
      refine sum_congr rfl fun s hs => ?_
      have hs' := mem_range.1 hs
      have : Shift l (ext0 fun _ : Fin l => d) (ext0 fun _ : Fin l => d) s := fun i hi => by
        simp [ext0, hi, show i < l by omega]
      by_cases h0 : 0 < s <;> simp [h0, this]
    have h01 : (fun _ : Fin l => (⟨0, by omega⟩ : Fin q)) ≠ fun _ => ⟨1, by omega⟩ := fun h1 => by
      have := congrFun h1 ⟨0, hl⟩; simp at this
    rw [gW] at hg
    have k0 := h ⟨0, by omega⟩
    have k1 := h ⟨1, by omega⟩
    by_cases a0 : (fun _ : Fin l => (⟨0, by omega⟩ : Fin q)) = A
    · have b1 := k1 fun h2 => h01 (a0.trans h2.symm)
      rw [hconst A _ a0, hconst B _ b1] at hg; linarith
    · have b0 := k0 a0
      have a1 : (fun _ : Fin l => (⟨1, by omega⟩ : Fin q)) = A := by
        by_contra h2; exact h01 (b0.trans (k1 h2).symm)
      rw [hconst A _ a1, hconst B _ b0] at hg; linarith
  obtain ⟨K, hK⟩ := delta_fixed hq hl hne hd hg
  set g := gW l (ext0 A) (ext0 B) with hgd
  set t := Real.sqrt (tW l (ext0 A) (ext0 B)) with ht
  set s := c0 q l * eW l (ext0 A) (ext0 B) with hs
  have hs0 : 0 < s := mul_pos hc hE
  have hg1 : g < 1 := by
    have h1 := (vv_le l (ext0 B) (ext0 B)).trans_lt (Gl_lt_one hq l)
    have h2 := vv_nonneg l (ext0 A) (ext0 A)
    rw [hgd, gW]; linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := ((gap_tail (T := t) (Real.sqrt_pos.2 hT0) hg.le hg1).comp (hnat.atTop_mul_const hs0)).const_mul (Real.sqrt s)⁻¹
  have elim : (Real.sqrt s)⁻¹ * (g / (2 * Real.sqrt Real.pi)) =
      ((corr q l B B : ℝ) - corr q l A A) / (2 * Real.sqrt (Real.pi * denomInt q l A B)) := by
    have e1 : (denomInt q l A B : ℝ) = ((q:ℝ) ^ l) ^ 2 * s := by
      rw [denom_eW hl, hs]; linear_combination (-((q:ℝ) ^ l * eW l (ext0 A) (ext0 B))) * hcq
    have e2 : (corr q l B B : ℝ) - corr q l A A = (q:ℝ) ^ l * g := by rw [corr_vv hl, corr_vv hl, hgd, gW]; ring
    have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    rw [e1, e2, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (show 0 ≤ ((q:ℝ) ^ l) ^ 2 by positivity) s, Real.sqrt_sq hql.le]
    field_simp
  rw [elim] at h1
  have h2 : Tendsto (fun n : ℕ => K / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hnat)
  have h3 : Tendsto (fun n : ℕ => Real.sqrt n * bias n A B - (Real.sqrt s)⁻¹ * (Real.sqrt (n * s) * gap g t (n * s))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
    have h4 := hK n hn
    rw [dlt_bias hl, ← Complex.ofReal_sub, Complex.norm_real] at h4
    have e3 : Real.sqrt n * bias n A B - (Real.sqrt s)⁻¹ * (Real.sqrt (n * s) * gap g t (n * s)) =
        Real.sqrt n * (bias n A B - gap g t (n * s)) := by
      rw [Real.sqrt_mul hnR.le]; field_simp
    rw [e3, norm_mul, Real.norm_of_nonneg hsn.le]
    calc _ ≤ Real.sqrt n * (K / n) := mul_le_mul_of_nonneg_left h4 hsn.le
      _ = K / Real.sqrt n := by
          have := Real.sq_sqrt hnR.le
          rw [mul_div_assoc', div_eq_div_iff hnR.ne' hsn.ne']; linear_combination K * this
  have h5 := h3.add h1
  rw [zero_add] at h5
  refine h5.congr fun n => ?_
  simp only [Function.comp]
  ring

/-- **The formula of Janson, Nica and Segert**, for two different words of the same length. -/
theorem asymptotic (hq : 2 ≤ q) (hl : 0 < l) {A B : Fin l → Fin q} (hAB : A ≠ B) :
    Tendsto (fun n : ℕ => Real.sqrt n * bias n A B) atTop
      (𝓝 (((corr q l B B : ℝ) - corr q l A A) / (2 * Real.sqrt (Real.pi * denomInt q l A B)))) := by
  rcases lt_trichotomy (corr q l A A) (corr q l B B) with h | h | h
  · exact asymptotic_pos hq hl hAB h
  · have hql : (0:ℝ) < (q:ℝ) ^ l := by
      have : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      positivity
    have h1 : vv l (ext0 A) (ext0 A) = vv l (ext0 B) (ext0 B) := by
      have h2 : (corr q l A A : ℝ) = corr q l B B := by exact_mod_cast h
      rw [corr_vv hl, corr_vv hl] at h2
      exact mul_left_cancel₀ hql.ne' h2
    have h3 : ∀ n, bias n A B = 0 := fun n => by
      have := dlt_fair hq (ne_iff.1 hAB) h1 n
      rw [dlt_bias hl] at this; exact_mod_cast this
    simp [h3, h]
  · have h1 := (asymptotic_pos hq hl hAB.symm h).neg
    have e : -(((corr q l A A : ℝ) - corr q l B B) / (2 * Real.sqrt (Real.pi * denomInt q l B A))) =
        ((corr q l B B : ℝ) - corr q l A A) / (2 * Real.sqrt (Real.pi * denomInt q l A B)) := by
      rw [denomInt_swap]; ring
    rw [e] at h1
    refine h1.congr fun n => ?_
    rw [bias_swap n A B]; ring

theorem extremal_iff (hl : 2 ≤ l) (A B : Fin l → Fin q) : isExtremalPair l q hl A B ↔ LittPair A B := by
  constructor
  · rintro ⟨c, d, hcd, hB, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨c, d, hcd, hB, Or.inr fun i => ?_⟩
      split_ifs with h
      · rw [← h2]; congr 1; ext; simp; omega
      · exact h1 i (by have := i.2; omega)
    · refine ⟨c, d, hcd, hB, Or.inl fun i => ?_⟩
      split_ifs with h
      · rw [← h1]; congr 1; ext; exact h
      · exact h2 i (by omega)
  · rintro ⟨c, d, hcd, hB, h | h⟩
    · exact ⟨c, d, hcd, hB, Or.inr ⟨by rw [h]; simp, fun i hi => by rw [h, if_neg (by omega)]⟩⟩
    · exact ⟨c, d, hcd, hB, Or.inl ⟨fun i hi => by rw [h, if_neg (by omega)], by rw [h, if_pos (by simp only; omega)]⟩⟩

/-- The square of the limit. -/
noncomputable def lim (A B : Fin l → Fin q) : ℝ :=
  ((corr q l B B : ℝ) - corr q l A A) / (2 * Real.sqrt (Real.pi * denomInt q l A B))

theorem lim_swap (A B : Fin l → Fin q) : lim B A = -lim A B := by unfold lim; rw [denomInt_swap]; ring

theorem lim_sq {A B : Fin l → Fin q} (hD : 0 < denomInt q l A B) :
    lim A B ^ 2 = ((corr q l B B : ℝ) - corr q l A A) ^ 2 / (4 * (Real.pi * denomInt q l A B)) := by
  have hD' : (0:ℝ) < denomInt q l A B := by exact_mod_cast hD
  rw [lim, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le hD'.le)]; norm_num

theorem lim_lt (hq : 2 ≤ q) (hl : 2 ≤ l) {A B : Fin l → Fin q} (hgt : corr q l A A < corr q l B B) (h : ¬ LittPair A B) :
    lim A B ^ 2 < (cMax q l : ℝ) ^ 2 / (4 * (Real.pi * (q:ℝ) ^ l)) := by
  obtain ⟨hD, hle⟩ := zeilberger_most_unfair_bet hq hl A B hgt
  have hne := fun he => h ((extremal_iff hl A B).1 ((zeilberger_most_unfair_bet_eq_iff hq hl A B hgt).1 he))
  have hlt := lt_of_le_of_ne hle hne
  have h1 : (q:ℝ) ^ l * ((corr q l B B : ℝ) - corr q l A A) ^ 2 < (cMax q l : ℝ) ^ 2 * denomInt q l A B := by exact_mod_cast hlt
  have hD' : (0:ℝ) < denomInt q l A B := by exact_mod_cast hD
  have hqr : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp := Real.pi_pos
  rw [lim_sq hD, div_lt_div_iff₀ (by positivity) (by positivity)]
  have := mul_lt_mul_of_pos_left h1 (show 0 < 4 * Real.pi by positivity)
  linarith

theorem lim_litt (hq : 2 ≤ q) (hl : 2 ≤ l) {A B : Fin l → Fin q} (h : LittPair A B) :
    corr q l A A < corr q l B B ∧ lim A B ^ 2 = (cMax q l : ℝ) ^ 2 / (4 * (Real.pi * (q:ℝ) ^ l)) := by
  have hAB := litt_ne (by omega) h
  have hgt : corr q l A A < corr q l B B := by
    obtain ⟨c, hB, hs⟩ := (conj_iff hl).2 h |>.1
    obtain ⟨h1, _, _⟩ := conj_values hl hB (ne_iff.1 hAB) hs
    have hG : 0 < Gl q l := by
      have hqr : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      rw [Gl]
      refine sum_pos' (fun s _ => ?_) ⟨1, mem_range.2 (by omega), ?_⟩
      · split_ifs <;> positivity
      · rw [if_pos (by norm_num)]; positivity
    have hqr : (0:ℝ) < (q:ℝ) ^ l := by
      have : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      positivity
    have h2 : (corr q l A A : ℝ) < corr q l B B := by
      rw [corr_vv (by omega), corr_vv (by omega)]
      rw [gW] at h1
      exact mul_lt_mul_of_pos_left (by linarith) hqr
    exact_mod_cast h2
  refine ⟨hgt, ?_⟩
  obtain ⟨hD, _⟩ := zeilberger_most_unfair_bet hq hl A B hgt
  have he := (zeilberger_most_unfair_bet_eq_iff hq hl A B hgt).2 ((extremal_iff hl A B).2 h)
  have h1 : (q:ℝ) ^ l * ((corr q l B B : ℝ) - corr q l A A) ^ 2 = (cMax q l : ℝ) ^ 2 * denomInt q l A B := by exact_mod_cast he
  have hD' : (0:ℝ) < denomInt q l A B := by exact_mod_cast hD
  have hqr : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp := Real.pi_pos
  rw [lim_sq hD, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (4 * Real.pi) * h1

/-- **The conjecture of Ekhad and Zeilberger**, for every length `l ≥ 2` and every alphabet of `q ≥ 2` letters: from some
number of letters on, the most unfair bets are `c ⋯ c` against `d c ⋯ c` or `c ⋯ c d`, in any order, and no other. -/
theorem ekhad_zeilberger (q l : ℕ) (hq : 2 ≤ q) (hl : 2 ≤ l) : ∃ n, settled q l n := by
  have : NeZero q := ⟨by omega⟩
  have hl0 : 0 < l := by omega
  obtain ⟨C, D, hCD⟩ := exists_litt hq l
  have hCne := litt_ne hl0 hCD
  have hL := (lim_litt hq hl hCD).2
  -- every other pair loses in the end
  have key : ∀ A B : Fin l → Fin q, A ≠ B → ¬ (LittPair A B ∨ LittPair B A) → ∀ᶠ n : ℕ in atTop, |bias n A B| < |bias n C D| := by
    intro A B hAB hno
    have hlt : lim A B ^ 2 < lim C D ^ 2 := by
      rw [hL]
      rcases lt_trichotomy (corr q l A A) (corr q l B B) with h | h | h
      · exact lim_lt hq hl h fun h1 => hno (Or.inl h1)
      · have : lim A B = 0 := by rw [lim, h, sub_self, zero_div]
        rw [this, ← hL]
        have h2 := (lim_litt hq hl hCD).1
        have hD := (zeilberger_most_unfair_bet hq hl C D h2).1
        have hD' : (0:ℝ) < denomInt q l C D := by exact_mod_cast hD
        have h3 : (corr q l C C : ℝ) < corr q l D D := by exact_mod_cast h2
        have : 0 < lim C D := div_pos (by linarith) (by have := Real.pi_pos; positivity)
        simpa using pow_pos this 2
      · have := lim_lt hq hl h fun h1 => hno (Or.inr h1)
        rwa [lim_swap, neg_sq] at this
    have h1 := (asymptotic hq hl0 hAB).abs
    have h2 := (asymptotic hq hl0 hCne).abs
    filter_upwards [h1.eventually_lt h2 (sq_lt_sq.1 hlt), eventually_gt_atTop 0] with n hn hn0
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    rw [abs_mul, abs_mul, abs_of_pos hs] at hn
    exact lt_of_mul_lt_mul_left hn hs.le
  have hall : ∀ᶠ n : ℕ in atTop, ∀ A B : Fin l → Fin q, A ≠ B → ¬ (LittPair A B ∨ LittPair B A) → |bias n A B| < |bias n C D| := by
    refine eventually_all.2 fun A => eventually_all.2 fun B => ?_
    by_cases h1 : A = B
    · exact Eventually.of_forall fun n h => absurd h1 h
    by_cases h2 : LittPair A B ∨ LittPair B A
    · exact Eventually.of_forall fun n _ h => absurd h2 h
    exact (key A B h1 h2).mono fun n hn _ _ => hn
  obtain ⟨n, hn⟩ := eventually_atTop.1 hall
  have hlitt : ∀ m, ∀ A B : Fin l → Fin q, LittPair A B ∨ LittPair B A → |bias m A B| = |bias m C D| := by
    rintro m A B (h | h)
    · rw [litt_bias hl0 h hCD]
    · rw [bias_swap m B A, abs_neg, litt_bias hl0 h hCD]
  refine ⟨n, fun m hm A B => ⟨fun h => ?_, fun h => ⟨?_, fun A' B' hne => ?_⟩⟩⟩
  · by_contra hno
    exact absurd (h.2 C D hCne) (not_le.2 (hn m hm A B h.1 hno))
  · rcases h with h | h
    · exact litt_ne hl0 h
    · exact (litt_ne hl0 h).symm
  · rw [hlitt m A B h]
    by_cases h2 : LittPair A' B' ∨ LittPair B' A'
    · exact (hlitt m A' B' h2).le
    · exact (hn m hm A' B' hne h2).le

#print axioms ekhad_zeilberger
#print axioms asymptotic

end LittFixed
