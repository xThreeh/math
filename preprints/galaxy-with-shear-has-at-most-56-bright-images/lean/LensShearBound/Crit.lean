import LensShearBound.Count
import LensShearBound.Branch

/-!
# The critical points on the level line

There are at most 54, and the direction of the line can be chosen so that it avoids the zeros of
the derivative of `Fl`.
-/

open Complex Set ComplexConjugate Filter Topology

namespace LensShearBound

theorem encard_le_of_finset {α : Type*} {s : Set α} {n : ℕ}
    (h : ∀ t : Finset α, ↑t ⊆ s → t.card ≤ n) : s.encard ≤ n := by
  by_contra hn
  push Not at hn
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ s.encard := by
    push_cast; exact Order.add_one_le_of_lt hn
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h1
  have hf : t.Finite := Set.finite_of_encard_eq_coe ht
  have h2 := h hf.toFinset (by simpa using hts)
  rw [hf.encard_eq_coe_toFinset_card] at ht
  have h3 : hf.toFinset.card = n + 1 := by exact_mod_cast ht
  omega

theorem finite_of_finset {α : Type*} {s : Set α} {n : ℕ}
    (h : ∀ t : Finset α, ↑t ⊆ s → t.card ≤ n) : s.Finite :=
  Set.finite_of_encard_le_coe (encard_le_of_finset h)

theorem exp_mul_conj (θ : ℝ) : exp (θ * I) * conj (exp (θ * I)) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp

variable {k : ℝ} {β : ℂ}

theorem cusp_eval (hk : 0 < k) {θ : ℝ} {u : ℂ} (hu : u ∈ Strip) (h1 : g1 k β u = exp (θ * I))
    (h : exp (θ * I) ^ 3 * conj (g2 k u) = g2 k u) :
    (cuspPoly k β).eval (exp (θ * I)) = 0 := by
  have hs := sin_ne_zero_of_strip hu
  refine eval_cuspPoly hk (exp_mul_conj θ) hs (sin_sq_add_cos_sq u) ?_ h
  rw [← h1, g1]; field_simp; ring

/-- The angles where the branch is not smooth. -/
theorem exists_bad (hk : 0 < k) (hβ : ‖β‖ < 1) (b : ℝ) : ∃ B : Finset ℝ, B.card ≤ 2 ∧
    (∀ θ ∈ Ioo b (b + 2 * Real.pi), ¬ Good k β θ → θ ∈ B) ∧ ∀ θ ∈ B, ¬ Good k β θ := by
  classical
  let P : Polynomial ℂ := Polynomial.X ^ 2 + (Polynomial.C (-2 * (β.re : ℂ)) * Polynomial.X
    + Polynomial.C 1)
  have hdeg : P.natDegree = 2 := by
    simp only [P]; compute_degree!
  have hP : P ≠ 0 := by rintro h; rw [h] at hdeg; simp at hdeg
  obtain ⟨B, hB, h⟩ := exists_angles hP b
  refine ⟨B.filter fun θ => ¬ Good k β θ, (Finset.card_filter_le _ _).trans (hdeg ▸ hB),
    fun θ hθ hg => Finset.mem_filter.2 ⟨h θ hθ ?_, hg⟩, fun θ hθ => (Finset.mem_filter.1 hθ).2⟩
  have h1 := re_of_not_good hk hβ hg
  have h2 := exp_mul_conj θ
  have h3 := add_conj (exp (θ * I))
  rw [h1] at h3
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  push_cast at h3
  linear_combination -h2 + exp (θ * I) * h3

/-- Every number of modulus one, except the base point, is reached once in an open turn. -/
theorem exists_angle {w : ℂ} (hw : ‖w‖ = 1) (b : ℝ) (hb : w ≠ exp (b * I)) :
    ∃ θ ∈ Ioo b (b + 2 * Real.pi), w = exp (θ * I) := by
  have h1 : exp (toIocMod Real.two_pi_pos b (arg w) * I) = w := by
    rw [toIocMod]
    have : ((arg w - toIocDiv Real.two_pi_pos b (arg w) • (2 * Real.pi) : ℝ) : ℂ) * I
        = arg w * I - (toIocDiv Real.two_pi_pos b (arg w) : ℤ) * (2 * Real.pi * I) := by
      push_cast [zsmul_eq_mul]; ring
    rw [this, exp_periodic.sub_int_mul_eq]
    have := norm_mul_exp_arg_mul_I w
    rwa [hw, ofReal_one, one_mul] at this
  have h2 := toIocMod_mem_Ioc Real.two_pi_pos b (arg w)
  refine ⟨_, ⟨h2.1, h2.2.lt_of_ne fun h => hb ?_⟩, h1.symm⟩
  rw [← h1, h]
  push_cast
  rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]

/-- If `X = (a w - conj a) i w / g` is real and `a w ≠ conj a`, then `w³ conj g = g`. -/
theorem real_imp {a w g : ℂ} (hw : w * conj w = 1) (hg : g ≠ 0)
    (hne : a * w - conj a ≠ 0) (h : ((a * w - conj a) * (I * w / g)).im = 0) :
    w ^ 3 * conj g = g := by
  have h1 := conj_eq_iff_im.2 h
  have hg' : conj g ≠ 0 := by simpa using hg
  simp only [map_mul, map_div₀, map_sub, conj_conj, conj_I] at h1
  have hw0 : conj w ≠ 0 := right_ne_zero_of_mul_eq_one hw
  have h2 : conj a * conj w - a = -conj w * (a * w - conj a) := by
    linear_combination a * hw
  rw [h2] at h1
  field_simp at h1
  have h4 : conj w ^ 2 * g - w * conj g = 0 := by linear_combination h1
  linear_combination (-w ^ 2) * h4 + g * (w * conj w + 1) * hw

theorem not_shift_mem_Ioo {b : ℝ} (n : ℤ) :
    b + n * (2 * Real.pi) ∉ Ioo b (b + 2 * Real.pi) := by
  intro hx
  have hpi := Real.pi_pos
  have h3 := hx.1
  have h4 := hx.2
  have a1 : (n : ℝ) < 1 := by nlinarith
  have a2 : (0 : ℝ) < n := by nlinarith
  have b1 : n < 1 := by exact_mod_cast a1
  have b2 : 0 < n := by exact_mod_cast a2
  omega

theorem hasDerivAt_im_Fl (hk : 0 < k) (hβ : ‖β‖ < 1) (a : ℂ) (σ m : ℝ) {x : ℝ}
    (hg : Good k β x) :
    HasDerivAt (fun θ => σ * (Fl k β a (bu k β θ)).im - m)
      (σ * (Fl1 k β a (bu k β x) * (I * exp (x * I) / g2 k (bu k β x))).im) x := by
  have h1 := hasDerivAt_bu hk hβ hg (eventually_good hβ hg)
  have h2 := (hasStrictDerivAt_Fl k β a (sin_ne_zero_of_strip (bu_mem hk hβ hg))).hasDerivAt
  have h3 : HasDerivAt (fun θ => Fl k β a (bu k β θ))
      (Fl1 k β a (bu k β x) * (I * exp (x * I) / g2 k (bu k β x))) x :=
    h2.comp_of_eq x h1 rfl
  have h4 : HasDerivAt (fun θ => (Fl k β a (bu k β θ)).im)
      (Fl1 k β a (bu k β x) * (I * exp (x * I) / g2 k (bu k β x))).im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x h3
  exact (h4.const_mul σ).sub_const m

/-- The critical points on the line. -/
theorem exists_crit (hk : 0 < k) (hβ : ‖β‖ < 1) (φ m : ℝ)
    (hreg : ∀ u ∈ Strip, (Fl k β (exp (φ * I)) u).im = m → Fl1 k β (exp (φ * I)) u ≠ 0) :
    ∃ K : Finset ℂ, K.card ≤ 54 ∧
      ∀ u ∈ Strip, ‖g1 k β u‖ = 1 → (Fl k β (exp (φ * I)) u).im = m → u ∈ K := by
  classical
  set a := exp (φ * I) with ha
  have ha1 : a * conj a = 1 := exp_mul_conj φ
  have ha0 : a ≠ 0 := exp_ne_zero _
  set b : ℝ := -2 * φ with hb
  have hw0 : a * exp (b * I) = conj a := by
    have : a * a * exp (b * I) = 1 := by
      rw [ha, ← exp_add, ← exp_add, hb]; convert exp_zero using 2; push_cast; ring
    apply mul_left_cancel₀ ha0
    rw [ha1, ← this]; ring
  obtain ⟨B, hB, hB', hB''⟩ := exists_bad hk hβ b
  obtain ⟨D, hD, hD'⟩ := exists_angles (cuspPoly_ne_zero hk β) b
  replace hD := hD.trans (natDegree_cuspPoly_le k β)
  have key : ∀ σ : ℝ, σ ≠ 0 → ∀ t : Finset ℝ,
      ↑t ⊆ {θ | θ ∈ Ioo b (b + 2 * Real.pi) ∧ θ ∉ B ∧ σ * (Fl k β a (bu k β θ)).im - m = 0} →
      t.card ≤ 27 := by
    intro σ hσ t ht
    have hgood : ∀ x ∈ Ioo b (b + 2 * Real.pi), x ∉ B → Good k β x := fun x hx hxB => by
      by_contra h; exact hxB (hB' x hx h)
    refine (card_zeros_le (h := fun θ => σ * (Fl k β a (bu k β θ)).im - m)
      (h' := fun θ => σ * (Fl1 k β a (bu k β θ) * (I * exp (θ * I) / g2 k (bu k β θ))).im)
      (B := B) (D := D) ?_ ?_ fun x hx => ht hx).trans (by omega)
    · intro x hx hxB
      exact hasDerivAt_im_Fl hk hβ a σ m (hgood x hx hxB)
    · intro x hx hxB h0
      have hg := hgood x hx hxB
      have hu := bu_mem hk hβ hg
      refine hD' x hx (cusp_eval hk hu (g1_bu hk hβ hg) ?_)
      refine real_imp (a := a) (exp_mul_conj x) (g2_ne_zero hk hu) ?_ ?_
      · intro h
        have h1 : exp (x * I) = exp (b * I) := by
          apply mul_left_cancel₀ ha0; rw [hw0]; exact sub_eq_zero.1 h
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
        have h2 : x = b + n * (2 * Real.pi) := by
          have := congrArg Complex.im hn
          simpa using this
        exact not_shift_mem_Ioo n (h2 ▸ hx)
      · have := (mul_eq_zero.1 h0).resolve_left hσ
        rwa [Fl1, g1_bu hk hβ hg] at this
  have f1 := finite_of_finset (key 1 one_ne_zero)
  have f2 := finite_of_finset (key (-1) (by norm_num))
  have c1 := key 1 one_ne_zero f1.toFinset (by rw [f1.coe_toFinset])
  have c2 := key (-1) (by norm_num) f2.toFinset (by rw [f2.coe_toFinset])
  refine ⟨f1.toFinset.image (bu k β) ∪ f2.toFinset.image (fun θ => -bu k β θ), ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := f1.toFinset) (f := bu k β)
    have := Finset.card_image_le (s := f2.toFinset) (f := fun θ => -bu k β θ)
    omega
  · intro u hu h1 hm
    obtain ⟨θ, hθ, hw⟩ := exists_angle h1 b (fun h => hreg u hu hm (by
      rw [Fl1, h, hw0, sub_self]))
    obtain ⟨hg, h2⟩ := eq_bu_or hk hβ hu hw
    have hθB : θ ∉ B := fun h => hB'' θ h hg
    rcases h2 with h2 | h2
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨θ, ?_, h2.symm⟩)
      rw [f1.mem_toFinset]
      exact ⟨hθ, hθB, by rw [← h2, hm]; ring⟩
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨θ, ?_, h2.symm⟩)
      rw [f2.mem_toFinset]
      refine ⟨hθ, hθB, ?_⟩
      rw [h2, Fl_neg, neg_im] at hm
      rw [← hm]; ring

/-- A branch cannot stay on the lines through `v`. -/
theorem no_interval (hk : 0 < k) (v : ℂ) {V : ℝ → ℂ} {x y : ℝ} (hxy : x < y)
    (hV : ∀ θ ∈ Ioo x y, V θ ∈ Strip ∧ g1 k β (V θ) = exp (θ * I) ∧
      HasDerivAt V (I * exp (θ * I) / g2 k (V θ)) θ)
    (h0 : ∀ θ ∈ Ioo x y, (exp ((-θ / 2 : ℝ) * I) * (conj (V θ) + gf k β (V θ) - v)).im = 0) :
    False := by
  have hG : ∀ θ ∈ Ioo x y, HasDerivAt (fun t => conj (V t) + gf k β (V t) - v)
      (conj (I * exp (θ * I) / g2 k (V θ)) + exp (θ * I) * (I * exp (θ * I) / g2 k (V θ))) θ := by
    intro θ hθ
    obtain ⟨h1, h2, h3⟩ := hV θ hθ
    have h4 := (hasStrictDerivAt_gf k β (sin_ne_zero_of_strip h1)).hasDerivAt.comp_of_eq θ h3 rfl
    rw [h2] at h4
    exact ((conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ h3).add h4).sub_const v
  have hzero : ∀ θ ∈ Ioo x y, conj (V θ) + gf k β (V θ) - v = 0 := by
    intro θ hθ
    have hE : HasDerivAt (fun t : ℝ => exp ((-t / 2 : ℝ) * I))
        (exp ((-θ / 2 : ℝ) * I) * (((-1 / 2 : ℝ) : ℂ) * I)) θ :=
      ((((hasDerivAt_id θ).neg.div_const 2).ofReal_comp).mul_const I).cexp
    have h1 := imCLM.hasFDerivAt.comp_hasDerivAt θ (hE.mul (hG θ hθ))
    have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 θ := hasDerivAt_const _ _
    have h3 := h1.unique (h2.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      exact h0 t ht))
    set E := exp ((-θ / 2 : ℝ) * I)
    set d := I * exp (θ * I) / g2 k (V θ)
    set Y := conj (V θ) + gf k β (V θ) - v
    have hEw : E * exp (θ * I) = conj E := by
      simp only [E]
      rw [← exp_add, ← exp_conj]; congr 1
      simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring
    have h4 : (E * (conj d + exp (θ * I) * d)).im = 0 := by
      have : E * (conj d + exp (θ * I) * d) = E * conj d + conj (E * conj d) := by
        rw [map_mul, conj_conj, ← hEw]; ring
      rw [this, add_conj]; simp
    have h5 : (E * Y).re = 0 := by
      have h6 : (E * (((-1 / 2 : ℝ) : ℂ) * I) * Y + E * (conj d + exp (θ * I) * d)).im = 0 := h3
      rw [add_im, h4, show E * (((-1 / 2 : ℝ) : ℂ) * I) * Y = ((-1 / 2 : ℝ) : ℂ) * (E * Y * I) by
        ring, im_ofReal_mul, mul_I_im] at h6
      linarith
    have h7 : E * Y = 0 := Complex.ext h5 (h0 θ hθ)
    exact (mul_eq_zero.1 h7).resolve_left (exp_ne_zero _)
  obtain ⟨D, -, hD⟩ := exists_angles (cuspPoly_ne_zero hk β) x
  have hsub : Ioo x (min y (x + 2 * Real.pi)) ⊆ (D : Set ℝ) := by
    intro θ hθ
    have hθ1 : θ ∈ Ioo x y := ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
    obtain ⟨h1, h2, h3⟩ := hV θ hθ1
    refine hD θ ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩ (cusp_eval hk h1 h2 ?_)
    have h4 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 θ := hasDerivAt_const _ _
    have h5 := (hG θ hθ1).unique (h4.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hθ1] with t ht
      exact hzero t ht))
    have hw := exp_mul_conj θ
    have hg := g2_ne_zero hk h1
    have hg' : conj (g2 k (V θ)) ≠ 0 := by simpa using hg
    simp only [map_mul, map_div₀, conj_I] at h5
    generalize exp (θ * I) = w at h5 hw ⊢
    field_simp at h5
    have h6 : I * (w ^ 2 * conj (g2 k (V θ)) - conj w * g2 k (V θ)) = 0 := by
      linear_combination h5
    have h7 := (mul_eq_zero.1 h6).resolve_left I_ne_zero
    linear_combination w * h7 + g2 k (V θ) * hw
  exact (Set.Ioo_infinite (lt_min hxy (by linarith [Real.pi_pos]))) (D.finite_toSet.subset hsub)

theorem continuousAt_psi (v : ℂ) {V : ℝ → ℂ} {θ : ℝ} (h2 : V θ ∈ Strip)
    (h4 : ContinuousAt V θ) :
    ContinuousAt (fun t : ℝ =>
      (exp ((-t / 2 : ℝ) * I) * (conj (V t) + gf k β (V t) - v)).im) θ := by
  have h5 := (hasStrictDerivAt_gf k β (sin_ne_zero_of_strip h2)).hasDerivAt.continuousAt
  have h6 : ContinuousAt (fun t => gf k β (V t)) θ := ContinuousAt.comp (f := V) h5 h4
  have h7 : ContinuousAt (fun t => conj (V t)) θ :=
    ContinuousAt.comp (f := V) continuous_conj.continuousAt h4
  have h8 : ContinuousAt (fun t : ℝ => exp ((-t / 2 : ℝ) * I)) θ := by fun_prop
  have h9 : ContinuousAt (fun t : ℝ =>
      exp ((-t / 2 : ℝ) * I) * (conj (V t) + gf k β (V t) - v)) θ :=
    h8.fun_mul ((h7.fun_add h6).fun_sub continuousAt_const)
  exact ContinuousAt.comp (g := im) continuous_im.continuousAt h9

/-- A direction that avoids the zeros of the derivative. -/
theorem exists_direction (hk : 0 < k) (hβ : ‖β‖ < 1) (v : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ, |φ| < ε ∧ ∀ u ∈ Strip, (Fl k β (exp (φ * I)) u).im = (exp (φ * I) * v).im →
      Fl1 k β (exp (φ * I)) u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set ψ : ℝ → ℂ → ℝ := fun θ u => (exp ((-θ / 2 : ℝ) * I) * (conj u + gf k β u - v)).im with hψ
  have h1 : ∀ θ ∈ Ioo (-ε) 0, Good k β θ ∧ (ψ θ (bu k β θ) = 0 ∨ ψ θ (-bu k β θ) = 0) := by
    intro θ hθ
    obtain ⟨u, hu, h2, h3⟩ := hcon (-θ / 2) (by
      rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2])
    have h4 : g1 k β u = exp (θ * I) := by
      have h5 := exp_mul_conj (-θ / 2)
      have h6 : exp ((-θ / 2 : ℝ) * I) * exp ((-θ / 2 : ℝ) * I) * exp (θ * I) = 1 := by
        rw [← exp_add, ← exp_add]; convert exp_zero using 2; push_cast; ring
      have h7 : exp ((-θ / 2 : ℝ) * I) ≠ 0 := exp_ne_zero _
      rw [Fl1] at h3
      apply mul_left_cancel₀ (mul_ne_zero h7 h7)
      rw [h6]
      linear_combination exp ((-θ / 2 : ℝ) * I) * h3 + h5
    have h8 : ψ θ u = 0 := by
      simp only [hψ]
      rw [mul_sub, mul_G, sub_im, add_im, ofReal_im, h2]; ring
    obtain ⟨hg, h9⟩ := eq_bu_or hk hβ hu h4
    refine ⟨hg, h9.imp (fun h => by rw [← h]; exact h8) (fun h => by rw [← h]; exact h8)⟩
  have hbu : ∀ θ ∈ Ioo (-ε) 0, bu k β θ ∈ Strip ∧ g1 k β (bu k β θ) = exp (θ * I) ∧
      HasDerivAt (bu k β) (I * exp (θ * I) / g2 k (bu k β θ)) θ := fun θ hθ =>
    ⟨bu_mem hk hβ (h1 θ hθ).1, g1_bu hk hβ (h1 θ hθ).1,
      hasDerivAt_bu hk hβ (h1 θ hθ).1 (eventually_good hβ (h1 θ hθ).1)⟩
  have hbu' : ∀ θ ∈ Ioo (-ε) 0, -bu k β θ ∈ Strip ∧ g1 k β (-bu k β θ) = exp (θ * I) ∧
      HasDerivAt (fun t => -bu k β t) (I * exp (θ * I) / g2 k (-bu k β θ)) θ := by
    intro θ hθ
    obtain ⟨h2, h3, h4⟩ := hbu θ hθ
    refine ⟨⟨by rw [neg_re, abs_neg]; exact h2.1, neg_ne_zero.2 h2.2⟩, ?_, ?_⟩
    · rw [← h3]; unfold g1; rw [cos_neg, sin_neg, neg_sq]
    · refine h4.neg.congr_deriv ?_
      unfold g2; rw [cos_neg, sin_neg, Odd.neg_pow (by decide), div_neg, div_neg]
  by_cases hall : ∀ θ ∈ Ioo (-ε) 0, ψ θ (bu k β θ) = 0
  · exact no_interval hk v (by linarith) hbu hall
  · push Not at hall
    obtain ⟨θ, hθ, hne⟩ := hall
    have hcont : ContinuousAt (fun t => ψ t (bu k β t)) θ :=
      continuousAt_psi v (hbu θ hθ).1 (hbu θ hθ).2.2.continuousAt
    have hev := (hcont.eventually_ne hne).and (isOpen_Ioo.mem_nhds hθ)
    obtain ⟨x, y, hxy, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
    refine no_interval hk v (V := fun t => -bu k β t) (hxy.1.trans hxy.2)
      (fun t ht => hbu' t (hsub ht).2) fun t ht => ?_
    exact ((h1 t (hsub ht).2).2).resolve_left (hsub ht).1

end LensShearBound
