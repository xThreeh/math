import LensShearBound.Crit
import LensShearBound.Path
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The two ways out of the strip, and the count

A level line that never meets the critical set again runs into the pole at `0` or leaves through
one fixed point of the left edge.
-/

open Complex Set ComplexConjugate Filter Topology

namespace LensShearBound

variable {k : ℝ} {β a : ℂ}

theorem Reach.mono {S S' : Set ℂ} {F : ℂ → ℂ} {z w : ℂ} {T : ℝ} (hS : S ⊆ S')
    (h : Reach S F z T w) : Reach S' F z T w := by
  obtain ⟨h0, γ, h1, h2, h3, h4⟩ := h
  exact ⟨h0, γ, h1, h2, h3, fun t ht => ⟨hS (h4 t ht).1, (h4 t ht).2⟩⟩

theorem sin_re_im (u : ℂ) : (sin u).re = Real.sin u.re * Real.cosh u.im ∧
    (sin u).im = Real.cos u.re * Real.sinh u.im := by
  rw [Complex.sin_eq u, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh, ← ofReal_mul,
    ← ofReal_mul]
  simp [sin_ofReal_re, cos_ofReal_re, sinh_ofReal_re, cosh_ofReal_re]

theorem cos_re_im (u : ℂ) : (cos u).re = Real.cos u.re * Real.cosh u.im ∧
    (cos u).im = -(Real.sin u.re * Real.sinh u.im) := by
  rw [Complex.cos_eq u, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh, ← ofReal_mul,
    ← ofReal_mul]
  simp [sin_ofReal_re, cos_ofReal_re, sinh_ofReal_re, cosh_ofReal_re]

theorem abs_sinh_le_norm_sin (u : ℂ) : |Real.sinh u.im| ≤ ‖sin u‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |> abs_le.2
  rw [← normSq_eq_norm_sq, normSq_apply, (sin_re_im u).1, (sin_re_im u).2]
  have h1 := Real.sin_sq_add_cos_sq u.re
  have h2 := Real.cosh_sq u.im
  nlinarith [sq_nonneg (Real.sin u.re), sq_nonneg (Real.sinh u.im)]

/-- Zeros of the sine in the closed strip. -/
theorem eq_zero_of_sin {u : ℂ} (hu : |u.re| ≤ Real.pi / 2) (h : sin u = 0) : u = 0 := by
  have h1 := sin_re_im u
  rw [h, zero_re, zero_im] at h1
  have h2 : Real.sin u.re = 0 :=
    (mul_eq_zero.1 h1.1.symm).resolve_right (Real.cosh_pos _).ne'
  have hpi := Real.pi_pos
  have h3 : u.re = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [(abs_le.1 hu).1]) (by linarith [(abs_le.1 hu).2])).1 h2
  have h4 : u.im = 0 := by simpa [h3] using h1.2.symm
  exact Complex.ext h3 h4

/-- On the edges of the strip the derivative points to the left. -/
theorem edge_re_neg (hk : 0 < k) (ha : ‖a‖ = 1) (hsm : ‖β‖ + k * |a.im| < a.re) {u : ℂ}
    (hu : |u.re| = Real.pi / 2) : sin u ≠ 0 ∧ (Fl1 k β a u).re < 0 := by
  have hc : Real.cos u.re = 0 := by rw [← Real.cos_abs, hu, Real.cos_pi_div_two]
  have hs : Real.sin u.re ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq u.re]
  have hch := Real.cosh_pos u.im
  obtain ⟨s1, s2⟩ := sin_re_im u
  obtain ⟨c1, c2⟩ := cos_re_im u
  rw [hc, zero_mul] at s2 c1
  have hsin : sin u = ((Real.sin u.re * Real.cosh u.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [ofReal_re, ofReal_im, s1, s2]
  have hcos : cos u = ((-(Real.sin u.re * Real.sinh u.im) : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [c1]; simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
    · rw [c2]; simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hs0 : Real.sin u.re ≠ 0 := by rintro h; simp [h] at hs
  refine ⟨by rw [hsin]; exact_mod_cast mul_ne_zero hs0 hch.ne', ?_⟩
  set X : ℝ := k * -(Real.sin u.re * Real.sinh u.im) / (Real.sin u.re * Real.cosh u.im) ^ 2 with hX
  have hg : g1 k β u = β + (X : ℂ) * I := by
    rw [g1, hsin, hcos, hX]; push_cast; ring
  have hXle : |X| ≤ k := by
    rw [hX, mul_pow, hs, one_mul, abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos hk,
      abs_of_pos (pow_pos hch 2)]
    have h1 : |Real.sin u.re| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hs]; norm_num
    rw [h1, one_mul, div_le_iff₀ (pow_pos hch 2)]
    have h2 : |Real.sinh u.im| ≤ Real.cosh u.im ^ 2 := by
      have := Real.cosh_sq u.im
      nlinarith [sq_abs (Real.sinh u.im), sq_nonneg (|Real.sinh u.im| - 1)]
    exact mul_le_mul_of_nonneg_left h2 hk.le
  have h1 : (a * β).re ≤ ‖β‖ := by
    simpa [ha] using re_le_norm (a * β)
  have h2 : (Fl1 k β a u).re = (a * β).re - X * a.im - a.re := by
    rw [Fl1, hg, mul_add, sub_re, add_re, conj_re]; simp; ring
  have h3 : -(X * a.im) ≤ k * |a.im| := by
    calc -(X * a.im) ≤ |X * a.im| := neg_le_abs _
      _ = |X| * |a.im| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hXle (abs_nonneg _)
  rw [h2]; linarith

/-- The level line stays in a bounded part of the strip. -/
theorem exists_box (hk : 0 < k) (ha : ‖a‖ = 1) (hsm : ‖β‖ + k * |a.im| < a.re) (m : ℝ) :
    ∃ C : Set ℂ, IsCompact C ∧ (∀ u ∈ C, |u.re| ≤ Real.pi / 2) ∧
      ∀ u ∈ Strip, (Fl k β a u).im = m → u ∈ C := by
  set δ := a.re - ‖β‖ with hδ
  have hδ0 : 0 < δ := by have := mul_nonneg hk.le (abs_nonneg a.im); linarith
  set M := max 1 ((|m| + 4 + k) / δ) with hM
  refine ⟨Icc (-(Real.pi / 2)) (Real.pi / 2) ×ℂ Icc (-M) M,
    isCompact_Icc.reProdIm isCompact_Icc, fun u hu => abs_le.2 (mem_reProdIm.1 hu).1, ?_⟩
  intro u hu hm
  refine mem_reProdIm.2 ⟨abs_le.1 hu.1.le, abs_le.1 ?_⟩
  by_contra hcon
  push Not at hcon
  have hy1 : 1 < |u.im| := (le_max_left _ _).trans_lt hcon
  have hy2 : (|m| + 4 + k) / δ < |u.im| := (le_max_right _ _).trans_lt hcon
  rw [div_lt_iff₀ hδ0] at hy2
  have hsin : 1 ≤ ‖sin u‖ := by
    refine le_trans ?_ (abs_sinh_le_norm_sin u)
    rw [Real.abs_sinh]
    exact hy1.le.trans (Real.self_le_sinh_iff.2 (abs_nonneg _))
  have hq : ‖a * (k / sin u)‖ ≤ k := by
    rw [norm_mul, ha, one_mul, norm_div, norm_real, Real.norm_of_nonneg hk.le]
    exact div_le_self hk.le hsin
  set c := a * β - conj a with hc
  have hF : Fl k β a u = c * u - a * (k / sin u) := by rw [Fl, gf, hc]; ring
  have hβ1 : ‖β‖ < 1 := by
    have := re_le_norm a; rw [ha] at this
    have := mul_nonneg hk.le (abs_nonneg a.im); linarith
  have hcn : ‖c‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, ha, norm_conj, ha]; linarith
  have hcre : c.re ≤ -δ := by
    have : (a * β).re ≤ ‖β‖ := by simpa [ha] using re_le_norm (a * β)
    rw [hc, sub_re, conj_re]; linarith
  have e1 : c.re * u.im = m - c.im * u.re + (a * (k / sin u)).im := by
    rw [← hm, hF, sub_im, mul_im]; ring
  have e2 : |c.re * u.im| ≤ |m| + 4 + k := by
    rw [e1]
    have h1 : |c.im * u.re| ≤ 4 := by
      rw [abs_mul]
      have h2 : |u.re| ≤ 2 := hu.1.le.trans (by linarith [Real.pi_le_four])
      calc |c.im| * |u.re| ≤ 2 * 2 :=
            mul_le_mul ((abs_im_le_norm c).trans hcn) h2 (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have h3 := (abs_im_le_norm (a * (k / sin u))).trans hq
    calc _ ≤ |m - c.im * u.re| + |(a * (k / sin u)).im| := abs_add_le _ _
      _ ≤ (|m| + |c.im * u.re|) + |(a * (k / sin u)).im| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  have e3 : δ * |u.im| ≤ |c.re * u.im| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_neg (by linarith)]; linarith
  linarith [mul_comm |u.im| δ]

/-- `Fl u * sin u`, which has no pole. -/
noncomputable def Hf (k : ℝ) (β a u : ℂ) : ℂ := a * (β * u * sin u - k) - conj a * u * sin u

theorem Hf_eq (k : ℝ) (β a : ℂ) {u : ℂ} (hu : sin u ≠ 0) : Hf k β a u = Fl k β a u * sin u := by
  unfold Hf Fl gf; field_simp

theorem continuous_Hf : Continuous (Hf k β a) := by unfold Hf; fun_prop

/-- `Fl` is injective near its pole. -/
theorem exists_inj (hk : 0 < k) (ha : a ≠ 0) : ∃ U ∈ 𝓝 (0 : ℂ), ∀ u ∈ U, ∀ u' ∈ U,
    sin u ≠ 0 → sin u' ≠ 0 → Fl k β a u = Fl k β a u' → u = u' := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have h0 : Hf k β a 0 = -(a * k) := by simp [Hf]
  have h1 : HasStrictDerivAt (Hf k β a) (deriv (Hf k β a) 0) 0 := by
    have : ContDiff ℂ 1 (Hf k β a) := by unfold Hf; fun_prop
    exact this.contDiffAt.hasStrictDerivAt_deriv one_ne_zero
  have h2 := (hasStrictDerivAt_sin (0 : ℂ)).div h1 (by rw [h0]; exact neg_ne_zero.2 (mul_ne_zero ha hk'))
  have h3 : (cos 0 * Hf k β a 0 - sin 0 * deriv (Hf k β a) 0) / Hf k β a 0 ^ 2 ≠ 0 := by
    simp [h0, ha, hk.ne']
  have h4 := h2.eventually_left_inverse h3
  refine ⟨_, h4, fun u hu u' hu' hs hs' he => ?_⟩
  have e1 : sin u / Hf k β a u = sin u' / Hf k β a u' := by
    rw [Hf_eq k β a hs, Hf_eq k β a hs', he, div_mul_cancel_right₀ hs, div_mul_cancel_right₀ hs']
  have e2 := congrArg (h2.localInverse _ _ _ h3) e1
  exact (hu.symm.trans e2).trans hu'

section
variable (hk : 0 < k) (ha : ‖a‖ = 1) (hsm : ‖β‖ + k * |a.im| < a.re) {m : ℝ}
include hk ha hsm

/-- A line that lasts forever runs into the pole. -/
theorem tendsto_pole {z : ℂ} (hm : (Fl k β a z).im = m) {e : ℝ → ℂ}
    (he : ∀ t, 0 ≤ t → Reach Strip (Fl k β a) z t (e t)) : Tendsto e atTop (𝓝 0) := by
  obtain ⟨C, hC, hC1, hC2⟩ := exists_box hk ha hsm m
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hmem : ∀ᶠ t in (U : Filter ℝ), e t ∈ C ∧ 0 ≤ t := by
    filter_upwards [hU (eventually_ge_atTop 0)] with t ht
    exact ⟨hC2 _ (he t ht).mem_right ((he t ht).im_eq.trans hm), ht⟩
  obtain ⟨u, huC, hu⟩ := hC.ultrafilter_le_nhds (U.map e) (by
    rw [le_principal_iff]; exact hmem.mono fun t h => h.1)
  have hu : Tendsto e U (𝓝 u) := hu
  have h1 : Tendsto (fun t : ℝ => (Fl k β a z + t)⁻¹) U (𝓝 0) := by
    refine Tendsto.mono_left ?_ hU
    refine tendsto_inv₀_cobounded.comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (f := fun t : ℝ => (Fl k β a z).re + t) (fun t => ?_)
      (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using re_le_norm (Fl k β a z + t)
  have h2 : Tendsto (fun t => sin (e t)) U (𝓝 0) := by
    have h3 := ((continuous_Hf (k := k) (β := β) (a := a)).tendsto u).comp hu |>.mul h1
    rw [mul_zero] at h3
    have h4 : ∀ᶠ t : ℝ in U, Fl k β a z + t ≠ 0 := by
      filter_upwards [hU (eventually_gt_atTop (-(Fl k β a z).re))] with t ht h
      have := congrArg re h
      simp at this; linarith
    refine h3.congr' ?_
    filter_upwards [hmem, h4] with t ht h5
    simp only [Function.comp]
    rw [Hf_eq k β a (sin_ne_zero_of_strip (he t ht.2).mem_right), (he t ht.2).F_eq]
    field_simp
  have h5 : sin u = 0 := tendsto_nhds_unique ((continuous_sin.tendsto u).comp hu) h2
  rw [eq_zero_of_sin (hC1 u huC) h5] at hu
  exact hu

/-- The strip, a little wider. -/
noncomputable def Wide (k : ℝ) (β a : ℂ) : Set ℂ := Strip ∪ ({u | sin u ≠ 0} ∩ Fl1 k β a ⁻¹' {w | w.re < 0})

omit hk ha hsm in
theorem isOpen_wide : IsOpen (Wide k β a) := by
  refine isOpen_strip.union (ContinuousOn.isOpen_inter_preimage ?_ ?_ ?_)
  · unfold Fl1 g1
    intro u hu
    have : sin u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · exact isOpen_ne_fun continuous_sin continuous_const
  · exact isOpen_lt continuous_re continuous_const

omit hk ha hsm in
theorem wide_deriv : ∀ u ∈ Wide k β a, HasStrictDerivAt (Fl k β a) (Fl1 k β a u) u := by
  rintro u (h | h)
  · exact hasStrictDerivAt_Fl k β a (sin_ne_zero_of_strip h)
  · exact hasStrictDerivAt_Fl k β a h.1

omit hk ha hsm in
theorem wide_reg (hreg : ∀ u ∈ Strip, (Fl k β a u).im = m → Fl1 k β a u ≠ 0) :
    ∀ u ∈ Wide k β a, (Fl k β a u).im = m → Fl1 k β a u ≠ 0 := by
  rintro u (h | h) hm
  · exact hreg u h hm
  · intro h0
    have : (Fl1 k β a u).re < 0 := h.2
    simp [h0] at this

/-- A line that does not last forever leaves through the left edge. -/
theorem exists_exit (hreg : ∀ u ∈ Strip, (Fl k β a u).im = m → Fl1 k β a u ≠ 0) {z : ℂ}
    (hm : (Fl k β a z).im = m) {e : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (he : ∀ t ∈ Ico 0 T, Reach Strip (Fl k β a) z t (e t))
    (hcl : ∀ u ∈ Strip, ¬ MapClusterPt u (𝓝[<] T) e) :
    ∃ u : ℂ, u.re = -(Real.pi / 2) ∧ (Fl k β a u).im = m ∧
      Reach (Wide k β a) (Fl k β a) z T u := by
  obtain ⟨C, hC, hC1, hC2⟩ := exists_box hk ha hsm m
  have hIo : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  obtain ⟨u, huC, hu⟩ := hC.exists_mapClusterPt (f := 𝓝[<] T) (u := e) (le_principal_iff.2 (mem_map.2 (by
    filter_upwards [hIo] with t ht
    have h := he t ⟨ht.1.le, ht.2⟩
    exact hC2 _ h.mem_right (h.im_eq.trans hm))))
  obtain ⟨U, hU, hUu⟩ := mapClusterPt_iff_ultrafilter.1 hu
  have hUI : ∀ᶠ t in (U : Filter ℝ), t ∈ Ioo 0 T := hU hIo
  have hUT : Tendsto (fun t : ℝ => (t : ℂ)) U (𝓝 (T : ℂ)) :=
    (continuous_ofReal.tendsto T).mono_left (hU.trans nhdsWithin_le_nhds)
  have hH : Hf k β a u = (Fl k β a z + T) * sin u := by
    have h1 := ((continuous_Hf (k := k) (β := β) (a := a)).tendsto u).comp hUu
    have h2 := (hUT.const_add (Fl k β a z)).mul ((continuous_sin.tendsto u).comp hUu)
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hUI] with t ht
    have h := he t ⟨ht.1.le, ht.2⟩
    simp only [Function.comp]
    rw [Hf_eq k β a (sin_ne_zero_of_strip h.mem_right), h.F_eq]
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [Hf, ha0, hk.ne'] at hH
  have hedge : |u.re| = Real.pi / 2 :=
    (hC1 u huC).eq_of_not_lt fun h => hcl u ⟨h, hu0⟩ hu
  obtain ⟨hs, hneg⟩ := edge_re_neg hk ha hsm hedge
  have hFu : Fl k β a u = Fl k β a z + T := by
    rw [Hf_eq k β a hs] at hH; exact mul_right_cancel₀ hs hH
  have hmu : (Fl k β a u).im = m := by rw [hFu]; simpa using hm
  have huW : u ∈ Wide k β a := Or.inr ⟨hs, hneg⟩
  have hWreg := wide_reg hreg
  obtain ⟨V, hV, ε, hε, hnear⟩ := exists_near wide_deriv hWreg isOpen_wide huW hmu
  obtain ⟨t, htV, ht⟩ := ((hUu.eventually hV).and hUI).exists
  have hr := (he t ⟨ht.1.le, ht.2⟩).mono (S' := Wide k β a) subset_union_left
  have hre : (Fl k β a (e t)).re + (T - t) = (Fl k β a u).re := by
    rw [hr.F_eq, hFu]; simp
  obtain ⟨w, hw, hwu⟩ := (hnear (e t) htV (hr.im_eq.trans hm)).2 (T - t) (by linarith [ht.2])
    (by linarith)
  have hR := hr.trans hw
  rw [hwu hre, show t + (T - t) = T by ring] at hR
  refine ⟨u, ?_, hmu, hR⟩
  obtain ⟨-, γ, hc, hz, hw', h3⟩ := hR
  have hin : ∀ s ∈ Ico 0 T, γ s ∈ Strip := by
    intro s hs
    have h4 : Reach (Wide k β a) (Fl k β a) z s (γ s) :=
      ⟨hs.1, γ, hc.mono (Icc_subset_Icc_right hs.2.le), hz, rfl, fun x hx =>
        h3 x ⟨hx.1, hx.2.trans hs.2.le⟩⟩
    rw [Reach.unique wide_deriv hWreg hm h4 ((he s hs).mono subset_union_left)]
    exact (he s hs).mem_right
  have hd := hasDerivWithinAt_lift wide_deriv (s := Icc 0 T) (t := T) (c := Fl k β a z)
    ⟨hT.le, le_rfl⟩ (hc T ⟨hT.le, le_rfl⟩) (hw' ▸ huW)
    (by rw [hw']; exact hWreg u huW hmu) (fun x hx => (h3 x hx).2)
  rw [hw'] at hd
  have hd2 := (reCLM.hasFDerivAt.comp_hasDerivWithinAt T hd).mono (Ico_subset_Icc_self)
  have hneg2 : ((Fl1 k β a u)⁻¹).re < 0 := by
    rw [inv_re]
    exact div_neg_of_neg_of_pos hneg (normSq_pos.2 (hWreg u huW hmu))
  rcases (abs_eq (by positivity)).1 hedge with h | h
  · exfalso
    have h5 := (hasDerivWithinAt_iff_tendsto_slope' (by simp : T ∉ Ico 0 T)).1 hd2
    have := right_nhdsWithin_Ico_neBot hT
    have h6 : (0 : ℝ) ≤ ((Fl1 k β a u)⁻¹).re := by
      refine ge_of_tendsto h5 ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h7 := (abs_lt.1 (hin s hs).1).2
      rw [slope_def_field]
      refine div_nonneg_of_nonpos ?_ (by linarith [hs.2])
      simp only [Function.comp, reCLM_apply, hw', h]; linarith
    linarith
  · exact h

/-- The point of exit is unique. -/
theorem edge_unique {u u' : ℂ} (hu : u.re = -(Real.pi / 2)) (hu' : u'.re = -(Real.pi / 2))
    (h : (Fl k β a u).im = (Fl k β a u').im) : u = u' := by
  let p : ℝ → ℂ := fun y => ((-(Real.pi / 2) : ℝ) : ℂ) + y * I
  have hp : ∀ y, (p y).re = -(Real.pi / 2) := fun y => by simp [p]
  have hanti : StrictAnti fun y => (Fl k β a (p y)).im := by
    refine strictAnti_of_hasDerivAt_neg (f' := fun y => (Fl1 k β a (p y)).re) ?_ ?_
    · intro y
      have h1 := edge_re_neg hk ha hsm (β := β) (u := p y) (by
        rw [hp, abs_neg, abs_of_pos (by positivity)])
      have h2 : HasDerivAt p I y := by
        have h := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add
          (((-(Real.pi / 2) : ℝ)) : ℂ)
        exact h.congr_deriv (by simp)
      have h3 := (hasStrictDerivAt_Fl k β a h1.1).hasDerivAt.comp_of_eq y h2 rfl
      refine (imCLM.hasFDerivAt.comp_hasDerivAt y h3).congr_deriv ?_
      simp
    · intro y
      exact (edge_re_neg hk ha hsm (by rw [hp, abs_neg, abs_of_pos (by positivity)])).2
  have e1 : p u.im = u := by apply Complex.ext <;> simp [p, hu]
  have e2 : p u'.im = u' := by apply Complex.ext <;> simp [p, hu']
  have := hanti.injective (a₁ := u.im) (a₂ := u'.im) (by simpa only [e1, e2] using h)
  exact Complex.ext (hu.trans hu'.symm) this

/-- Two lines of the same kind meet. -/
theorem exists_kind (hreg : ∀ u ∈ Strip, (Fl k β a u).im = m → Fl1 k β a u ≠ 0) :
    ∃ kind : ℂ → Bool, ∀ z ∈ Strip, (Fl k β a z).im = m → ∀ z' ∈ Strip, (Fl k β a z').im = m →
      kind z = kind z' →
      ∃ w T T', Reach Strip (Fl k β a) z T w ∧ Reach Strip (Fl k β a) z' T' w := by
  classical
  have hF : ∀ u ∈ Strip, HasStrictDerivAt (Fl k β a) (Fl1 k β a u) u := fun u hu =>
    hasStrictDerivAt_Fl k β a (sin_ne_zero_of_strip hu)
  let P : ℂ → Prop := fun z => ∃ e : ℝ → ℂ, ∀ t, 0 ≤ t → Reach Strip (Fl k β a) z t (e t)
  refine ⟨fun z => decide (P z), fun z hz hm z' hz' hm' hP => ?_⟩
  have hP : P z ↔ P z' := by simpa using hP
  by_cases h : P z
  · obtain ⟨e', he'⟩ := hP.1 h
    obtain ⟨e, he⟩ := h
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨U, hU, hinj⟩ := exists_inj (β := β) hk ha0
    set d := (Fl k β a z).re - (Fl k β a z').re with hd
    have h1 := (tendsto_pole hk ha hsm hm he).eventually hU
    have h2 := ((tendsto_pole hk ha hsm hm' he').comp
      (tendsto_atTop_add_const_right atTop d tendsto_id)).eventually hU
    obtain ⟨t, h3, h4, h5, h6⟩ := (h1.and (h2.and ((eventually_ge_atTop 0).and
      (eventually_ge_atTop (-d))))).exists
    have r1 := he t h5
    have r2 := he' (t + d) (by linarith)
    refine ⟨e t, t, t + d, r1, ?_⟩
    rwa [hinj (e t) h3 (e' (t + d)) h4 (sin_ne_zero_of_strip r1.mem_right)
      (sin_ne_zero_of_strip r2.mem_right) (by
        rw [r1.F_eq, r2.F_eq]
        apply Complex.ext
        · simp [hd]; ring
        · simp [hm, hm'])]
  · have h' : ¬ P z' := fun h1 => h (hP.2 h1)
    obtain ⟨e, he | ⟨T, hT, he, hcl⟩⟩ := exists_max hF hreg isOpen_strip hz hm
    · exact absurd ⟨e, he⟩ h
    obtain ⟨e', he' | ⟨T', hT', he', hcl'⟩⟩ := exists_max hF hreg isOpen_strip hz' hm'
    · exact absurd ⟨e', he'⟩ h'
    obtain ⟨u, hu, hmu, hr⟩ := exists_exit hk ha hsm hreg hm hT he hcl
    obtain ⟨u', hu', hmu', hr'⟩ := exists_exit hk ha hsm hreg hm' hT' he' hcl'
    obtain rfl := edge_unique hk ha hsm hu hu' (hmu.trans hmu'.symm)
    have hW := wide_reg hreg
    rcases le_total T T' with hTT | hTT
    · have h1 := hr.back wide_deriv hW hm hr' hTT
      have h2 := he' (T' - T) ⟨by linarith, by linarith⟩
      rw [Reach.unique wide_deriv hW hm' (h2.mono subset_union_left) h1] at h2
      exact ⟨z, 0, _, Reach.refl hz, h2⟩
    · have h1 := hr'.back wide_deriv hW hm' hr hTT
      have h2 := he (T - T') ⟨by linarith, by linarith⟩
      rw [Reach.unique wide_deriv hW hm (h2.mono subset_union_left) h1] at h2
      exact ⟨z', _, 0, h2, Reach.refl hz'⟩

omit hk hsm in
/-- Between two solutions on one line there is a critical point. -/
theorem exists_between (hreg : ∀ u ∈ Strip, (Fl k β a u).im = m → Fl1 k β a u ≠ 0) {v z z' : ℂ}
    (hm : (Fl k β a z).im = m) (hz : conj z + gf k β z = v) (hz' : conj z' + gf k β z' = v)
    {T : ℝ} (hT : 0 < T) (h : Reach Strip (Fl k β a) z T z') :
    ∃ κ, ∃ t, 0 < t ∧ t < T ∧ Reach Strip (Fl k β a) z t κ ∧ ‖g1 k β κ‖ = 1 := by
  obtain ⟨h0, γ, hc, h1, h2, h3⟩ := h
  let p : ℝ → ℝ := fun t => t + 2 * (conj a * γ t).re
  have hp : p 0 = p T := by
    have e1 := mul_G k β a z
    have e2 := mul_G k β a z'
    rw [hz] at e1
    rw [hz', ← h2, (h3 T ⟨h0, le_rfl⟩).2, e1] at e2
    have e3 := congrArg re e2
    simp only [add_re, ofReal_re] at e3
    simp only [p, h1]; linarith
  have hd : ∀ t ∈ Ioo 0 T, HasDerivAt p (1 + 2 * (conj a * (Fl1 k β a (γ t))⁻¹).re) t := by
    intro t ht
    have h4 := h3 t ⟨ht.1.le, ht.2.le⟩
    have hmt : (Fl k β a (γ t)).im = m := by rw [h4.2]; simpa using hm
    have h5 := (hasDerivWithinAt_lift (fun u hu => hasStrictDerivAt_Fl k β a
      (sin_ne_zero_of_strip hu)) (S := Strip) (s := Icc 0 T) (c := Fl k β a z)
      ⟨ht.1.le, ht.2.le⟩ (hc t ⟨ht.1.le, ht.2.le⟩) h4.1 (hreg _ h4.1 hmt)
      (fun x hx => (h3 x hx).2)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (hasDerivAt_id t).add
      ((reCLM.hasFDerivAt.comp_hasDerivAt t (h5.const_mul (conj a))).const_mul 2)
  have hpc : ContinuousOn p (Icc 0 T) :=
    continuousOn_id.add (continuousOn_const.mul
      (continuous_re.comp_continuousOn (continuousOn_const.mul hc)))
  obtain ⟨t, ht, ht0⟩ := exists_hasDerivAt_eq_zero hT hpc hp hd
  have h4 := h3 t ⟨ht.1.le, ht.2.le⟩
  have hmt : (Fl k β a (γ t)).im = m := by rw [h4.2]; simpa using hm
  refine ⟨γ t, t, ht.1, ht.2, ⟨ht.1.le, γ, hc.mono (Icc_subset_Icc_right ht.2.le), h1, rfl,
    fun s hs => h3 s ⟨hs.1, hs.2.trans ht.2.le⟩⟩, ?_⟩
  have hF0 := hreg _ h4.1 hmt
  set c := Fl1 k β a (γ t) with hcdef
  have e1 : a * g1 k β (γ t) = c + conj a := by rw [hcdef, Fl1]; ring
  have e2 : normSq (c + conj a) = 1 := by
    have hn : normSq c ≠ 0 := normSq_eq_zero.not.2 hF0
    have hna : normSq (conj a) = 1 := by rw [normSq_conj, normSq_eq_norm_sq, ha]; norm_num
    have e3 : (conj a * c⁻¹).re = (c * conj (conj a)).re / normSq c := by
      rw [inv_def, ← mul_assoc, re_mul_ofReal]
      rw [show c * conj (conj a) = conj (conj a * conj c) by simp [mul_comm], conj_re]
      rfl
    rw [e3] at ht0
    field_simp at ht0
    rw [normSq_add, hna]; linarith
  rw [← e1, normSq_mul, normSq_eq_norm_sq a, ha, normSq_eq_norm_sq] at e2
  have : ‖g1 k β (γ t)‖ ^ 2 = 1 := by linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

end

/-- At most 56 solutions of `conj u + β u - k / sin u = v` in the strip. -/
theorem encard_strip_le (hk : 0 < k) (hβ : ‖β‖ < 1) (v : ℂ) :
    {u | u ∈ Strip ∧ conj u + β * u - k / sin u = v}.encard ≤ 56 := by
  have hsmall : ∀ᶠ φ : ℝ in 𝓝 0, ‖β‖ + k * |(exp (φ * I)).im| < (exp (φ * I)).re := by
    have h1 : ContinuousAt (fun φ : ℝ => ‖β‖ + k * |(exp (φ * I)).im|) 0 := by fun_prop
    have h2 : ContinuousAt (fun φ : ℝ => (exp (φ * I)).re) 0 := by fun_prop
    exact h1.eventually_lt h2 (by simpa using hβ)
  obtain ⟨ε, hε, hsm⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨φ, hφ, hreg⟩ := exists_direction hk hβ v hε
  replace hsm := hsm (show dist φ 0 < ε by simpa using hφ)
  set a := exp (φ * I) with ha
  have ha1 : ‖a‖ = 1 := norm_exp_ofReal_mul_I φ
  obtain ⟨K, hK, hK'⟩ := exists_crit hk hβ φ _ hreg
  obtain ⟨kind, hkind⟩ := exists_kind hk ha1 hsm hreg
  refine encard_le_of_finset (n := 56) fun Z hZ => ?_
  have hZ1 : ∀ z ∈ Z, z ∈ Strip ∧ conj z + gf k β z = v := by
    intro z hz
    obtain ⟨h1, h2⟩ := hZ hz
    exact ⟨h1, by rw [← h2, gf]; ring⟩
  have hZ2 : ∀ z ∈ Z, (Fl k β a z).im = (a * v).im := by
    intro z hz
    rw [← (hZ1 z hz).2, mul_G, add_im, ofReal_im, add_zero]
  refine (card_le_add_two (fun u hu => hasStrictDerivAt_Fl k β a (sin_ne_zero_of_strip hu)) hreg
    (fun z hz => ⟨(hZ1 z hz).1, hZ2 z hz⟩) (K := K) ?_ kind
    (fun z hz z' hz' h => hkind z (hZ1 z hz).1 (hZ2 z hz) z' (hZ1 z' hz').1 (hZ2 z' hz') h)).trans
    (by omega)
  intro z hz z' hz' T hT hr
  obtain ⟨κ, t, h1, h2, h3, h4⟩ := exists_between ha1 hreg (hZ2 z hz) (hZ1 z hz).2 (hZ1 z' hz').2 hT hr
  exact ⟨κ, hK' κ h3.mem_right h4 (h3.im_eq.trans (hZ2 z hz)), t, h1, h2, h3⟩

end LensShearBound
