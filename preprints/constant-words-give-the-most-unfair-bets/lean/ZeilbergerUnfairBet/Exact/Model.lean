import ZeilbergerUnfairBet.Exact.Words

/-!
# The functions of the expansion
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

/-- `1 / (1 / 2 - i τ + h)`. -/
noncomputable def mm (h τ : ℝ) : ℂ := (hp (-τ) + h)⁻¹

/-- `1 / ((1 / 2 + i τ) (1 / 2 - i τ + h))`. -/
noncomputable def k0 (h τ : ℝ) : ℂ := (hp τ)⁻¹ * mm h τ

theorem beta_norm {h : ℝ} (hh : 0 ≤ h) (τ : ℝ) : ‖hp τ‖ ≤ ‖hp (-τ) + h‖ := by
  rw [← norm_hp_neg]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp [hp]; nlinarith

theorem beta_ne {h : ℝ} (hh : 0 ≤ h) (τ : ℝ) : hp (-τ) + h ≠ 0 :=
  norm_pos_iff.1 ((hp_pos τ).trans_le (beta_norm hh τ))

theorem mm_norm {h : ℝ} (hh : 0 ≤ h) (τ : ℝ) : ‖mm h τ‖ ≤ 1 / ‖hp τ‖ := by
  rw [mm, norm_inv, one_div]; exact inv_anti₀ (hp_pos τ) (beta_norm hh τ)

theorem mm_norm2 {h : ℝ} (hh : 0 ≤ h) (τ : ℝ) : ‖mm h τ‖ ≤ 2 := (mm_norm hh τ).trans (by
  rw [div_le_iff₀ (hp_pos τ)]; linarith [half_le_norm_hp τ])

theorem mm_cont {h : ℝ} (hh : 0 ≤ h) : Continuous (mm h) := by
  have h1 : Continuous fun τ => hp (-τ) + (h:ℂ) := (continuous_hp.comp continuous_neg).add continuous_const
  exact h1.inv₀ (beta_ne hh)

theorem k0_ker {h : ℝ} (hh : 0 ≤ h) : Ker (k0 h) 1 := by
  refine ⟨⟨(continuous_hp.inv₀ hp_ne).mul (mm_cont hh), fun τ => ?_⟩, fun τ => ?_⟩
  · rw [k0, norm_mul, norm_inv]
    calc _ ≤ ‖hp τ‖⁻¹ * (1 / ‖hp τ‖) := by gcongr; exact mm_norm hh τ
      _ = _ := by rw [sq]; field_simp
  · have e : k0 h τ = (hp τ * (hp (-τ) + h))⁻¹ := by rw [k0, mm, mul_inv]
    rw [e, Complex.inv_re]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    simp [hp]; nlinarith [mul_self_nonneg τ]

/-- The integrals `(π i)⁻¹ ∫ k ^ i m ^ j exp (- y k) τ / (τ ^ 2 + 1 / 4) dτ`. -/
noncomputable def L1 (h y : ℝ) : ℂ := Lc fun τ => k0 h τ * Complex.exp (-(y * k0 h τ))
@[inherit_doc L1] noncomputable def L2 (h y : ℝ) : ℂ := Lc fun τ => k0 h τ * k0 h τ * Complex.exp (-(y * k0 h τ))
@[inherit_doc L1] noncomputable def R1 (h y : ℝ) : ℂ := Lc fun τ => k0 h τ * mm h τ * Complex.exp (-(y * k0 h τ))
@[inherit_doc L1] noncomputable def R2 (h y : ℝ) : ℂ := Lc fun τ => k0 h τ * k0 h τ * mm h τ * Complex.exp (-(y * k0 h τ))

theorem d_k {h : ℝ} (hh : 0 ≤ h) : Dec (k0 h) 1 := (k0_ker hh).dec
theorem d_kk {h : ℝ} (hh : 0 ≤ h) : Dec (fun τ => k0 h τ * k0 h τ) 4 :=
  ((d_k hh).mul (d_k hh).cont (d_k hh).le4).mono (by norm_num)
theorem d_km {h : ℝ} (hh : 0 ≤ h) : Dec (fun τ => k0 h τ * mm h τ) 2 :=
  ((d_k hh).mul (mm_cont hh) (mm_norm2 hh)).mono (by norm_num)
theorem d_kkm {h : ℝ} (hh : 0 ≤ h) : Dec (fun τ => k0 h τ * k0 h τ * mm h τ) 8 :=
  ((d_kk hh).mul (mm_cont hh) (mm_norm2 hh)).mono (by norm_num)

variable {f g : ℝ → ℂ} {C D : ℝ}

/-- The change of `y`, to first order. -/
theorem Lc_exp_lip {k : ℝ → ℂ} (hk : Ker k C) (hf : Dec f D) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    ‖(Lc fun τ => f τ * Complex.exp (-(y' * k τ))) - Lc fun τ => f τ * Complex.exp (-(y * k τ))‖ ≤ 16 * C * D * |y' - y| := by
  rw [← Lc_sub (hk.dec_exp hf hy') (hk.dec_exp hf hy)]
  have hd : Dec (fun τ => f τ * Complex.exp (-(y' * k τ)) - f τ * Complex.exp (-(y * k τ))) (D * (|y' - y| * (4 * C))) := by
    refine ⟨((hk.dec_exp hf hy').sub (hk.dec_exp hf hy)).cont, fun τ => ?_⟩
    rw [← mul_sub, norm_mul, mul_div_right_comm]
    refine mul_le_mul (hf.bd τ) ((exp_sub_exp (hk.re_mul hy' τ) (hk.re_mul hy τ)).trans ?_) (norm_nonneg _)
      ((norm_nonneg _).trans (hf.bd τ))
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hk.dec.le4 τ) (abs_nonneg _)
  exact hd.norm_Lc.trans (le_of_eq (by ring))

/-- The change of `y`, to second order. -/
theorem Lc_exp_second {k : ℝ → ℂ} (hk : Ker k C) (hf : Dec f D) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    ‖(Lc fun τ => f τ * Complex.exp (-(y' * k τ))) - (Lc fun τ => f τ * Complex.exp (-(y * k τ))) +
      (y' - y) * Lc fun τ => f τ * k τ * Complex.exp (-(y * k τ))‖ ≤ 64 * C ^ 2 * D * (y' - y) ^ 2 := by
  have d3 := (hk.dec_exp (hf.mul hk.dec.cont hk.dec.le4) hy).smul ((y' - y : ℝ) : ℂ)
  have d12 := (hk.dec_exp hf hy').sub (hk.dec_exp hf hy)
  rw [← Lc_sub (hk.dec_exp hf hy') (hk.dec_exp hf hy), ← Complex.ofReal_sub, ← Lc_smul, ← Lc_add d12 d3]
  have hd : Dec (fun τ => f τ * Complex.exp (-(y' * k τ)) - f τ * Complex.exp (-(y * k τ)) +
      ((y' - y : ℝ) : ℂ) * (f τ * k τ * Complex.exp (-(y * k τ)))) (D * (|y' - y| * (4 * C)) ^ 2) := by
    refine ⟨(d12.add d3).cont, fun τ => ?_⟩
    have e : f τ * Complex.exp (-(y' * k τ)) - f τ * Complex.exp (-(y * k τ)) +
        ((y' - y : ℝ) : ℂ) * (f τ * k τ * Complex.exp (-(y * k τ))) =
        f τ * (Complex.exp (-(y' * k τ)) - Complex.exp (-(y * k τ)) + (y' * k τ - y * k τ) * Complex.exp (-(y * k τ))) := by
      push_cast; ring
    rw [e, norm_mul, mul_div_right_comm]
    refine mul_le_mul (hf.bd τ) ((exp_second (hk.re_mul hy' τ) (hk.re_mul hy τ)).trans ?_) (norm_nonneg _)
      ((norm_nonneg _).trans (hf.bd τ))
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hk.dec.le4 τ) (abs_nonneg _)
  refine hd.norm_Lc.trans (le_of_eq ?_)
  rw [mul_pow, sq_abs]; ring

/-- The same for the main integral. -/
theorem Lc_main_second {k k' : ℝ → ℂ} (hk : Ker k C) (hk' : Ker k' D) {y y' δ : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hd : Dec (fun τ => y' * k' τ - y * k τ) δ) :
    ‖(Lc fun τ => Complex.exp (-(y' * k' τ)) - 1) - (Lc fun τ => Complex.exp (-(y * k τ)) - 1) +
      Lc fun τ => (y' * k' τ - y * k τ) * Complex.exp (-(y * k τ))‖ ≤ 16 * δ ^ 2 := by
  have d3 := hk.dec_exp hd hy
  have d12 := (hk'.exp_dec hy').sub (hk.exp_dec hy)
  rw [← Lc_sub (hk'.exp_dec hy') (hk.exp_dec hy), ← Lc_add d12 d3]
  have hδ := hd.nonneg
  have hd2 : Dec (fun τ => Complex.exp (-(y' * k' τ)) - 1 - (Complex.exp (-(y * k τ)) - 1) +
      (y' * k' τ - y * k τ) * Complex.exp (-(y * k τ))) (4 * δ ^ 2) := by
    refine ⟨(d12.add d3).cont, fun τ => ?_⟩
    have e : Complex.exp (-(y' * k' τ)) - 1 - (Complex.exp (-(y * k τ)) - 1) + (y' * k' τ - y * k τ) * Complex.exp (-(y * k τ)) =
        Complex.exp (-(y' * k' τ)) - Complex.exp (-(y * k τ)) + (y' * k' τ - y * k τ) * Complex.exp (-(y * k τ)) := by ring
    rw [e]
    refine (exp_second (hk'.re_mul hy' τ) (hk.re_mul hy τ)).trans ?_
    calc _ = ‖y' * k' τ - y * k τ‖ * ‖y' * k' τ - y * k τ‖ := sq _
      _ ≤ (δ / ‖hp τ‖ ^ 2) * (4 * δ) := mul_le_mul (hd.bd τ) (hd.le4 τ) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact hd2.norm_Lc.trans (le_of_eq (by ring))

/-- From a quadratic bound to a derivative. -/
theorem hasDerivWithinAt_of_quad {F : ℝ → ℂ} {F' : ℂ} {s : Set ℝ} {y K : ℝ}
    (h : ∀ y' ∈ s, ‖F y' - F y - (y' - y) * F'‖ ≤ K * (y' - y) ^ 2) : HasDerivWithinAt F F' s y := by
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun y' => (y' - y) ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [self_mem_nhdsWithin] with y' hy'
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.real_smul, Complex.ofReal_sub]
    exact h y' hy'
  · have h1 : (fun y' : ℝ => (y' - y) ^ 2) = fun y' => (y' - y) * (y' - y) := by ext; ring
    rw [h1]
    have h2 : (fun y' : ℝ => y' - y) =o[𝓝[s] y] (fun _ => (1:ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      have : Tendsto (fun y' : ℝ => y' - y) (𝓝 y) (𝓝 (y - y)) := (continuous_id.sub continuous_const).tendsto y
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using h2.mul_isBigO (Asymptotics.isBigO_refl (fun y' : ℝ => y' - y) (𝓝[s] y))

theorem hasDerivAt_of_quad {F : ℝ → ℂ} {F' : ℂ} {y K : ℝ} (hy : 0 < y)
    (h : ∀ y', 0 ≤ y' → ‖F y' - F y - (y' - y) * F'‖ ≤ K * (y' - y) ^ 2) : HasDerivAt F F' y :=
  (hasDerivWithinAt_of_quad (s := Ici 0) h).hasDerivAt (Ici_mem_nhds hy)

theorem Lc_hasDerivAt {k : ℝ → ℂ} (hk : Ker k C) (hf : Dec f D) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => Lc fun τ => f τ * Complex.exp (-(y * k τ))) (-Lc fun τ => f τ * k τ * Complex.exp (-(y * k τ))) y :=
  hasDerivAt_of_quad hy (K := 64 * C ^ 2 * D) fun y' hy' => by
    have := Lc_exp_second hk hf hy.le hy'
    rwa [mul_neg, sub_neg_eq_add]

/-- The main function. -/
noncomputable def L0 (h y : ℝ) : ℂ := Lc fun τ => Complex.exp (-(y * k0 h τ)) - 1

theorem L0_second {h y y' : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    ‖L0 h y' - L0 h y + (y' - y) * L1 h y‖ ≤ 16 * (y' - y) ^ 2 := by
  have hk := k0_ker hh
  have hd : Dec (fun τ => y' * k0 h τ - y * k0 h τ) |y' - y| := by
    have := hk.dec.smul ((y' - y : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, mul_one] at this
    simpa [sub_mul] using this
  have := Lc_main_second hk hk hy hy' hd
  rw [sq_abs] at this
  refine le_trans (le_of_eq ?_) this
  rw [L0, L0, L1, ← Complex.ofReal_sub, ← Lc_smul]
  congr 3; ext τ; push_cast; ring

theorem mm_sub {h h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h') (τ : ℝ) : mm h' τ - mm h τ = -((h' - h : ℝ) : ℂ) * (mm h τ * mm h' τ) := by
  have a := beta_ne hh τ
  have b := beta_ne hh' τ
  rw [mm, mm]; field_simp; push_cast; ring

theorem k0_sub {h h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h') (τ : ℝ) :
    k0 h' τ - k0 h τ = -((h' - h : ℝ) : ℂ) * (k0 h τ * mm h' τ) := by
  rw [k0, k0, ← mul_sub, mm_sub hh hh']; ring

/-- The change of `h`. -/
theorem L0_h {h h' y : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h') (hy : 0 ≤ y) :
    ‖L0 h' y - L0 h y - (h' - h) * (y * R1 h y)‖ ≤ (64 * y ^ 2 + 16 * y) * (h' - h) ^ 2 := by
  have hk := k0_ker hh
  have hk' := k0_ker hh'
  have hkm : ∀ h1, 0 ≤ h1 → Dec (fun τ => k0 h τ * mm h1 τ) 2 := fun h1 h2 =>
    (hk.dec.mul (mm_cont h2) (mm_norm2 h2)).mono (by norm_num)
  have e1 : (fun τ => (y:ℂ) * k0 h' τ - y * k0 h τ) = fun τ => (-(y * (h' - h : ℝ)) : ℂ) * (k0 h τ * mm h' τ) := by
    ext τ; rw [← mul_sub, k0_sub hh hh']; ring
  have hd : Dec (fun τ => (y:ℂ) * k0 h' τ - y * k0 h τ) (2 * (y * |h' - h|)) := by
    rw [e1]
    refine ((hkm h' hh').smul _).mono (le_of_eq ?_)
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy, Real.norm_eq_abs]; ring
  have a1 := Lc_main_second hk hk' hy hy hd
  -- the linear term
  have hd2 : Dec (fun τ => k0 h τ * mm h' τ - k0 h τ * mm h τ) (4 * |h' - h|) := by
    refine ⟨((hkm h' hh').sub (hkm h hh)).cont, fun τ => ?_⟩
    rw [← mul_sub, mm_sub hh hh', norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul]
    calc _ ≤ 1 / ‖hp τ‖ ^ 2 * (|h' - h| * (2 * 2)) := by
          gcongr
          · exact hk.dec.bd τ
          · exact mm_norm2 hh τ
          · exact mm_norm2 hh' τ
      _ = _ := by ring
  have a2 := (hk.dec_exp hd2 hy).norm_Lc
  have e2 : (Lc fun τ => ((y:ℂ) * k0 h' τ - y * k0 h τ) * Complex.exp (-(y * k0 h τ))) = -(y * (h' - h : ℝ)) *
      (R1 h y + Lc fun τ => (k0 h τ * mm h' τ - k0 h τ * mm h τ) * Complex.exp (-(y * k0 h τ))) := by
    rw [R1, ← Lc_add (hk.dec_exp (hkm h hh) hy) (hk.dec_exp hd2 hy), ← Lc_smul]
    congr 1; ext τ
    rw [show (y:ℂ) * k0 h' τ - y * k0 h τ = -(y * (h' - h : ℝ)) * (k0 h τ * mm h' τ) from congrFun e1 τ]; ring
  rw [e2] at a1
  set Z := Lc fun τ => (k0 h τ * mm h' τ - k0 h τ * mm h τ) * Complex.exp (-(y * k0 h τ))
  have e3 : L0 h' y - L0 h y - (h' - h) * (y * R1 h y) =
      ((Lc fun τ => Complex.exp (-(y * k0 h' τ)) - 1) - (Lc fun τ => Complex.exp (-(y * k0 h τ)) - 1) +
        -(y * (h' - h : ℝ)) * (R1 h y + Z)) + y * (h' - h : ℝ) * Z := by
    rw [L0, L0]; push_cast; ring
  rw [e3]
  have a3 : ‖(y:ℂ) * (h' - h : ℝ) * Z‖ ≤ y * |h' - h| * (4 * (4 * |h' - h|)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy, Real.norm_eq_abs]
    gcongr
  refine (norm_add_le _ _).trans ((add_le_add a1 a3).trans (le_of_eq ?_))
  have := sq_abs (h' - h)
  rw [← this]; ring

/-- The values of `gap` on the line. -/
theorem gap_L0 {h y : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (hy : 0 < y) : (gap h (1 + h) y : ℂ) = L0 h y := by
  have main : ∀ h, 0 ≤ h → h < 1 → (gap h (1 + h) y : ℂ) = L0 h y := by
    intro h hh h1
    have hpar : Par h ((1 + h) ^ 2) y := ⟨hh, h1, by nlinarith, hy⟩
    have e : ∀ τ : ℝ, (DD h ((1 + h) ^ 2) τ)⁻¹ = k0 h τ := fun τ => by
      rw [k0, mm, ← mul_inv, DD, hp, hp]; congr 1; push_cast
      linear_combination ((h:ℂ) ^ 2 / 4 + (τ:ℂ) ^ 2) * Complex.I_sq
    have hker : Ker (fun τ : ℝ => (DD h ((1 + h) ^ 2) τ)⁻¹) 1 := by simp_rw [e]; exact k0_ker hh
    have := gap_line hpar ⟨1, hker⟩
    rw [Real.sqrt_sq (by linarith)] at this
    rw [this, L0]; simp_rw [e]
  rcases h1.lt_or_eq with h2 | rfl
  · exact main h hh h2
  · -- the limit `h → 1`
    have t1 : Tendsto (fun h : ℝ => (gap h (1 + h) y : ℂ)) (𝓝[<] 1) (𝓝 (gap 1 (1 + 1) y)) := by
      have := gap_continuousAt3 (g := 1) (T := 1 + 1) (by norm_num) hy
      have h3 : ContinuousAt (fun h : ℝ => gap h (1 + h) y) 1 := ContinuousAt.comp (f := fun h : ℝ => (h, 1 + h, y)) this (by fun_prop)
      exact (Complex.continuous_ofReal.continuousAt.comp h3).tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun h : ℝ => L0 h y) (𝓝[<] 1) (𝓝 (L0 1 y)) := by
      have h4 : HasDerivWithinAt (fun h => L0 h y) (y * R1 1 y) (Ici 0) 1 :=
        hasDerivWithinAt_of_quad fun h' hh' => L0_h zero_le_one hh' hy.le
      exact (h4.hasDerivAt (Ici_mem_nhds one_pos)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    have : ∀ᶠ h : ℝ in 𝓝[<] 1, 0 < h := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, this] with h hlt h0
    exact (main h h0.le hlt).symm

end LittExact
