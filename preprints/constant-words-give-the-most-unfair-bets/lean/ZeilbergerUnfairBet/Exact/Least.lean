import ZeilbergerUnfairBet.Exact.Final2

/-!
# The pairs with few overlaps
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q} {c : Fin q}

theorem ihp_cont : Continuous fun τ => (hp τ)⁻¹ := continuous_hp.inv₀ fun τ => norm_pos_iff.1 (hp_pos τ)

theorem ihp_norm (τ : ℝ) : ‖(hp τ)⁻¹‖ ≤ 2 := by rw [norm_inv]; exact inv_a τ

theorem ihp_dec : Dec (fun τ => (hp τ)⁻¹ * (hp τ)⁻¹) 1 :=
  ⟨ihp_cont.mul ihp_cont, fun τ => by rw [norm_mul, norm_inv]; apply le_of_eq; field_simp⟩

/-- The term of an overlap of the word with itself. -/
noncomputable def B2 (h y : ℝ) : ℂ := Lc fun τ => (hp τ)⁻¹ * (hp τ)⁻¹ * Complex.exp (-(y * k0 h τ))

theorem B2_lt {h y : ℝ} (hh : 0 ≤ h) (h1 : h < 1) (hy : 0 ≤ y) : (B2 h y).re ≤ (L1 h y).re - Real.exp (-y) / 2200 := by
  have s := sign_border hh h1 hy
  have e : (fun τ => (hp (-τ) + h) * (hp (-τ) + h - hp τ) * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ))) =
      fun τ => (hp τ)⁻¹ * (hp τ)⁻¹ * Complex.exp (-(y * k0 h τ)) - k0 h τ * Complex.exp (-(y * k0 h τ)) := by
    funext τ
    have n2 := norm_pos_iff.1 (hp_pos τ)
    have n3 := beta_ne hh τ
    generalize Complex.exp (-(y * k0 h τ)) = z
    rw [k0, mm]; field_simp
  rw [e, Lc_sub ((k0_ker hh).dec_exp ihp_dec hy) ((k0_ker hh).dec_exp (d_k hh) hy), Complex.sub_re] at s
  change (B2 h y).re - (L1 h y).re ≤ _ at s
  linarith

set_option maxHeartbeats 1000000 in
/-- The first term, up to the second order in the overlaps. -/
theorem main_top (hq : 2 ≤ q) (hl1 : Large q l) (hB : ∀ i < l, B i = c) (hAB : ∃ i < l, A i ≠ B i) (hg : 0 ≤ gW l A B)
    {x Y : ℝ} (hx : 0 < x) (hY : 1 ≤ Y) (hxY : x ≤ Y) (hE : 1 / 4 ≤ eW l A B) :
    |Ga l A B x - (L0 (Gl q l) (x * (1 + Gl q l))).re - x * ((vv l B A + vv l A B) * (L1 (Gl q l) (x * (1 + Gl q l))).re +
      vv l A A * (B2 (Gl q l) (x * (1 + Gl q l))).re)| ≤ 10 ^ 10 * Y ^ 2 * (vv l A A + vv l B A + vv l A B) ^ 2 := by
  have hh0 : 0 ≤ Gl q l := by have := vv_nonneg l B B; rwa [vv_const hB] at this
  have hh1 := Gl_lt_one hq l
  have hU := vv_nonneg l A A
  have hP := vv_nonneg l B A
  have hQ := vv_nonneg l A B
  have hU1 := (vv_le l A A).trans hh1.le
  have hP1 := (vv_le l B A).trans hh1.le
  have hQ1 := (vv_le l A B).trans hh1.le
  have kA := kk_ker hq hl1 hAB hE
  have m1 := gap_kk hq hl1 hAB hE hg hx
  set H := Gl q l with hH
  set U := vv l A A with hUd
  set P := vv l B A with hPd
  set Q := vv l A B with hQd
  set w := U + P + Q with hw
  have hw0 : 0 ≤ w := by positivity
  set y := x * (1 + H) with hy
  have hy0 : 0 ≤ y := by positivity
  have k0k := k0_ker hh0
  have dk0 := d_k hh0
  have PQ1 : P * Q ≤ w := by nlinarith
  have PQ2 : P * Q ≤ w ^ 2 := by nlinarith [mul_nonneg hU hP, mul_nonneg hU hQ, mul_nonneg hP hQ, sq_nonneg U, sq_nonneg P, sq_nonneg Q]
  have PQ0 : 0 ≤ P * Q := by positivity
  have nr : ∀ {r R : ℝ}, 0 ≤ r → r ≤ R → ‖(r:ℂ)‖ ≤ R := fun h1 h2 => by rw [Complex.norm_real, Real.norm_of_nonneg h1]; exact h2
  -- the exact equation of the kernel
  have id1 : ∀ τ, kk l A B τ - (1 + H) * k0 H τ = (U - P - Q) * k0 H τ - U * ((kk l A B τ) * (hp τ)⁻¹) + (P * Q : ℝ) * (k0 H τ * kk l A B τ) := by
    intro τ
    have n1 := Hv_ne hq hl1 hAB τ
    have n2 := norm_pos_iff.1 (hp_pos τ)
    have n3 := beta_ne hh0 τ
    have e1 : Hv l A B τ = hp τ * (hp (-τ) + H) + U * (hp (-τ) + H) - P * Q := by
      rw [Hv, vv_const hB]; ring
    have e2 : kk l A B τ * (hp τ * (hp (-τ) + H) + U * (hp (-τ) + H) - P * Q) = 1 + H + U - P - Q := by
      rw [← e1, kk, div_mul_cancel₀ _ n1, eW, vv_const hB]; push_cast; ring
    have e3 : k0 H τ * (hp τ * (hp (-τ) + H)) = 1 := by rw [k0, mm]; field_simp
    have e4 : k0 H τ * (hp (-τ) + H) = (hp τ)⁻¹ := by rw [k0, mm]; field_simp
    generalize kk l A B τ = K at e2 ⊢
    rw [← e4]
    generalize k0 H τ = k at e3 ⊢
    push_cast
    linear_combination k * e2 - K * e3
  have dK : Dec (fun τ => kk l A B τ - (1 + H) * k0 H τ) (10 ^ 4 * w) := by
    have d1 := dk0.smul (U - P - Q : ℂ)
    have d2 := (kA.dec.mul ihp_cont ihp_norm).smul (U : ℂ)
    have d3 := (dk0.mul kA.dec.cont kA.dec.le4).smul ((P * Q : ℝ) : ℂ)
    have := (d1.sub d2).add d3
    rw [show (fun τ => kk l A B τ - (1 + H) * k0 H τ) = _ from funext id1]
    refine this.mono ?_
    have a1 : ‖(U - P - Q : ℂ)‖ ≤ w := (norm_sub_bd (norm_sub_bd (nr hU le_rfl) (nr hP le_rfl)) (nr hQ le_rfl)).trans (by linarith)
    have a2 : ‖(U : ℂ)‖ ≤ w := nr hU (by linarith)
    have a3 : ‖((P * Q : ℝ) : ℂ)‖ ≤ w := nr PQ0 PQ1
    calc _ ≤ w * 1 + w * (1274 * 2) + w * (1 * (4 * 1274)) := by gcongr
      _ ≤ _ := by linarith
  set r : ℝ → ℂ := fun τ => (P * Q : ℝ) * (k0 H τ * kk l A B τ) - U * ((kk l A B τ - (1 + H) * k0 H τ) * (hp τ)⁻¹) with hr
  have dr : Dec r (10 ^ 5 * w ^ 2) := by
    have d1 := (dk0.mul kA.dec.cont kA.dec.le4).smul ((P * Q : ℝ) : ℂ)
    have d2 := (dK.mul ihp_cont ihp_norm).smul (U : ℂ)
    refine (d1.sub d2).mono ?_
    have a2 : ‖(U : ℂ)‖ ≤ w := nr hU (by linarith)
    have a3 : ‖((P * Q : ℝ) : ℂ)‖ ≤ w ^ 2 := nr PQ0 PQ2
    calc _ ≤ w ^ 2 * (1 * (4 * 1274)) + w * (10 ^ 4 * w * 2) := by gcongr
      _ ≤ _ := by nlinarith
  have id2 : ∀ τ, x * kk l A B τ - y * k0 H τ = x * (-(P + Q) * k0 H τ - U * ((hp τ)⁻¹ * (hp τ)⁻¹) + r τ) := by
    intro τ
    have n2 := norm_pos_iff.1 (hp_pos τ)
    have n3 := beta_ne hh0 τ
    have h1 := id1 τ
    have e4 : (1 + H) * k0 H τ * (hp τ)⁻¹ = k0 H τ + (hp τ)⁻¹ * (hp τ)⁻¹ := by
      have : (hp τ : ℂ) + hp (-τ) = 1 := by rw [hp, hp]; push_cast; ring
      rw [k0, mm]; field_simp; linear_combination -this
    simp only [hr]
    rw [hy]; push_cast
    generalize kk l A B τ = K at h1 ⊢
    generalize (hp τ)⁻¹ = z at h1 e4 ⊢
    generalize k0 H τ = k at h1 e4 ⊢
    push_cast at h1
    linear_combination (x:ℂ) * h1 - (x:ℂ) * U * e4
  have xx : ‖(x:ℂ)‖ ≤ Y := nr hx.le hxY
  have dx : Dec (fun τ => x * kk l A B τ - y * k0 H τ) (Y * (10 ^ 4 * w)) := by
    have := (dK.smul (x:ℂ)).mono (mul_le_mul_of_nonneg_right xx (by positivity))
    refine ⟨((continuous_const.mul kA.dec.cont).sub (continuous_const.mul dk0.cont)), fun τ => ?_⟩
    have h1 := this.bd τ
    rwa [mul_sub, show (x:ℂ) * ((1 + H) * k0 H τ) = y * k0 H τ by rw [hy]; push_cast; ring] at h1
  have m3 := Lc_main_second k0k kA hy0 hx.le dx
  rw [← m1] at m3
  have f1 := k0k.dec_exp dk0 hy0
  have f2 := k0k.dec_exp ihp_dec hy0
  have f3 := k0k.dec_exp dr hy0
  have hsplit : (Lc fun τ => (x * kk l A B τ - y * k0 H τ) * Complex.exp (-(y * k0 H τ))) =
      -((x * (P + Q) : ℝ) : ℂ) * L1 H y - ((x * U : ℝ) : ℂ) * B2 H y + (x : ℂ) * Lc fun τ => r τ * Complex.exp (-(y * k0 H τ)) := by
    rw [L1, B2, ← Lc_smul, ← Lc_smul, ← Lc_smul, ← Lc_sub (f1.smul _) (f2.smul _), ← Lc_add ((f1.smul _).sub (f2.smul _)) (f3.smul _)]
    congr 1; funext τ
    rw [id2 τ]
    generalize Complex.exp (-(y * k0 H τ)) = z
    push_cast; ring
  have nZ := f3.norm_Lc
  set Z := Lc fun τ => r τ * Complex.exp (-(y * k0 H τ))
  rw [hsplit] at m3
  have m4 := (Complex.abs_re_le_norm _).trans m3
  change |((Ga l A B x : ℂ) - L0 H y + _).re| ≤ _ at m4
  rw [← Complex.ofReal_neg, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at m4
  have m5 := (Complex.abs_re_le_norm Z).trans nZ
  have m6 : |x * Z.re| ≤ Y * (4 * (10 ^ 5 * w ^ 2)) := by rw [abs_mul, abs_of_pos hx]; gcongr
  have e : Ga l A B x - (L0 H y).re - x * ((P + Q) * (L1 H y).re + U * (B2 H y).re) =
      (Ga l A B x - (L0 H y).re + (-(x * (P + Q)) * (L1 H y).re - x * U * (B2 H y).re + x * Z.re)) - x * Z.re := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add m4 m6).trans ?_)
  have : Y * w ^ 2 ≤ Y ^ 2 * w ^ 2 := by gcongr; nlinarith
  have h2 : 0 ≤ Y ^ 2 * w ^ 2 := by positivity
  nlinarith

end LittExact
