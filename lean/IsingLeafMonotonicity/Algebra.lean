import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Algebraic Core for Universal Leaf-Edge Monotonicity

For a pendant leaf `v` attached only to a hub `u` with coupling `J` and zero external field at `v`,
the conditional orthonormal `(a, b)` decomposition fixes the norm and every Dirichlet term except at
the hub `u`. For each fixed configuration of `V \ {u, v}` with rest field `h`, the hub energy is
proportional to `leafBlock h J da bp bm`.

We prove unconditionally that for any `h : ℝ`, any `J₀ ≥ 0`, and any monotone square
`fmm ≤ fmp ≤ fpp`, `fmm ≤ fpm ≤ fpp`, the derivative of `leafBlock h · da bp bm` at `J = J₀` is
`≤ 0`.
-/

namespace IsingLeafMonotonicity

noncomputable def wp (h J : ℝ) : ℝ :=
  1 / (2 * Real.cosh J * Real.cosh (h + J))

noncomputable def wm (h J : ℝ) : ℝ :=
  1 / (2 * Real.cosh J * Real.cosh (h - J))

noncomputable def dwp (h J : ℝ) : ℝ :=
  -(2 * Real.sinh J * Real.cosh (h + J) + 2 * Real.cosh J * Real.sinh (h + J)) /
    (2 * Real.cosh J * Real.cosh (h + J)) ^ 2

noncomputable def dwm (h J : ℝ) : ℝ :=
  -(2 * Real.sinh J * Real.cosh (h - J) - 2 * Real.cosh J * Real.sinh (h - J)) /
    (2 * Real.cosh J * Real.cosh (h - J)) ^ 2

noncomputable def vp (J da bp bm : ℝ) : ℝ :=
  da + Real.exp (-J) * bp - Real.exp J * bm

noncomputable def vm (J da bp bm : ℝ) : ℝ :=
  da - Real.exp J * bp + Real.exp (-J) * bm

noncomputable def dvp (J bp bm : ℝ) : ℝ :=
  -Real.exp (-J) * bp - Real.exp J * bm

noncomputable def dvm (J bp bm : ℝ) : ℝ :=
  -Real.exp J * bp - Real.exp (-J) * bm

noncomputable def leafBlock (h J da bp bm : ℝ) : ℝ :=
  wp h J * (vp J da bp bm) ^ 2 + wm h J * (vm J da bp bm) ^ 2

noncomputable def leafBlockDeriv (h J da bp bm : ℝ) : ℝ :=
  dwp h J * (vp J da bp bm) ^ 2 + wp h J * (2 * vp J da bp bm * dvp J bp bm) +
  (dwm h J * (vm J da bp bm) ^ 2 + wm h J * (2 * vm J da bp bm * dvm J bp bm))

lemma hasDerivAt_wp (h J : ℝ) : HasDerivAt (fun t => wp h t) (dwp h J) J := by
  unfold wp dwp
  have hden : 2 * Real.cosh J * Real.cosh (h + J) ≠ 0 := by
    have h1 : 0 < Real.cosh J := Real.cosh_pos J
    have h2 : 0 < Real.cosh (h + J) := Real.cosh_pos (h + J)
    positivity
  have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.cosh t) (2 * Real.sinh J) J := by
    simpa using (Real.hasDerivAt_cosh J).const_mul 2
  have hd2 : HasDerivAt (fun t : ℝ => Real.cosh (h + t)) (Real.sinh (h + J)) J := by
    have hlin : HasDerivAt (fun t : ℝ => h + t) 1 J := by
      simpa using (hasDerivAt_id J).const_add h
    have hc := (Real.hasDerivAt_cosh (h + J)).comp J hlin
    simpa [Function.comp_def] using hc
  have hprod := hd1.mul hd2
  have hdiv := (hasDerivAt_const J (1 : ℝ)).div hprod hden
  dsimp only [Pi.div_def, Pi.mul_def] at hdiv
  have heq : (0 * (2 * Real.cosh J * Real.cosh (h + J)) -
      1 * (2 * Real.sinh J * Real.cosh (h + J) + 2 * Real.cosh J * Real.sinh (h + J))) /
      (2 * Real.cosh J * Real.cosh (h + J)) ^ 2 =
      -(2 * Real.sinh J * Real.cosh (h + J) + 2 * Real.cosh J * Real.sinh (h + J)) /
      (2 * Real.cosh J * Real.cosh (h + J)) ^ 2 := by ring
  rwa [heq] at hdiv

lemma hasDerivAt_wm (h J : ℝ) : HasDerivAt (fun t => wm h t) (dwm h J) J := by
  unfold wm dwm
  have hden : 2 * Real.cosh J * Real.cosh (h - J) ≠ 0 := by
    have h1 : 0 < Real.cosh J := Real.cosh_pos J
    have h2 : 0 < Real.cosh (h - J) := Real.cosh_pos (h - J)
    positivity
  have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.cosh t) (2 * Real.sinh J) J := by
    simpa using (Real.hasDerivAt_cosh J).const_mul 2
  have hd2 : HasDerivAt (fun t : ℝ => Real.cosh (h - t)) (-Real.sinh (h - J)) J := by
    have hlin : HasDerivAt (fun t : ℝ => h - t) (-1) J := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id J).neg.const_add h
    have hc := (Real.hasDerivAt_cosh (h - J)).comp J hlin
    simpa [Function.comp_def] using hc
  have hprod := hd1.mul hd2
  have hdiv := (hasDerivAt_const J (1 : ℝ)).div hprod hden
  dsimp only [Pi.div_def, Pi.mul_def] at hdiv
  have heq : (0 * (2 * Real.cosh J * Real.cosh (h - J)) -
      1 * (2 * Real.sinh J * Real.cosh (h - J) + 2 * Real.cosh J * -Real.sinh (h - J))) /
      (2 * Real.cosh J * Real.cosh (h - J)) ^ 2 =
      -(2 * Real.sinh J * Real.cosh (h - J) - 2 * Real.cosh J * Real.sinh (h - J)) /
      (2 * Real.cosh J * Real.cosh (h - J)) ^ 2 := by ring
  rwa [heq] at hdiv

lemma hasDerivAt_exp_neg (J : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-J)) J := by
  have hc := (Real.hasDerivAt_exp (-J)).comp J (hasDerivAt_id J).neg
  simpa [Function.comp_def] using hc

lemma hasDerivAt_vp (J da bp bm : ℝ) :
    HasDerivAt (fun t => vp t da bp bm) (dvp J bp bm) J := by
  unfold vp dvp
  have h := ((hasDerivAt_const J da).add ((hasDerivAt_exp_neg J).mul_const bp)).sub
    ((Real.hasDerivAt_exp J).mul_const bm)
  have heq : 0 + -Real.exp (-J) * bp - Real.exp J * bm = -Real.exp (-J) * bp - Real.exp J * bm := by ring
  rwa [heq] at h

lemma hasDerivAt_vm (J da bp bm : ℝ) :
    HasDerivAt (fun t => vm t da bp bm) (dvm J bp bm) J := by
  unfold vm dvm
  have h := ((hasDerivAt_const J da).sub ((Real.hasDerivAt_exp J).mul_const bp)).add
    ((hasDerivAt_exp_neg J).mul_const bm)
  have heq : 0 - Real.exp J * bp + -Real.exp (-J) * bm = -Real.exp J * bp - Real.exp (-J) * bm := by ring
  rwa [heq] at h

theorem hasDerivAt_leafBlock (h J da bp bm : ℝ) :
    HasDerivAt (fun t => leafBlock h t da bp bm) (leafBlockDeriv h J da bp bm) J := by
  unfold leafBlock leafBlockDeriv
  have hvp2 : HasDerivAt (fun t => (vp t da bp bm) ^ 2) (2 * vp J da bp bm * dvp J bp bm) J := by
    have h := (hasDerivAt_vp J da bp bm).pow 2
    have heq : (↑(2 : ℕ) : ℝ) * vp J da bp bm ^ (2 - 1) * dvp J bp bm =
        2 * vp J da bp bm * dvp J bp bm := by norm_num
    rwa [heq] at h
  have hvm2 : HasDerivAt (fun t => (vm t da bp bm) ^ 2) (2 * vm J da bp bm * dvm J bp bm) J := by
    have h := (hasDerivAt_vm J da bp bm).pow 2
    have heq : (↑(2 : ℕ) : ℝ) * vm J da bp bm ^ (2 - 1) * dvm J bp bm =
        2 * vm J da bp bm * dvm J bp bm := by norm_num
    rwa [heq] at h
  exact ((hasDerivAt_wp h J).mul hvp2).add ((hasDerivAt_wm h J).mul hvm2)

private lemma wp_xy (h J : ℝ) :
    let x := Real.exp h; let y := Real.exp J
    wp h J = 2 * x * y ^ 2 / ((y ^ 2 + 1) * (x ^ 2 * y ^ 2 + 1)) := by
  intro x y
  have hx : 0 < x := Real.exp_pos h
  have hy : 0 < y := Real.exp_pos J
  unfold wp
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_add, Real.exp_neg, Real.exp_add]
  change 1 / (2 * ((y + y⁻¹) / 2) * ((x * y + (x * y)⁻¹) / 2)) = _
  field_simp

private lemma wm_xy (h J : ℝ) :
    let x := Real.exp h; let y := Real.exp J
    wm h J = 2 * x * y ^ 2 / ((y ^ 2 + 1) * (x ^ 2 + y ^ 2)) := by
  intro x y
  have hx : 0 < x := Real.exp_pos h
  have hy : 0 < y := Real.exp_pos J
  unfold wm
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_sub, Real.exp_neg, Real.exp_sub]
  change 1 / (2 * ((y + y⁻¹) / 2) * ((x / y + (x / y)⁻¹) / 2)) = _
  field_simp

private lemma dwp_xy (h J : ℝ) :
    let x := Real.exp h; let y := Real.exp J
    dwp h J = 4 * x * y ^ 2 * (1 - x ^ 2 * y ^ 4) / ((y ^ 2 + 1) ^ 2 * (x ^ 2 * y ^ 2 + 1) ^ 2) := by
  intro x y
  have hx : 0 < x := Real.exp_pos h
  have hy : 0 < y := Real.exp_pos J
  unfold dwp
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_add,
      Real.exp_neg, Real.exp_add]
  change -(2 * ((y - y⁻¹) / 2) * ((x * y + (x * y)⁻¹) / 2) +
           2 * ((y + y⁻¹) / 2) * ((x * y - (x * y)⁻¹) / 2)) /
         (2 * ((y + y⁻¹) / 2) * ((x * y + (x * y)⁻¹) / 2)) ^ 2 = _
  field_simp
  ring

private lemma dwm_xy (h J : ℝ) :
    let x := Real.exp h; let y := Real.exp J
    dwm h J = 4 * x * y ^ 2 * (x ^ 2 - y ^ 4) / ((y ^ 2 + 1) ^ 2 * (x ^ 2 + y ^ 2) ^ 2) := by
  intro x y
  have hx : 0 < x := Real.exp_pos h
  have hy : 0 < y := Real.exp_pos J
  unfold dwm
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_sub,
      Real.exp_neg, Real.exp_sub]
  change -(2 * ((y - y⁻¹) / 2) * ((x / y + (x / y)⁻¹) / 2) -
           2 * ((y + y⁻¹) / 2) * ((x / y - (x / y)⁻¹) / 2)) /
         (2 * ((y + y⁻¹) / 2) * ((x / y + (x / y)⁻¹) / 2)) ^ 2 = _
  field_simp
  ring

/-- Exact 5-term rational identity for Case A (`vm ≥ vp`, i.e., `gm ≥ gp`). -/
lemma leafBlockDeriv_caseA_eq (h J a b d : ℝ) :
    let x := Real.exp h
    let y := Real.exp J
    let P := x ^ 2 * y ^ 2 + 1
    let Q := x ^ 2 + y ^ 2
    let R := y ^ 2 + 1
    let bp := b / (2 * Real.cosh J)
    let bm := (b + d) / (2 * Real.cosh J)
    let da := a - Real.exp (-J) * bp + Real.exp J * bm
    leafBlockDeriv h J da bp bm =
      -(4 * x * y ^ 2 *
        (x ^ 2 * (x ^ 2 + 1) * (y ^ 2 - 1) * R ^ 2 * a ^ 2 +
         (x ^ 2 + 1) * Q * R * P * (a * b) +
         R * P * (x ^ 2 * (y ^ 2 - 1) + x ^ 2 * y ^ 2 + y ^ 2) * (a * d) +
         Q * P ^ 2 * (b * d) +
         y ^ 2 * P ^ 2 * d ^ 2)) / (Q ^ 2 * R * P ^ 2) := by
  intro x y P Q R bp bm da
  have hx : 0 < x := Real.exp_pos h
  have hy : 0 < y := Real.exp_pos J
  have hP : 0 < P := by dsimp only [P]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hvp : vp J da bp bm = a := by
    unfold vp; dsimp only [da]; ring
  have hvm : vm J da bp bm = a + d := by
    unfold vm; dsimp only [da, bp, bm]
    rw [Real.cosh_eq, Real.exp_neg]
    change a - y⁻¹ * (b / (2 * ((y + y⁻¹) / 2))) + y * ((b + d) / (2 * ((y + y⁻¹) / 2))) -
           y * (b / (2 * ((y + y⁻¹) / 2))) + y⁻¹ * ((b + d) / (2 * ((y + y⁻¹) / 2))) = a + d
    field_simp
    ring
  have hdvp : dvp J bp bm = -(b + y ^ 2 * (b + d)) / R := by
    unfold dvp; dsimp only [bp, bm, R]
    rw [Real.cosh_eq, Real.exp_neg]
    change -y⁻¹ * (b / (2 * ((y + y⁻¹) / 2))) - y * ((b + d) / (2 * ((y + y⁻¹) / 2))) = _
    field_simp
    ring
  have hdvm : dvm J bp bm = -(y ^ 2 * b + (b + d)) / R := by
    unfold dvm; dsimp only [bp, bm, R]
    rw [Real.cosh_eq, Real.exp_neg]
    change -y * (b / (2 * ((y + y⁻¹) / 2))) - y⁻¹ * ((b + d) / (2 * ((y + y⁻¹) / 2))) = _
    field_simp
    ring
  unfold leafBlockDeriv
  rw [hvp, hvm, hdvp, hdvm, wp_xy, wm_xy, dwp_xy, dwm_xy]
  dsimp only [P, Q, R]
  field_simp
  ring

lemma leafBlockDeriv_caseA_nonpos {h J a b d : ℝ}
    (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    let bp := b / (2 * Real.cosh J)
    let bm := (b + d) / (2 * Real.cosh J)
    let da := a - Real.exp (-J) * bp + Real.exp J * bm
    leafBlockDeriv h J da bp bm ≤ 0 := by
  dsimp only
  rw [leafBlockDeriv_caseA_eq]
  set x := Real.exp h
  set y := Real.exp J
  have hx : 0 < x := Real.exp_pos h
  have hy1 : 1 ≤ y := Real.one_le_exp hJ
  have hy : 0 < y := Real.exp_pos J
  have hy2 : 0 ≤ y ^ 2 - 1 := by nlinarith
  have hden : 0 < (x ^ 2 + y ^ 2) ^ 2 * (y ^ 2 + 1) * (x ^ 2 * y ^ 2 + 1) ^ 2 := by positivity
  have hnum :
      0 ≤ 4 * x * y ^ 2 *
        (x ^ 2 * (x ^ 2 + 1) * (y ^ 2 - 1) * (y ^ 2 + 1) ^ 2 * a ^ 2 +
         (x ^ 2 + 1) * (x ^ 2 + y ^ 2) * (y ^ 2 + 1) * (x ^ 2 * y ^ 2 + 1) * (a * b) +
         (y ^ 2 + 1) * (x ^ 2 * y ^ 2 + 1) * (x ^ 2 * (y ^ 2 - 1) + x ^ 2 * y ^ 2 + y ^ 2) * (a * d) +
         (x ^ 2 + y ^ 2) * (x ^ 2 * y ^ 2 + 1) ^ 2 * (b * d) +
         y ^ 2 * (x ^ 2 * y ^ 2 + 1) ^ 2 * d ^ 2) := by
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le

lemma leafBlockDeriv_symm (h J da bp bm : ℝ) :
    leafBlockDeriv (-h) J da bm bp = leafBlockDeriv h J da bp bm := by
  unfold leafBlockDeriv wp wm dwp dwm vp vm dvp dvm
  have h1 : -h + J = -(h - J) := by ring
  have h2 : -h - J = -(h + J) := by ring
  rw [h1, h2, Real.cosh_neg, Real.cosh_neg, Real.sinh_neg, Real.sinh_neg]
  ring

/-- Universal nonpositivity of `leafBlockDeriv` for ANY monotone square `(fpp, fpm, fmp, fmm)`. -/
theorem leafBlockDeriv_monotone_nonpos {h J fpp fpm fmp fmm : ℝ}
    (hJ : 0 ≤ J)
    (h1 : fmm ≤ fmp) (h2 : fmm ≤ fpm) (h3 : fmp ≤ fpp) (h4 : fpm ≤ fpp) :
    let p1 := Real.exp J / (2 * Real.cosh J)
    let q1 := Real.exp (-J) / (2 * Real.cosh J)
    let ap := p1 * fpp + q1 * fpm
    let am := q1 * fmp + p1 * fmm
    let bp := (fpp - fpm) / (2 * Real.cosh J)
    let bm := (fmp - fmm) / (2 * Real.cosh J)
    leafBlockDeriv h J (ap - am) bp bm ≤ 0 := by
  intro p1 q1 ap am bp bm
  have hch : Real.cosh J ≠ 0 := (Real.cosh_pos J).ne'
  have hda_eq : ap - am = (fpp - fmp) - Real.exp (-J) * bp + Real.exp J * bm := by
    dsimp only [ap, am, p1, q1, bp, bm]
    have hsum : Real.exp J + Real.exp (-J) = 2 * Real.cosh J := by
      rw [Real.cosh_eq]; ring
    field_simp
    linear_combination (fpp - fmp) * hsum
  have hda_eq2 : ap - am = (fpm - fmm) - Real.exp (-J) * bm + Real.exp J * bp := by
    dsimp only [ap, am, p1, q1, bp, bm]
    have hsum : Real.exp J + Real.exp (-J) = 2 * Real.cosh J := by
      rw [Real.cosh_eq]; ring
    field_simp
    linear_combination (fpm - fmm) * hsum
  by_cases hle : fpp - fpm ≤ fmp - fmm
  · have ha : 0 ≤ fpp - fmp := sub_nonneg.mpr h3
    have hb : 0 ≤ fpp - fpm := sub_nonneg.mpr h4
    have hd : 0 ≤ (fmp - fmm) - (fpp - fpm) := sub_nonneg.mpr hle
    have hbm : bm = ((fpp - fpm) + ((fmp - fmm) - (fpp - fpm))) / (2 * Real.cosh J) := by
      dsimp only [bm]; ring_nf
    rw [hda_eq, hbm]
    exact leafBlockDeriv_caseA_nonpos hJ ha hb hd
  · have hlt : fmp - fmm < fpp - fpm := not_le.mp hle
    rw [← leafBlockDeriv_symm h J (ap - am) bp bm]
    have ha : 0 ≤ fpm - fmm := sub_nonneg.mpr h2
    have hb : 0 ≤ fmp - fmm := sub_nonneg.mpr h1
    have hd : 0 ≤ (fpp - fpm) - (fmp - fmm) := sub_nonneg.mpr hlt.le
    have hbp : bp = ((fmp - fmm) + ((fpp - fpm) - (fmp - fmm))) / (2 * Real.cosh J) := by
      dsimp only [bp]; ring_nf
    rw [hda_eq2, hbp]
    exact leafBlockDeriv_caseA_nonpos hJ ha hb hd

end IsingLeafMonotonicity
