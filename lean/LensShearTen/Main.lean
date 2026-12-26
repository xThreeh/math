import Mathlib

/-!
# Ten bright images of an isothermal elliptical lens with shear

Khavinson and Lundberg (arXiv:0908.3310, Conjecture 4.1 (ii)) conjectured that the lens equation
`ζ = arcsin (k / conj ζ) + ω + α conj ζ`, with the principal branch of the arcsine, has at most
eight solutions. For `k = 2.028`, `α = -0.132`, `ω = 0.927 i` it has at least ten, and all of them
lie outside the ellipse with foci `±k` and axes in ratio `40 : 1`.
-/

open Complex ComplexConjugate Set

namespace LensShearTen

/-- `ζ` solves `ζ = arcsin (k / conj ζ) + ω + α conj ζ` with the arcsine in the open strip
`|Re| < π / 2`. -/
def Bright (k : ℝ) (α ω ζ : ℂ) : Prop :=
  ∃ s : ℂ, |s.re| < Real.pi / 2 ∧ sin s = k / conj ζ ∧ ζ = s + ω + α * conj ζ

/-! ### A Newton step with an explicit error -/

/-- The argument of the sine, `ζ - ω - α conj ζ`. -/
noncomputable def arg' (z : ℂ) : ℂ := z - 927 / 1000 * I + 132 / 1000 * conj z

theorem arg'_sub (a b : ℂ) : arg' a - arg' b = (a - b) + 132 / 1000 * conj (a - b) := by
  simp only [arg', map_sub]; ring

theorem norm_arg'_sub_le (a b : ℂ) : ‖arg' a - arg' b‖ ≤ 2 * ‖a - b‖ := by
  rw [arg'_sub]
  have h : ‖(132 / 1000 : ℂ) * conj (a - b)‖ = 132 / 1000 * ‖a - b‖ := by
    rw [norm_mul, norm_conj]; norm_num
  have := norm_add_le (a - b) (132 / 1000 * conj (a - b))
  have := norm_nonneg (a - b)
  linarith

theorem exp_norm_le {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖exp w‖ ≤ 8 := by
  refine (norm_exp_le_exp_norm w).trans ((Real.exp_le_exp.2 hw).trans ?_)
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_pos 1
  rw [h]; nlinarith

theorem sin_norm_le {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖sin w‖ ≤ 8 := by
  have h1 : ‖exp (-w * I)‖ ≤ 8 := exp_norm_le (by simpa using hw)
  have h2 : ‖exp (w * I)‖ ≤ 8 := exp_norm_le (by simpa using hw)
  have h3 := norm_sub_le (exp (-w * I)) (exp (w * I))
  have : ‖sin w‖ = ‖exp (-w * I) - exp (w * I)‖ / 2 := by simp [sin]
  linarith

theorem cos_norm_le {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖cos w‖ ≤ 8 := by
  have h1 : ‖exp (-w * I)‖ ≤ 8 := exp_norm_le (by simpa using hw)
  have h2 : ‖exp (w * I)‖ ≤ 8 := exp_norm_le (by simpa using hw)
  have h3 := norm_add_le (exp (w * I)) (exp (-w * I))
  have : ‖cos w‖ = ‖exp (w * I) + exp (-w * I)‖ / 2 := by simp [cos]
  linarith

theorem sin_lip {v w : ℂ} (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) : ‖sin v - sin w‖ ≤ 8 * ‖v - w‖ :=
  (convex_closedBall (0 : ℂ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := sin) (f' := cos) (fun x _ => (hasDerivAt_sin x).hasDerivWithinAt)
    (fun x hx => cos_norm_le (by simpa using hx)) (by simpa using hw) (by simpa using hv)

theorem cos_lip {v w : ℂ} (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) : ‖cos v - cos w‖ ≤ 8 * ‖v - w‖ :=
  (convex_closedBall (0 : ℂ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := cos) (f' := fun x => -sin x) (fun x _ => (hasDerivAt_cos x).hasDerivWithinAt)
    (fun x hx => by rw [norm_neg]; exact sin_norm_le (by simpa using hx))
    (by simpa using hw) (by simpa using hv)

theorem newton (z₀ S C : ℂ) (r ε m : ℝ) (hr : 0 < r) (hm : 0 ≤ m)
    (hS : ‖sin (arg' z₀) - S‖ ≤ ε) (hC : ‖cos (arg' z₀) - C‖ ≤ ε)
    (h₀ : ‖arg' z₀‖ + 2 * r ≤ 2) (hz : ‖z₀‖ + r ≤ 3) (hC8 : ‖C‖ ≤ 8)
    (P Q : ℂ) (hP : P = conj z₀ * C) (hQ : Q = S + 132 / 1000 * P)
    (hD : normSq P - normSq Q ≠ 0) (hPQ : ‖P‖ + ‖Q‖ ≤ m * |normSq P - normSq Q|)
    (hk : m * (7 * ε + 128 * r) ≤ 1 / 2)
    (hstart : m * (‖conj z₀ * S - 2028 / 1000‖ + 3 * ε) ≤ r / 2) :
    ∃ z, ‖z - z₀‖ ≤ r ∧ conj z * sin (arg' z) = 2028 / 1000 := by
  set D : ℝ := normSq P - normSq Q with hDdef
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hDc : (D : ℂ) = P * conj P - Q * conj Q := by
    rw [mul_conj, mul_conj, hDdef]; push_cast; ring
  let H : ℂ → ℂ := fun z => conj z * sin (arg' z) - 2028 / 1000
  let M : ℂ → ℂ := fun w => (conj P * w - Q * conj w) / D
  let T : ℂ → ℂ := fun z => z - M (H z)
  have Msub (a b : ℂ) : M a - M b = M (a - b) := by simp only [M, map_sub]; ring
  have ML (d : ℂ) : M (P * d + Q * conj d) = d := by
    simp only [M, map_add, map_mul, conj_conj]
    rw [div_eq_iff hD', hDc]; ring
  have LM (w : ℂ) : P * M w + Q * conj (M w) = w := by
    simp only [M, map_div₀, map_sub, map_mul, conj_conj, conj_ofReal]
    field_simp
    rw [hDc]; ring
  have Mle (w : ℂ) : ‖M w‖ ≤ m * ‖w‖ := by
    have h1 : ‖conj P * w - Q * conj w‖ ≤ (‖P‖ + ‖Q‖) * ‖w‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_conj, norm_conj]; linarith
    have h2 : 0 < |D| := abs_pos.2 hD
    simp only [M]
    rw [norm_div, norm_real, Real.norm_eq_abs, div_le_iff₀ h2]
    calc _ ≤ _ := h1
      _ ≤ (m * |D|) * ‖w‖ := by gcongr
      _ = _ := by ring
  have hε : 0 ≤ ε := (norm_nonneg _).trans hS
  have ball {a : ℂ} (ha : ‖a - z₀‖ ≤ r) : ‖arg' a - arg' z₀‖ ≤ 2 * r :=
    (norm_arg'_sub_le _ _).trans (by linarith)
  have two {w : ℂ} (hw : ‖w - arg' z₀‖ ≤ 2 * r) : ‖w‖ ≤ 2 := by
    have := norm_add_le (w - arg' z₀) (arg' z₀)
    rw [sub_add_cancel] at this; linarith
  have two₀ : ‖arg' z₀‖ ≤ 2 := by linarith
  have lin {v w : ℂ} (hv : ‖v - arg' z₀‖ ≤ 2 * r) (hw : ‖w - arg' z₀‖ ≤ 2 * r) :
      ‖sin v - sin w - C * (v - w)‖ ≤ (ε + 16 * r) * ‖v - w‖ := by
    have key := (convex_closedBall (arg' z₀) (2 * r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => sin x - C * x) (f' := fun x => cos x - C) (C := ε + 16 * r)
      (fun x _ => ((hasDerivAt_sin x).sub
        (by simpa using (hasDerivAt_id x).const_mul C)).hasDerivWithinAt)
      (fun x hx => by
        have hx' : ‖x - arg' z₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hx
        have h1 := cos_lip (two hx') two₀
        have h2 := norm_add_le (cos x - cos (arg' z₀)) (cos (arg' z₀) - C)
        rw [sub_add_sub_cancel] at h2; linarith)
      (x := w) (y := v) (by simpa [dist_eq_norm] using hw) (by simpa [dist_eq_norm] using hv)
    have e : sin v - sin w - C * (v - w) = (sin v - C * v) - (sin w - C * w) := by ring
    rw [e]; exact key
  have contr {a b : ℂ} (ha : ‖a - z₀‖ ≤ r) (hb : ‖b - z₀‖ ≤ r) :
      ‖T a - T b‖ ≤ 1 / 2 * ‖a - b‖ := by
    set d := a - b with hd
    have hσ : ‖arg' a - arg' b‖ ≤ 2 * ‖d‖ := norm_arg'_sub_le a b
    let R := conj d * (sin (arg' a) - S)
      + conj b * (sin (arg' a) - sin (arg' b) - C * (arg' a - arg' b))
      + conj (b - z₀) * (C * (arg' a - arg' b))
    have hR : H a - H b - (P * d + Q * conj d) = R := by
      simp only [H, R, arg'_sub, hP, hQ, hd, map_sub]; ring
    have hT : T a - T b = - M R := by
      rw [← hR, ← Msub, ← Msub, ML]; simp only [T, hd]; ring
    have hb3 : ‖b‖ ≤ 3 := by
      have := norm_add_le (b - z₀) z₀
      rw [sub_add_cancel] at this; linarith
    have n1 : ‖sin (arg' a) - S‖ ≤ ε + 16 * r := by
      have h1 := sin_lip (two (ball ha)) two₀
      have h2 := norm_add_le (sin (arg' a) - sin (arg' z₀)) (sin (arg' z₀) - S)
      have h3 := ball ha
      rw [sub_add_sub_cancel] at h2; linarith
    have n2 := (lin (ball ha) (ball hb)).trans
      (mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ ε + 16 * r))
    have hRle : ‖R‖ ≤ (7 * ε + 128 * r) * ‖d‖ := by
      have t1 : ‖conj d * (sin (arg' a) - S)‖ ≤ ‖d‖ * (ε + 16 * r) := by
        rw [norm_mul, norm_conj]; gcongr
      have t2 : ‖conj b * (sin (arg' a) - sin (arg' b) - C * (arg' a - arg' b))‖
          ≤ 3 * ((ε + 16 * r) * (2 * ‖d‖)) := by
        rw [norm_mul, norm_conj]; gcongr
      have t3 : ‖conj (b - z₀) * (C * (arg' a - arg' b))‖ ≤ r * (8 * (2 * ‖d‖)) := by
        rw [norm_mul, norm_conj, norm_mul]; gcongr
      have := norm_add₃_le (a := conj d * (sin (arg' a) - S))
        (b := conj b * (sin (arg' a) - sin (arg' b) - C * (arg' a - arg' b)))
        (c := conj (b - z₀) * (C * (arg' a - arg' b)))
      simp only [R]; linarith
    rw [hT, norm_neg]
    calc ‖M R‖ ≤ m * ‖R‖ := Mle R
      _ ≤ m * ((7 * ε + 128 * r) * ‖d‖) := by gcongr
      _ = (m * (7 * ε + 128 * r)) * ‖d‖ := by ring
      _ ≤ _ := by gcongr
  have start : ‖T z₀ - z₀‖ ≤ r / 2 := by
    have e : T z₀ - z₀ = - M (H z₀) := by simp only [T]; ring
    have h1 : ‖H z₀‖ ≤ ‖conj z₀ * S - 2028 / 1000‖ + 3 * ε := by
      have e2 : H z₀ = (conj z₀ * S - 2028 / 1000) + conj z₀ * (sin (arg' z₀) - S) := by
        simp only [H]; ring
      have h2 : ‖conj z₀ * (sin (arg' z₀) - S)‖ ≤ 3 * ε := by
        rw [norm_mul, norm_conj]
        exact mul_le_mul (by linarith) hS (norm_nonneg _) (by norm_num)
      rw [e2]; exact (norm_add_le _ _).trans (by linarith)
    rw [e, norm_neg]
    exact (Mle _).trans ((mul_le_mul_of_nonneg_left h1 hm).trans hstart)
  have hmaps : MapsTo T (Metric.closedBall z₀ r) (Metric.closedBall z₀ r) := by
    intro a ha
    rw [Metric.mem_closedBall, dist_eq_norm] at ha ⊢
    have h1 := contr ha (b := z₀) (by simpa using hr.le)
    have h2 := norm_add_le (T a - T z₀) (T z₀ - z₀)
    rw [sub_add_sub_cancel] at h2; linarith
  have hcon : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have ha := a.2
    have hb := b.2
    rw [Metric.mem_closedBall, dist_eq_norm] at ha hb
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using contr ha hb
  obtain ⟨z, hz1, hz2, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hr.le) (edist_ne_top _ _)
  rw [Metric.mem_closedBall, dist_eq_norm] at hz1
  refine ⟨z, hz1, ?_⟩
  have h0 : M (H z) = 0 := by
    have : z - M (H z) = z := hz2
    simpa using this
  have h1 := LM (H z)
  rw [h0] at h1
  have h2 : H z = 0 := by simpa using h1.symm
  exact sub_eq_zero.1 h2

/-! ### Exact arithmetic with Gaussian rationals -/

/-- A Gaussian rational. -/
structure G where
  re : ℚ
  im : ℚ

namespace G

def toC (z : G) : ℂ := ⟨(z.re : ℝ), (z.im : ℝ)⟩
def add (a b : G) : G := ⟨a.re + b.re, a.im + b.im⟩
def mul (a b : G) : G := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def smul (q : ℚ) (a : G) : G := ⟨q * a.re, q * a.im⟩
def cj (a : G) : G := ⟨a.re, -a.im⟩
def nsq (a : G) : ℚ := a.re * a.re + a.im * a.im
def l1 (a : G) : ℚ := |a.re| + |a.im|

theorem toC_add (a b : G) : (a.add b).toC = a.toC + b.toC := by
  apply Complex.ext <;> simp [toC, add]
theorem toC_mul (a b : G) : (a.mul b).toC = a.toC * b.toC := by
  apply Complex.ext <;> simp [toC, mul]
theorem toC_smul (q : ℚ) (a : G) : (a.smul q).toC = (q : ℂ) * a.toC := by
  apply Complex.ext <;> simp [toC, smul]
theorem toC_cj (a : G) : a.cj.toC = conj a.toC := by
  apply Complex.ext <;> simp [toC, cj]
theorem normSq_toC (a : G) : normSq a.toC = (a.nsq : ℝ) := by
  simp [toC, nsq, normSq_apply]
theorem norm_le_l1 (a : G) : ‖a.toC‖ ≤ (a.l1 : ℝ) := by
  have := norm_le_abs_re_add_abs_im a.toC
  simpa [toC, l1] using this
theorem norm_le_of_nsq {a : G} {q : ℚ} (hq : 0 ≤ q) (h : a.nsq ≤ q * q) : ‖a.toC‖ ≤ (q : ℝ) := by
  have h1 : ‖a.toC‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_toC, sq]; exact_mod_cast h
  exact (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hq)).1 h1

/-- `z ^ m / m!` and the partial sum of the exponential series. -/
def step (z : G) (p : G × G × ℕ) : G × G × ℕ :=
  (p.1.add p.2.1, (p.2.1.mul z).smul (1 / (p.2.2 + 1)), p.2.2 + 1)
def series (z : G) : ℕ → G × G × ℕ
  | 0 => (⟨0, 0⟩, ⟨1, 0⟩, 0)
  | n + 1 => step z (series z n)

theorem series_spec (z : G) (n : ℕ) : (series z n).2.2 = n ∧
    (series z n).2.1.toC = z.toC ^ n / n.factorial ∧
    (series z n).1.toC = ∑ m ∈ Finset.range n, z.toC ^ m / m.factorial := by
  induction n with
  | zero => refine ⟨rfl, ?_, ?_⟩ <;> apply Complex.ext <;> simp [series, toC]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by simp [series, step, h1], ?_, ?_⟩
    · simp only [series, step, toC_smul, toC_mul, h1, h2]
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    · simp only [series, step, toC_add, h2, h3, Finset.sum_range_succ]

theorem exp_series {z : G} (hz : ‖z.toC‖ ≤ 2) :
    ‖exp z.toC - (series z 24).1.toC‖ ≤ 1 / 10 ^ 15 := by
  rw [(series_spec z 24).2.2]
  refine (exp_bound' (n := 24) (by norm_num; linarith)).trans ?_
  calc ‖z.toC‖ ^ 24 / (Nat.factorial 24 : ℝ) * 2 ≤ 2 ^ 24 / (Nat.factorial 24 : ℝ) * 2 := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

end G

open G

def argG (z : G) : G := (z.add ⟨0, -927 / 1000⟩).add (z.cj.smul (132 / 1000))
def turn (z : G) : G := ⟨-z.im, z.re⟩
def sinG (p q : G) : G := (turn (q.add (p.smul (-1)))).smul (1 / 2)
def cosG (p q : G) : G := (p.add q).smul (1 / 2)

theorem toC_turn (z : G) : (turn z).toC = z.toC * I := by
  apply Complex.ext <;> simp [toC, turn]
theorem toC_argG (z : G) : (argG z).toC = arg' z.toC := by
  apply Complex.ext <;> simp [toC, argG, arg', add, cj, G.smul] <;> ring

/-- Everything that has to hold for the numbers `S`, `C` near the sine and the cosine. -/
def good (z s S C : G) : Bool :=
  let P := z.cj.mul C
  let Q := S.add (P.smul (132 / 1000))
  let D := P.nsq - Q.nsq
  decide (s.nsq ≤ 199 / 100 * (199 / 100)) && decide (z.nsq ≤ 299 / 100 * (299 / 100)) &&
  decide (C.nsq ≤ 8 * 8) && decide (D ≠ 0) && decide (P.l1 + Q.l1 ≤ 10 ^ 4 * |D|) &&
  decide (10 ^ 4 * (((z.cj.mul S).add ⟨-2028 / 1000, 0⟩).l1 + 3 / 10 ^ 15) ≤ 1 / 10 ^ 8 / 2) &&
  decide (|s.re| + 2 / 10 ^ 8 ≤ 157 / 100) &&
  decide ((2028 / 1000) * (2028 / 1000) < 1599 / 1600 * (z.re * z.re - 2 / 10 ^ 8 * |z.re|)
    + 1599 * (z.im * z.im - 2 / 10 ^ 8 * |z.im|))

def check (z : G) : Bool :=
  let s := argG z
  let p := (series (turn s) 24).1
  let q := (series ((turn s).smul (-1)) 24).1
  good z s (sinG p q) (cosG p q)

/-- Outside the closed ellipse with foci `±k` and axes in ratio `40 : 1`. -/
def Outside (k : ℝ) (ζ : ℂ) : Prop :=
  1 < ζ.re ^ 2 / (k ^ 2 * (1600 / 1599)) + ζ.im ^ 2 / (k ^ 2 * (1 / 1599))

theorem sq_ge {x x₀ r : ℝ} (h : |x - x₀| ≤ r) : x₀ * x₀ - 2 * r * |x₀| ≤ x ^ 2 := by
  have h1 : |(x - x₀) * x₀| ≤ r * |x₀| := by rw [abs_mul]; gcongr
  have := neg_abs_le ((x - x₀) * x₀)
  nlinarith [sq_nonneg (x - x₀)]

theorem image_of_check {z : G} (h : check z = true) :
    ∃ ζ, ‖ζ - z.toC‖ ≤ 1 / 10 ^ 8 ∧ Bright 2.028 (-0.132) (0.927 * I) ζ ∧ Outside 2.028 ζ := by
  simp only [check] at h
  set s := argG z with hs
  set p := (series (turn s) 24).1 with hp
  set q := (series ((turn s).smul (-1)) 24).1 with hq
  set S := sinG p q with hSdef
  set C := cosG p q with hCdef
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hsC : s.toC = arg' z.toC := toC_argG z
  have n1 : ‖s.toC‖ ≤ 199 / 100 := by
    have := norm_le_of_nsq (by norm_num) h1; push_cast at this; exact this
  have n2 : ‖z.toC‖ ≤ 299 / 100 := by
    have := norm_le_of_nsq (by norm_num) h2; push_cast at this; exact this
  have n3 : ‖C.toC‖ ≤ 8 := by
    have := norm_le_of_nsq (by norm_num) h3; push_cast at this; exact this
  have ep : ‖exp (s.toC * I) - p.toC‖ ≤ 1 / 10 ^ 15 := by
    rw [← toC_turn]; exact exp_series (by rw [toC_turn, norm_mul, norm_I]; linarith)
  have eq : ‖exp (-s.toC * I) - q.toC‖ ≤ 1 / 10 ^ 15 := by
    have e : ((turn s).smul (-1)).toC = -s.toC * I := by rw [toC_smul, toC_turn]; push_cast; ring
    rw [← e]; exact exp_series (by rw [e, norm_mul, norm_I, norm_neg]; linarith)
  have eS : ‖sin (arg' z.toC) - S.toC‖ ≤ 1 / 10 ^ 15 := by
    have e : sin s.toC - S.toC
        = ((exp (-s.toC * I) - q.toC) - (exp (s.toC * I) - p.toC)) * I / 2 := by
      rw [hSdef, sinG, toC_smul, toC_turn, toC_add, toC_smul, sin]; push_cast; ring
    rw [← hsC, e, norm_div, norm_mul, norm_I]
    have := norm_sub_le (exp (-s.toC * I) - q.toC) (exp (s.toC * I) - p.toC)
    norm_num at this ep eq ⊢; linarith
  have eC : ‖cos (arg' z.toC) - C.toC‖ ≤ 1 / 10 ^ 15 := by
    have e : cos s.toC - C.toC
        = ((exp (s.toC * I) - p.toC) + (exp (-s.toC * I) - q.toC)) / 2 := by
      rw [hCdef, cosG, toC_smul, toC_add, cos]; push_cast; ring
    rw [← hsC, e, norm_div]
    have := norm_add_le (exp (s.toC * I) - p.toC) (exp (-s.toC * I) - q.toC)
    norm_num at this ep eq ⊢; linarith
  set P := z.cj.mul C with hP
  set Q := S.add (P.smul (132 / 1000)) with hQ
  have hD : normSq P.toC - normSq Q.toC = ((P.nsq - Q.nsq : ℚ) : ℝ) := by
    rw [normSq_toC, normSq_toC]; push_cast; ring
  obtain ⟨ζ, hζ, hH⟩ := newton z.toC S.toC C.toC (1 / 10 ^ 8) (1 / 10 ^ 15) (10 ^ 4)
    (by norm_num) (by norm_num) eS eC (by rw [← hsC]; norm_num at n1 ⊢; linarith)
    (by norm_num at n2 ⊢; linarith) n3 P.toC Q.toC (by rw [hP, toC_mul, toC_cj])
    (by rw [hQ, toC_add, toC_smul]; push_cast; ring) (by rw [hD]; exact_mod_cast h4)
    (by
      rw [hD]
      have h5' : (P.l1 : ℝ) + Q.l1 ≤ 10 ^ 4 * |((P.nsq - Q.nsq : ℚ) : ℝ)| := by exact_mod_cast h5
      linarith [norm_le_l1 P, norm_le_l1 Q])
    (by norm_num)
    (by
      have e : conj z.toC * S.toC - 2028 / 1000 = ((z.cj.mul S).add ⟨-2028 / 1000, 0⟩).toC := by
        rw [toC_add, toC_mul, toC_cj]
        have : (G.toC ⟨-2028 / 1000, 0⟩) = -2028 / 1000 := by
          apply Complex.ext <;> norm_num [toC]
        rw [this]; ring
      rw [e]
      have h6' : (10 : ℝ) ^ 4 * ((((z.cj.mul S).add ⟨-2028 / 1000, 0⟩).l1 : ℝ) + 3 / 10 ^ 15)
          ≤ 1 / 10 ^ 8 / 2 := by
        have q := (Rat.cast_le (K := ℝ)).2 h6
        push_cast at q ⊢; linarith
      have := norm_le_l1 ((z.cj.mul S).add ⟨-2028 / 1000, 0⟩)
      refine le_trans ?_ h6'
      gcongr
      · norm_num)
  have hre : |ζ.re - z.re| ≤ 1 / 10 ^ 8 := by
    simpa [toC] using (abs_re_le_norm (ζ - z.toC)).trans hζ
  have him : |ζ.im - z.im| ≤ 1 / 10 ^ 8 := by
    simpa [toC] using (abs_im_le_norm (ζ - z.toC)).trans hζ
  refine ⟨ζ, hζ, ⟨arg' ζ, ?_, ?_, ?_⟩, ?_⟩
  · have a1 : |(arg' ζ - arg' z.toC).re| ≤ 2 / 10 ^ 8 :=
      ((abs_re_le_norm _).trans (norm_arg'_sub_le _ _)).trans (by linarith)
    have a2 : (arg' z.toC).re = (s.re : ℝ) := by rw [← hsC]; rfl
    have a3 : |(s.re : ℝ)| + 2 / 10 ^ 8 ≤ 157 / 100 := by
        have q := (Rat.cast_le (K := ℝ)).2 h7
        push_cast at q ⊢; linarith
    have a4 := Real.pi_gt_d4
    rw [sub_re, a2] at a1
    have a5 := abs_add_le ((arg' ζ).re - (s.re : ℝ)) (s.re : ℝ)
    rw [sub_add_cancel] at a5
    norm_num at a4; linarith
  · have h0 : conj ζ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hH; norm_num at hH
    rw [eq_div_iff h0, mul_comm, hH]; norm_num
  · simp only [arg']; push_cast; ring
  · have b1 := sq_ge hre
    have b2 := sq_ge him
    have b3 : ((2028 : ℝ) / 1000) * (2028 / 1000)
        < 1599 / 1600 * ((z.re : ℝ) * z.re - 2 / 10 ^ 8 * |(z.re : ℝ)|)
          + 1599 * ((z.im : ℝ) * z.im - 2 / 10 ^ 8 * |(z.im : ℝ)|) := by
        have q := (Rat.cast_lt (K := ℝ)).2 h8
        push_cast at q ⊢; linarith
    have b4 : ((2028 : ℝ) / 1000) * (2028 / 1000) < 1599 / 1600 * ζ.re ^ 2 + 1599 * ζ.im ^ 2 := by
      norm_num at b1 b2 b3 ⊢; linarith
    have b5 : ζ.re ^ 2 / ((2.028 : ℝ) ^ 2 * (1600 / 1599)) + ζ.im ^ 2 / (2.028 ^ 2 * (1 / 1599))
        = (1599 / 1600 * ζ.re ^ 2 + 1599 * ζ.im ^ 2) / (2.028 ^ 2) := by field_simp
    rw [Outside, b5, lt_div_iff₀ (by norm_num)]
    norm_num at b4 ⊢; linarith

/-! ### The ten images -/

def centers : List G :=
  [⟨0 / 10 ^ 20, 206767356948619117632 / 10 ^ 20⟩,
   ⟨-134870524811463748757 / 10 ^ 20, -4440494587796384462 / 10 ^ 20⟩,
   ⟨134870524811463748757 / 10 ^ 20, -4440494587796384462 / 10 ^ 20⟩,
   ⟨125651489845290522541 / 10 ^ 20, -14723120880016698918 / 10 ^ 20⟩,
   ⟨-125651489845290522541 / 10 ^ 20, -14723120880016698918 / 10 ^ 20⟩,
   ⟨111107575810654964334 / 10 ^ 20, -29826549481550889985 / 10 ^ 20⟩,
   ⟨-111107575810654964334 / 10 ^ 20, -29826549481550889985 / 10 ^ 20⟩,
   ⟨30675033253136718327 / 10 ^ 20, -78192978695372494675 / 10 ^ 20⟩,
   ⟨-30675033253136718327 / 10 ^ 20, -78192978695372494675 / 10 ^ 20⟩,
   ⟨0 / 10 ^ 20, -81923001589012819714 / 10 ^ 20⟩]

theorem centers_check : ∀ z ∈ centers, check z = true := by decide +kernel

theorem centers_apart : centers.Pairwise fun a b =>
    2 / 10 ^ 8 < |a.re - b.re| ∨ 2 / 10 ^ 8 < |a.im - b.im| := by decide +kernel

/-- Ten solutions of the lens equation with shear, all outside the galaxy. -/
theorem ten_bright_images : ∃ F : Finset ℂ, F.card = 10 ∧
    ∀ ζ ∈ F, Bright 2.028 (-0.132) (0.927 * I) ζ ∧ Outside 2.028 ζ := by
  have hall : ∀ i : Fin centers.length, ∃ ζ, ‖ζ - (centers.get i).toC‖ ≤ 1 / 10 ^ 8 ∧
      Bright 2.028 (-0.132) (0.927 * I) ζ ∧ Outside 2.028 ζ :=
    fun i => image_of_check (centers_check _ (List.get_mem _ _))
  choose f hf hB using hall
  have far {i j : Fin centers.length} (hij : i < j) : f i ≠ f j := by
    intro e
    have h1 := hf i
    have h2 := hf j
    rw [← e] at h2
    have h3 : ‖(centers.get i).toC - (centers.get j).toC‖ ≤ 2 / 10 ^ 8 := by
      have := norm_sub_le (f i - (centers.get j).toC) (f i - (centers.get i).toC)
      rw [sub_sub_sub_cancel_left] at this; linarith
    have h4 := (abs_re_le_norm _).trans h3
    have h5 := (abs_im_le_norm _).trans h3
    have h6 := List.pairwise_iff_get.1 centers_apart i j hij
    simp only [sub_re, sub_im, toC] at h4 h5
    rcases h6 with h6 | h6
    · have q := (Rat.cast_lt (K := ℝ)).2 h6
      push_cast at q; linarith
    · have q := (Rat.cast_lt (K := ℝ)).2 h6
      push_cast at q; linarith
  have hinj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (far h)
    · exact h
    · exact absurd e.symm (far h)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; rfl
  · intro ζ hζ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hζ
    exact hB i

/-- The bound of eight in Conjecture 4.1 (ii) fails. -/
theorem not_at_most_eight : ¬ ∀ (k : ℝ) (α ω : ℂ), 0 < k → ‖α‖ < 1 →
    {ζ | Bright k α ω ζ}.encard ≤ 8 := by
  intro h
  obtain ⟨F, hF, hB⟩ := ten_bright_images
  have h1 : (F : Set ℂ) ⊆ {ζ | Bright 2.028 (-0.132) (0.927 * I) ζ} := fun ζ hζ => (hB ζ hζ).1
  have h2 := (Set.encard_le_encard h1).trans
    (h 2.028 (-0.132) (0.927 * I) (by norm_num) (by rw [norm_neg]; norm_num))
  rw [Set.encard_coe_eq_coe_finsetCard, hF] at h2
  exact absurd h2 (by decide)

end LensShearTen

#print axioms LensShearTen.ten_bright_images
#print axioms LensShearTen.not_at_most_eight
