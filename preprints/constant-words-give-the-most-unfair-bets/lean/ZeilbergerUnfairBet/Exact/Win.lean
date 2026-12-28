import ZeilbergerUnfairBet.Exact.Lip2

/-!
# The expansion of the best classes
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l i : ℕ} {A B : ℕ → Fin q} {c : Fin q}

/-! ### Continuity in all the parameters -/

theorem Lc_lip {k k' f f' : ℝ → ℂ} {C C' F δ δf y : ℝ} (hk : Ker k C) (hk' : Ker k' C') (hf : Dec f F) (hf' : ∃ F', Dec f' F')
    (hd : Dec (fun τ => k' τ - k τ) δ) (hdf : Dec (fun τ => f' τ - f τ) δf) (hy : 0 ≤ y) :
    ‖(Lc fun τ => f' τ * Complex.exp (-(y * k' τ))) - Lc fun τ => f τ * Complex.exp (-(y * k τ))‖ ≤ 4 * (δf + F * (y * (4 * δ))) := by
  obtain ⟨F', hf'⟩ := hf'
  have e1 := hk'.dec_exp hf' hy
  have e2 := hk.dec_exp hf hy
  rw [← Lc_sub e1 e2]
  have h1 := hk'.dec_exp hdf hy
  have h2 := hf.mul (g := fun τ => Complex.exp (-(y * k' τ)) - Complex.exp (-(y * k τ))) ((hk'.exp_cont y).sub (hk.exp_cont y)) (M := y * (4 * δ))
    fun τ => (exp_sub_exp (hk'.re_mul hy τ) (hk.re_mul hy τ)).trans (by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy]
      exact mul_le_mul_of_nonneg_left (hd.le4 τ) hy)
  have h3 := (h1.add h2).norm_Lc
  refine le_trans (le_of_eq ?_) h3
  congr 2; funext τ; ring

section
variable {h h' : ℝ}

theorem dm (hh : 0 ≤ h) (hh' : 0 ≤ h') (τ : ℝ) : ‖mm h' τ - mm h τ‖ ≤ 4 * |h' - h| := by
  rw [mm_sub hh hh', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (norm_mul_bd (mm_norm2 hh τ) (mm_norm2 hh' τ)).trans (by norm_num)

theorem dk (hh : 0 ≤ h) (hh' : 0 ≤ h') : Dec (fun τ => k0 h' τ - k0 h τ) (2 * |h' - h|) := by
  have := ((d_k hh).mul (mm_cont hh') (mm_norm2 hh')).smul (-((h' - h : ℝ) : ℂ))
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
  have e : (fun τ => k0 h' τ - k0 h τ) = fun τ => -((h' - h : ℝ) : ℂ) * (k0 h τ * mm h' τ) := funext (k0_sub hh hh')
  rw [e]; exact this.mono (by linarith)

theorem dkk (hh : 0 ≤ h) (hh' : 0 ≤ h') : Dec (fun τ => k0 h' τ * k0 h' τ - k0 h τ * k0 h τ) (16 * |h' - h|) := by
  have := (dk hh hh').mul (g := fun τ => k0 h' τ + k0 h τ) ((d_k hh').cont.add (d_k hh).cont) (M := 8) fun τ =>
    (norm_add_bd ((d_k hh').le4 τ) ((d_k hh).le4 τ)).trans (by norm_num)
  have e : (fun τ => k0 h' τ * k0 h' τ - k0 h τ * k0 h τ) = fun τ => (k0 h' τ - k0 h τ) * (k0 h' τ + k0 h τ) := by funext τ; ring
  rw [e]; exact this.mono (by linarith)

theorem dkm (hh : 0 ≤ h) (hh' : 0 ≤ h') : Dec (fun τ => k0 h' τ * mm h' τ - k0 h τ * mm h τ) (8 * |h' - h|) := by
  have h1 := (dk hh hh').mul (mm_cont hh') (mm_norm2 hh')
  have h2 := (d_k hh).mul (g := fun τ => mm h' τ - mm h τ) ((mm_cont hh').sub (mm_cont hh)) (dm hh hh')
  have e : (fun τ => k0 h' τ * mm h' τ - k0 h τ * mm h τ) = fun τ => (k0 h' τ - k0 h τ) * mm h' τ + k0 h τ * (mm h' τ - mm h τ) := by
    funext τ; ring
  rw [e]; exact (h1.add h2).mono (by linarith)

theorem dkkm (hh : 0 ≤ h) (hh' : 0 ≤ h') : Dec (fun τ => k0 h' τ * k0 h' τ * mm h' τ - k0 h τ * k0 h τ * mm h τ) (48 * |h' - h|) := by
  have h1 := (dkk hh hh').mul (mm_cont hh') (mm_norm2 hh')
  have h2 := (d_kk hh).mul (g := fun τ => mm h' τ - mm h τ) ((mm_cont hh').sub (mm_cont hh)) (dm hh hh')
  have e : (fun τ => k0 h' τ * k0 h' τ * mm h' τ - k0 h τ * k0 h τ * mm h τ) =
      fun τ => (k0 h' τ * k0 h' τ - k0 h τ * k0 h τ) * mm h' τ + k0 h τ * k0 h τ * (mm h' τ - mm h τ) := by funext τ; ring
  rw [e]; exact (h1.add h2).mono (by linarith)

/-- The common shape of the four bounds. -/
theorem joint {f : ℝ → ℝ → ℂ} {F : ℝ} (hF8 : F ≤ 8) (hf : ∀ h, 0 ≤ h → Dec (f h) F)
    (hd : ∀ h h', 0 ≤ h → 0 ≤ h' → Dec (fun τ => f h' τ - f h τ) (48 * |h' - h|)) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    {y y' M : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (hM : 1 ≤ M) (hyM : y' ≤ M) :
    ‖(Lc fun τ => f h' τ * Complex.exp (-(y' * k0 h' τ))) - Lc fun τ => f h τ * Complex.exp (-(y * k0 h τ))‖ ≤
      1000 * M * (|h' - h| + |y' - y|) := by
  have hF0 := (hf h hh).nonneg
  have h1 := Lc_lip (k0_ker hh) (k0_ker hh') (hf h hh) ⟨F, hf h' hh'⟩ (dk hh hh') (hd h h' hh hh') hy'
  have h2 := Lc_exp_lip (k0_ker hh) (hf h hh) hy hy'
  have a := abs_nonneg (h' - h)
  have b := abs_nonneg (y' - y)
  have h3 := norm_add_bd h1 h2
  rw [sub_add_sub_cancel] at h3
  refine h3.trans ?_
  have c1 : F * (y' * (4 * (2 * |h' - h|))) ≤ 8 * (M * (4 * (2 * |h' - h|))) := by gcongr
  have c2 : 16 * 1 * F * |y' - y| ≤ 16 * 1 * 8 * |y' - y| := by gcongr
  have c3 : |h' - h| ≤ M * |h' - h| := le_mul_of_one_le_left a hM
  have c4 : |y' - y| ≤ M * |y' - y| := le_mul_of_one_le_left b hM
  nlinarith

theorem joint4 (hh : 0 ≤ h) (hh' : 0 ≤ h') {y y' M : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (hM : 1 ≤ M) (hyM : y' ≤ M) :
    ‖L1 h' y' - L1 h y‖ ≤ 1000 * M * (|h' - h| + |y' - y|) ∧ ‖L2 h' y' - L2 h y‖ ≤ 1000 * M * (|h' - h| + |y' - y|) ∧
    ‖R1 h' y' - R1 h y‖ ≤ 1000 * M * (|h' - h| + |y' - y|) ∧ ‖R2 h' y' - R2 h y‖ ≤ 1000 * M * (|h' - h| + |y' - y|) :=
  ⟨joint (f := k0) (F := 1) (by norm_num) (fun _ => d_k) (fun _ _ a b => (dk a b).mono (by gcongr; norm_num)) hh hh' hy hy' hM hyM,
    joint (f := fun h τ => k0 h τ * k0 h τ) (F := 4) (by norm_num) (fun _ => d_kk) (fun _ _ a b => (dkk a b).mono (by gcongr; norm_num)) hh hh' hy hy' hM hyM,
    joint (f := fun h τ => k0 h τ * mm h τ) (F := 2) (by norm_num) (fun _ => d_km) (fun _ _ a b => (dkm a b).mono (by gcongr; norm_num)) hh hh' hy hy' hM hyM,
    joint (f := fun h τ => k0 h τ * k0 h τ * mm h τ) (F := 8) le_rfl (fun _ => d_kkm) (fun _ _ a b => dkkm a b) hh hh' hy hy' hM hyM⟩

theorem bd4 (hh : 0 ≤ h) {y : ℝ} (hy : 0 ≤ y) : ‖L1 h y‖ ≤ 32 ∧ ‖L2 h y‖ ≤ 32 ∧ ‖R1 h y‖ ≤ 32 ∧ ‖R2 h y‖ ≤ 32 :=
  ⟨((k0_ker hh).dec_exp (d_k hh) hy).norm_Lc.trans (by norm_num), ((k0_ker hh).dec_exp (d_kk hh) hy).norm_Lc.trans (by norm_num),
    ((k0_ker hh).dec_exp (d_km hh) hy).norm_Lc.trans (by norm_num), ((k0_ker hh).dec_exp (d_kkm hh) hy).norm_Lc.trans (by norm_num)⟩

end

/-! ### The second term of a best class -/

/-- The second term: `E` and `σ` depend on the class, `D` is the derivative of `G`. -/
noncomputable def V (E σ D m h y : ℝ) : ℂ :=
  (m * E + σ) * (L1 h y - y * L2 h y) - E * D * (R1 h y - y * R2 h y) - E * L1 h y + E * y / 2 * L2 h y

theorem V_lip {E σ D D' m h h' y y' M : ℝ} (hE : 0 ≤ E) (hE2 : E ≤ 2) (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hD : 0 ≤ D) (hD2 : D ≤ 2) (hD' : 0 ≤ D') (hD2' : D' ≤ 2)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hh' : 0 ≤ h') (hy : 0 ≤ y) (hy' : 0 ≤ y') (hM : 1 ≤ M) (hyM : y' ≤ M) :
    ‖V E σ D' m h' y' - V E σ D m h y‖ ≤ 10 ^ 5 * M ^ 2 * (m + 1) * (|h' - h| + |y' - y| + |D' - D|) := by
  obtain ⟨a1, a2, a3, a4⟩ := joint4 hh hh' hy hy' hM hyM
  obtain ⟨b1, b2, b3, b4⟩ := bd4 hh hy
  set t := |h' - h| + |y' - y| with ht
  have ht0 : 0 ≤ t := by positivity
  have hyt : ‖(y' - y : ℂ)‖ ≤ t := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ht]; linarith [abs_nonneg (h' - h)]
  have hDt : ‖(D' - D : ℂ)‖ ≤ |D' - D| := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have nr : ∀ {r R : ℝ}, 0 ≤ r → r ≤ R → ‖(r:ℂ)‖ ≤ R := fun h1 h2 => by rw [Complex.norm_real, Real.norm_of_nonneg h1]; exact h2
  have ny := nr hy' hyM
  have nE := nr hE hE2
  have nD := nr hD hD2
  have nD' := nr hD' hD2'
  have nm : ‖(m * E + σ : ℂ)‖ ≤ 2 * (m + 1) := (norm_add_bd (norm_mul_bd (nr hm le_rfl) nE) (nr hσ hσ2)).trans (by linarith)
  have p1 : ‖(L1 h' y' - y' * L2 h' y') - (L1 h y - y * L2 h y)‖ ≤ 1000 * M * t + (M * (1000 * M * t) + t * 32) := by
    have e : (L1 h' y' - y' * L2 h' y') - (L1 h y - y * L2 h y) = (L1 h' y' - L1 h y) - (y' * (L2 h' y' - L2 h y) + (y' - y) * L2 h y) := by ring
    rw [e]; exact norm_sub_bd a1 (norm_add_bd (norm_mul_bd ny a2) (norm_mul_bd hyt b2))
  have p2 : ‖(R1 h' y' - y' * R2 h' y') - (R1 h y - y * R2 h y)‖ ≤ 1000 * M * t + (M * (1000 * M * t) + t * 32) := by
    have e : (R1 h' y' - y' * R2 h' y') - (R1 h y - y * R2 h y) = (R1 h' y' - R1 h y) - (y' * (R2 h' y' - R2 h y) + (y' - y) * R2 h y) := by ring
    rw [e]; exact norm_sub_bd a3 (norm_add_bd (norm_mul_bd ny a4) (norm_mul_bd hyt b4))
  have p3 : ‖R1 h' y' - y' * R2 h' y'‖ ≤ 32 + M * 32 := by
    obtain ⟨-, -, c3, c4⟩ := bd4 hh' hy'
    exact norm_sub_bd c3 (norm_mul_bd ny c4)
  have p4 : ‖y' * L2 h' y' - y * L2 h y‖ ≤ M * (1000 * M * t) + t * 32 := by
    have e : y' * L2 h' y' - y * L2 h y = y' * (L2 h' y' - L2 h y) + (y' - y) * L2 h y := by ring
    rw [e]; exact norm_add_bd (norm_mul_bd ny a2) (norm_mul_bd hyt b2)
  have half : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have e : V E σ D' m h' y' - V E σ D m h y = (m * E + σ) * ((L1 h' y' - y' * L2 h' y') - (L1 h y - y * L2 h y)) -
      E * ((D' - D) * (R1 h' y' - y' * R2 h' y') + D * ((R1 h' y' - y' * R2 h' y') - (R1 h y - y * R2 h y))) -
      E * (L1 h' y' - L1 h y) + E * (1 / 2 * (y' * L2 h' y' - y * L2 h y)) := by rw [V, V]; ring
  rw [e]
  refine (norm_add_bd (norm_sub_bd (norm_sub_bd (norm_mul_bd nm p1) (norm_mul_bd nE (norm_add_bd (norm_mul_bd hDt p3) (norm_mul_bd nD p2))))
    (norm_mul_bd nE a1)) (norm_mul_bd nE (norm_mul_bd half p4))).trans ?_
  set d := |D' - D|
  have hd0 : 0 ≤ d := abs_nonneg _
  have m1 : M ≤ M ^ 2 := by nlinarith
  have m2 : 1 ≤ M ^ 2 := by nlinarith
  have s1 : 1000 * M * t + (M * (1000 * M * t) + t * 32) ≤ 2100 * (M ^ 2 * t) := by
    have : M * t ≤ M ^ 2 * t := by gcongr
    have : 1 * t ≤ M ^ 2 * t := by gcongr
    linarith
  have s2 : 1000 * M * t ≤ 1000 * (M ^ 2 * t) := by rw [mul_assoc]; gcongr
  have s3 : M * (1000 * M * t) + t * 32 ≤ 2100 * (M ^ 2 * t) := by have : 0 ≤ 1000 * M * t := by positivity
                                                                   linarith
  have s4 : d * (32 + M * 32) ≤ 64 * (M ^ 2 * d) := by nlinarith
  have z1 : 0 ≤ M ^ 2 * t := by positivity
  have z2 : 0 ≤ M ^ 2 * d := by positivity
  have g1 : 2 * (m + 1) * (1000 * M * t + (M * (1000 * M * t) + t * 32)) ≤ 2 * (m + 1) * (2100 * (M ^ 2 * t)) := by gcongr
  have g2 : M ^ 2 * t ≤ (m + 1) * (M ^ 2 * t) := le_mul_of_one_le_left z1 (by linarith)
  have g3 : M ^ 2 * d ≤ (m + 1) * (M ^ 2 * d) := le_mul_of_one_le_left z2 (by linarith)
  have g4 : 10 ^ 5 * M ^ 2 * (m + 1) * (t + d) = 10 ^ 5 * ((m + 1) * (M ^ 2 * t)) + 10 ^ 5 * ((m + 1) * (M ^ 2 * d)) := by ring
  rw [g4]
  linarith

/-- `B` is constant and `A` is a best word of the class `i`. -/
def Wn (l i : ℕ) (A : ℕ → Fin q) (c : Fin q) : Prop := Cls l i A c ∧ A (l - 1) ≠ c

/-- `Σ s q ^ (-s)` for `0 < s < l`. -/
noncomputable def Dl (q l : ℕ) : ℝ := ∑ s ∈ Finset.range l, (s:ℝ) * ((q:ℝ)⁻¹) ^ s

/-- `Σ s q ^ (-s)` for `s ≤ i`. -/
noncomputable def sg1 (q i : ℕ) : ℝ := Dl q (i + 1)

theorem Wn.values (hq : 2 ≤ q) (h : Wn l i A c) (hB : ∀ i < l, B i = c) (hl : 2 * i < l) :
    vv l B B = Gl q l ∧ vv l B A = Gl q l - (En q i - 1) ∧ vv l A B = 0 ∧ vv l A A = 0 ∧
    dd l B B = Dl q l ∧ dd l B A = Dl q l - sg1 q i ∧ dd l A B = 0 ∧ dd l A A = 0 := by
  classical
  obtain ⟨v1, v2, -, -⟩ := h.1.values hq hB hl
  have nAB : ∀ s, 0 < s → s < l → ¬ Shift l A B s := fun s s0 hs h1 => by
    have := h1 (l - 1 - s) (by omega)
    rw [hB _ (by omega), Nat.sub_add_cancel (by omega)] at this
    exact h.2 this
  have nAA : ∀ s, 0 < s → s < l → ¬ Shift l A A s := fun s s0 hs h1 => nAB s s0 hs ((h.1.AA_AB hB hl s0 hs).1 h1)
  have z : ∀ u v : ℕ → Fin q, (∀ s, 0 < s → s < l → ¬ Shift l u v s) → ∀ f : ℕ → ℝ, (∑ s ∈ Finset.range l, if 0 < s ∧ Shift l u v s then f s else 0) = 0 :=
    fun u v h f => Finset.sum_eq_zero fun s hs => if_neg fun h1 => h s h1.1 (Finset.mem_range.1 hs) h1.2
  refine ⟨v1, v2, by rw [vv]; exact z _ _ nAB _, by rw [vv]; exact z _ _ nAA _, ?_, ?_, by rw [dd_eq, z _ _ nAB]; simp, by rw [dd_eq, z _ _ nAA]; simp⟩
  · rw [dd_eq]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · simp
    · rw [if_pos ⟨h0, fun i hi => by rw [hB _ hi, hB _ (by omega)]⟩]
  · rw [dd_eq, ← Complex.ofReal_sub]
    congr 1
    have h0 := Finset.sum_filter_add_sum_filter_not (Finset.range l) (fun s => i < s) fun s => (s:ℝ) * ((q:ℝ)⁻¹) ^ s
    have h1 : (∑ s ∈ Finset.range l, if 0 < s ∧ Shift l B A s then (s:ℝ) * ((q:ℝ)⁻¹) ^ s else 0) =
        ∑ s ∈ (Finset.range l).filter (fun s => i < s), (s:ℝ) * ((q:ℝ)⁻¹) ^ s := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s hs => ?_
      have := h.1.BA hB (Finset.mem_range.1 hs)
      by_cases h1 : i < s
      · rw [if_pos ⟨by omega, this.2 h1⟩, if_pos h1]
      · rw [if_neg fun h2 => h1 (this.1 h2.2), if_neg h1]
    have h2 : sg1 q i = ∑ s ∈ (Finset.range l).filter (fun s => ¬ i < s), (s:ℝ) * ((q:ℝ)⁻¹) ^ s := by
      rw [sg1, Dl]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [h1, h2, Dl, ← h0]; ring

theorem Wn.kk (hq : 2 ≤ q) (h : Wn l i A c) (hB : ∀ i < l, B i = c) (hl : 2 * i < l) :
    gW l A B = Gl q l ∧ tW l A B = (1 + Gl q l) ^ 2 ∧ eW l A B = En q i ∧ (∀ τ, LittExact.kk l A B τ = En q i * k0 (Gl q l) τ) ∧
    ∀ τ, rk l A B τ = (l * En q i + sg1 q i) * k0 (Gl q l) τ - En q i * Dl q l * (k0 (Gl q l) τ * mm (Gl q l) τ) := by
  obtain ⟨v1, v2, v3, v4, d1, d2, d3, d4⟩ := h.values hq hB hl
  have hh := vv_nonneg l B B
  rw [v1] at hh
  have e1 : eW l A B = En q i := by rw [eW, v1, v2, v3, v4]; ring
  have kk1 : ∀ τ, LittExact.kk l A B τ = En q i * k0 (Gl q l) τ := fun τ => by
    rw [LittExact.kk, Hv, e1, v1, v3, v4, k0, mm, ← mul_inv, div_eq_mul_inv]; simp
  refine ⟨by rw [gW, v1, v4]; ring, by rw [tW, v1, v3, v4]; ring, e1, kk1, fun τ => ?_⟩
  have n1 : hp τ ≠ 0 := norm_pos_iff.1 (hp_pos τ)
  have n2 := beta_ne hh τ
  rw [rk, kk1, dE, dH, Hv, e1, v1, v3, v4, d1, d2, d3, d4, k0, mm]
  simp only [Complex.ofReal_zero, add_zero, mul_zero, sub_zero, zero_mul, zero_add]
  field_simp
  ring

theorem Wn.S2 (hq : 2 ≤ q) (h : Wn l i A c) (hB : ∀ i < l, B i = c) (hl : 2 * i < l) {x : ℝ} (hx : 0 ≤ x) :
    LittExact.S2 l A B x = V (En q i) (sg1 q i) (Dl q l) l (Gl q l) (x * En q i) := by
  obtain ⟨-, -, -, k1, r1⟩ := h.kk hq hB hl
  have hh := vv_nonneg l B B
  rw [(h.values hq hB hl).1] at hh
  have hE := En_one_le hq i
  have hy : 0 ≤ x * En q i := mul_nonneg hx (by linarith)
  set H := Gl q l
  set y := x * En q i with hyd
  have kr := k0_ker hh
  have a1 := kr.dec_exp (d_k hh) hy
  have a2 := kr.dec_exp (d_kk hh) hy
  have a3 := kr.dec_exp (d_km hh) hy
  have a4 := kr.dec_exp (d_kkm hh) hy
  set E : ℂ := (En q i : ℂ)
  have e : (fun τ => T1 l A B x τ * Complex.exp (-(x * LittExact.kk l A B τ))) = fun τ =>
      ((l * E + sg1 q i - E) * (k0 H τ * Complex.exp (-(y * k0 H τ))) - ((l * E + sg1 q i) * y - E * y / 2) * (k0 H τ * k0 H τ * Complex.exp (-(y * k0 H τ)))) -
        (E * Dl q l * (k0 H τ * mm H τ * Complex.exp (-(y * k0 H τ))) - E * Dl q l * y * (k0 H τ * k0 H τ * mm H τ * Complex.exp (-(y * k0 H τ)))) := by
    funext τ
    have hy' : (x:ℂ) * E = y := by rw [hyd]; push_cast; rfl
    have hx' : (x:ℂ) * (E * k0 H τ) = y * k0 H τ := by rw [← mul_assoc, hy']
    rw [T1, k1, r1, hx']
    generalize Complex.exp (-(y * k0 H τ)) = z
    have hx2 : (x:ℂ) / 2 * (E * k0 H τ * (E * k0 H τ)) = y / 2 * E * (k0 H τ * k0 H τ) := by rw [← hy']; ring
    rw [hx2]
    generalize k0 H τ = k
    generalize mm H τ = m
    ring
  rw [LittExact.S2, e, Lc_sub ((a1.smul _).sub (a2.smul _)) ((a3.smul _).sub (a4.smul _)), Lc_sub (a1.smul _) (a2.smul _), Lc_sub (a3.smul _) (a4.smul _),
    Lc_smul, Lc_smul, Lc_smul, Lc_smul, V]
  rw [show (Lc fun τ => k0 H τ * Complex.exp (-(y * k0 H τ))) = L1 H y from rfl,
    show (Lc fun τ => k0 H τ * k0 H τ * Complex.exp (-(y * k0 H τ))) = L2 H y from rfl,
    show (Lc fun τ => k0 H τ * mm H τ * Complex.exp (-(y * k0 H τ))) = R1 H y from rfl,
    show (Lc fun τ => k0 H τ * k0 H τ * mm H τ * Complex.exp (-(y * k0 H τ))) = R2 H y from rfl, Complex.ofReal_natCast, show ((En q i : ℝ) : ℂ) = E from rfl]
  generalize L1 H y = z1
  generalize L2 H y = z2
  generalize R1 H y = z3
  generalize R2 H y = z4
  clear_value E y H
  clear k1 r1 e a1 a2 a3 a4
  ring

end LittExact
