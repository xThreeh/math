import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.SeparatedMap

/-!
# Following a level line

`F` is holomorphic on an open set `S` and `F' ≠ 0` on the level line `Im F = m`. The line is
followed in the direction in which `Re F` grows.
-/

open Complex Set Filter Topology

namespace LensShearBound

/-- From `z` one reaches `w` after a time `T`, with `F` moving to the right at unit speed. -/
def Reach (S : Set ℂ) (F : ℂ → ℂ) (z : ℂ) (T : ℝ) (w : ℂ) : Prop :=
  0 ≤ T ∧ ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 T) ∧ γ 0 = z ∧ γ T = w ∧
    ∀ t ∈ Icc 0 T, γ t ∈ S ∧ F (γ t) = F z + t

variable {S : Set ℂ} {F F1 : ℂ → ℂ} {m : ℝ}

theorem Reach.F_eq {z w : ℂ} {T : ℝ} (h : Reach S F z T w) : F w = F z + T := by
  obtain ⟨h0, γ, -, -, rfl, h1⟩ := h
  exact (h1 T ⟨h0, le_rfl⟩).2

theorem Reach.mem_right {z w : ℂ} {T : ℝ} (h : Reach S F z T w) : w ∈ S := by
  obtain ⟨h0, γ, -, -, rfl, h1⟩ := h
  exact (h1 T ⟨h0, le_rfl⟩).1

theorem Reach.mem_left {z w : ℂ} {T : ℝ} (h : Reach S F z T w) : z ∈ S := by
  obtain ⟨h0, γ, -, rfl, -, h1⟩ := h
  exact (h1 0 ⟨le_rfl, h0⟩).1

theorem Reach.eq_of_zero {z w : ℂ} (h : Reach S F z 0 w) : z = w := by
  obtain ⟨-, γ, -, rfl, rfl, -⟩ := h; rfl

theorem Reach.im_eq {z w : ℂ} {T : ℝ} (h : Reach S F z T w) : (F w).im = (F z).im := by
  rw [h.F_eq]; simp

theorem Reach.refl {z : ℂ} (hz : z ∈ S) : Reach S F z 0 z :=
  ⟨le_rfl, fun _ => z, continuousOn_const, rfl, rfl, fun t ht => ⟨hz, by
    have : t = 0 := le_antisymm ht.2 ht.1
    simp [this]⟩⟩

theorem Reach.trans {z w v : ℂ} {T T' : ℝ} (h : Reach S F z T w) (h' : Reach S F w T' v) :
    Reach S F z (T + T') v := by
  have hF := h.F_eq
  obtain ⟨h0, γ, hc, hz, hw, h1⟩ := h
  obtain ⟨h0', γ', hc', hw', hv, h1'⟩ := h'
  refine ⟨by linarith, fun t => γ (min t T) + γ' (max (t - T) 0) - w, ?_, ?_, ?_, ?_⟩
  · refine ((hc.comp (by fun_prop) ?_).add (hc'.comp (by fun_prop) ?_)).sub continuousOn_const
    · intro t ht; exact ⟨le_min ht.1 h0, min_le_right _ _⟩
    · intro t ht; exact ⟨le_max_right _ _, max_le (by linarith [ht.2]) h0'⟩
  · simp only [min_eq_left h0, hz, zero_sub, max_eq_right (neg_nonpos.2 h0), hw']; ring
  · simp only [min_eq_right (by linarith : T ≤ T + T'), hw, add_sub_cancel_left, max_eq_left h0', hv]
  · intro t ht
    rcases le_total t T with h2 | h2
    · simp only [min_eq_left h2, max_eq_right (sub_nonpos.2 h2), hw', add_sub_cancel_right]
      exact h1 t ⟨ht.1, h2⟩
    · simp only [min_eq_right h2, max_eq_left (sub_nonneg.2 h2), hw, add_sub_cancel_left]
      have := h1' (t - T) ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨this.1, this.2.trans ?_⟩
      rw [hF]; push_cast; ring

theorem Reach.split {z w : ℂ} {T t : ℝ} (h : Reach S F z T w) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∃ v, Reach S F z t v ∧ Reach S F v (T - t) w := by
  obtain ⟨h0, γ, hc, hz, hw, h1⟩ := h
  refine ⟨γ t, ⟨ht0, γ, hc.mono (Icc_subset_Icc_right htT), hz, rfl, fun s hs =>
    h1 s ⟨hs.1, hs.2.trans htT⟩⟩, by linarith, fun s => γ (s + t), ?_, by simp, by simp [hw], ?_⟩
  · refine hc.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    have h2 := h1 (s + t) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨h2.1, ?_⟩
    simp only [h2.2, (h1 t ⟨ht0, htT⟩).2]; push_cast; ring

section
variable (hF : ∀ u ∈ S, HasStrictDerivAt F (F1 u) u)
  (hreg : ∀ u ∈ S, (F u).im = m → F1 u ≠ 0)
include hF hreg

/-- Two lifts that agree at one time agree at all times. -/
theorem lift_unique {γ γ' : ℝ → ℂ} {T t : ℝ} (hc : ContinuousOn γ (Icc 0 T))
    (hc' : ContinuousOn γ' (Icc 0 T)) (h : ∀ s ∈ Icc 0 T, γ s ∈ S ∧ (F (γ s)).im = m)
    (h' : ∀ s ∈ Icc 0 T, γ' s ∈ S) (he : ∀ s ∈ Icc 0 T, F (γ s) = F (γ' s))
    (ht : t ∈ Icc 0 T) (hE : γ t = γ' t) : ∀ s ∈ Icc 0 T, γ s = γ' s := by
  let V := {u : ℂ // u ∈ S ∧ F1 u ≠ 0}
  let f : V → ℂ := fun u => F u.1
  have hinj : IsLocallyInjective f := by
    rw [isLocallyInjective_iff_nhds]
    intro x
    have h1 := (hF x.1 x.2.1).eventually_left_inverse x.2.2
    refine ⟨Subtype.val ⁻¹' _, continuous_subtypeVal.continuousAt.preimage_mem_nhds h1, ?_⟩
    intro a ha b hb hab
    have ha' : (hF x.1 x.2.1).localInverse F _ _ x.2.2 (F a.1) = a.1 := ha
    have hb' : (hF x.1 x.2.1).localInverse F _ _ x.2.2 (F b.1) = b.1 := hb
    apply Subtype.ext
    rw [← ha', ← hb']
    exact congrArg _ hab
  have : PreconnectedSpace (Icc (0 : ℝ) T) := Subtype.preconnectedSpace isPreconnected_Icc
  let g : Icc (0 : ℝ) T → V := fun s => ⟨γ s, (h s s.2).1, hreg _ (h s s.2).1 (h s s.2).2⟩
  let g' : Icc (0 : ℝ) T → V := fun s => ⟨γ' s, h' s s.2, hreg _ (h' s s.2)
    (by rw [← he s s.2]; exact (h s s.2).2)⟩
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
  have hg' : Continuous g' := (continuousOn_iff_continuous_domRestrict.1 hc').subtype_mk _
  have h3 := (T2Space.isSeparatedMap f).eq_of_comp_eq hinj hg hg'
    (funext fun s => he s s.2) ⟨t, ht⟩ (Subtype.ext hE)
  intro s hs
  exact congrArg Subtype.val (congrFun h3 ⟨s, hs⟩)

/-- Going back from a common point. -/
theorem Reach.back {z z' w : ℂ} {T T' : ℝ} (hm : (F z).im = m) (h : Reach S F z T w)
    (h' : Reach S F z' T' w) (hT : T ≤ T') : Reach S F z' (T' - T) z := by
  obtain ⟨v, h1, h2⟩ := h'.split (t := T' - T) (by linarith) (by linarith [h.1])
  rw [show T' - (T' - T) = T by ring] at h2
  have hv : F v = F z := by
    have e1 := h2.F_eq; have e2 := h.F_eq
    rw [e2] at e1; exact (add_right_cancel e1).symm
  suffices v = z by rwa [← this]
  obtain ⟨h0, γ, hc, hz, hw, h3⟩ := h
  obtain ⟨-, γ', hc', hz', hw', h3'⟩ := h2
  rw [← hz, ← hz']
  refine (lift_unique hF hreg hc hc' (fun s hs => ⟨(h3 s hs).1, ?_⟩) (fun s hs => (h3' s hs).1)
    (fun s hs => ?_) ⟨h0, le_rfl⟩ (hw.trans hw'.symm) 0 ⟨le_rfl, h0⟩).symm
  · rw [(h3 s hs).2]; simpa using hm
  · rw [(h3 s hs).2, (h3' s hs).2, hv]

theorem Reach.unique {z w w' : ℂ} {T : ℝ} (hm : (F z).im = m) (h : Reach S F z T w)
    (h' : Reach S F z T w') : w = w' := by
  obtain ⟨h0, γ, hc, hz, hw, h3⟩ := h
  obtain ⟨-, γ', hc', hz', hw', h3'⟩ := h'
  rw [← hw, ← hw']
  refine lift_unique hF hreg hc hc' (fun s hs => ⟨(h3 s hs).1, ?_⟩) (fun s hs => (h3' s hs).1)
    (fun s hs => ?_) (t := 0) ⟨le_rfl, h0⟩ (hz.trans hz'.symm) T ⟨h0, le_rfl⟩
  · rw [(h3 s hs).2]; simpa using hm
  · rw [(h3 s hs).2, (h3' s hs).2]

omit hreg in
/-- Speed of a lift. -/
theorem hasDerivWithinAt_lift {γ : ℝ → ℂ} {s : Set ℝ} {t : ℝ} {c : ℂ} (ht : t ∈ s)
    (hc : ContinuousWithinAt γ s t) (hS : γ t ∈ S) (h1 : F1 (γ t) ≠ 0)
    (h : ∀ x ∈ s, F (γ x) = c + x) : HasDerivWithinAt γ (F1 (γ t))⁻¹ s t := by
  have hd := hF _ hS
  have h2 := (hd.to_localInverse h1).hasDerivAt
  have h3 : HasDerivAt (fun x : ℝ => c + (x : ℂ)) 1 t :=
    ((hasDerivAt_id t).ofReal_comp).const_add c
  have h4 := (HasDerivAt.scomp_of_eq (𝕜' := ℂ) t h2 h3 (h t ht)).hasDerivWithinAt (s := s)
  rw [one_smul] at h4
  refine h4.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hc.eventually (hd.eventually_left_inverse h1), self_mem_nhdsWithin] with x hx hxs
    simp only [Function.comp]
    rw [← h x hxs]; exact hx.symm
  · simp only [Function.comp]
    rw [← h t ht]; exact (hd.eventually_left_inverse h1).self_of_nhds.symm

/-- Near a point of `S` on the line, everything on the line is connected to it. -/
theorem exists_near (hS : IsOpen S) {u : ℂ} (hu : u ∈ S) (hm : (F u).im = m) :
    ∃ U ∈ 𝓝 u, ∃ ε > 0, ∀ z ∈ U, (F z).im = m → |(F z).re - (F u).re| < ε ∧
      ∀ T, 0 ≤ T → (F z).re + T < (F u).re + ε →
        ∃ w, Reach S F z T w ∧ ((F z).re + T = (F u).re → w = u) := by
  have hd := hF u hu
  have h1 := hreg u hu hm
  set G := hd.localInverse F _ _ h1 with hG
  have hGc : ∀ᶠ y in 𝓝 (F u), ContinuousAt G y := by
    obtain ⟨_, s, hs, hL⟩ := (hd.to_localInverse h1).hasStrictFDerivAt.exists_lipschitzOnWith
    filter_upwards [eventually_mem_nhds_iff.2 hs] with y hy
    exact hL.continuousOn.continuousAt hy
  have hr : ∀ᶠ y in 𝓝 (F u), F (G y) = y := hd.eventually_right_inverse h1
  have hGu : G (F u) = u := (hd.eventually_left_inverse h1).self_of_nhds
  have hGS : ∀ᶠ y in 𝓝 (F u), G y ∈ S := by
    refine hGc.self_of_nhds.eventually ?_
    rw [hGu]; exact hS.mem_nhds hu
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hGc.and (hr.and hGS))
  have hcont : ContinuousAt F u := hd.hasDerivAt.continuousAt
  refine ⟨_, (hd.eventually_left_inverse h1).and
    (hcont.eventually (Metric.ball_mem_nhds _ hε)), ε, hε, ?_⟩
  rintro z ⟨hz1, hz2⟩ hzm
  have hdist : ∀ x : ℝ, |(F z).re + x - (F u).re| < ε → dist (F z + x) (F u) < ε := by
    intro x hx
    have : F z + x - F u = (((F z).re + x - (F u).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hzm, hm]
    rwa [dist_eq, this, norm_real]
  have habs : |(F z).re - (F u).re| < ε := by
    have h5 : ‖F z - F u‖ < ε := by simpa [dist_eq] using hz2
    exact (abs_re_le_norm (F z - F u)).trans_lt h5
  refine ⟨habs, fun T hT hTε => ⟨G (F z + T), ⟨hT, fun t => G (F z + t), ?_, ?_, rfl, ?_⟩, ?_⟩⟩
  · intro t ht
    have h6 := (hb (hdist t (abs_lt.2 ⟨by linarith [(abs_lt.1 habs).1, ht.1],
      by linarith [ht.2]⟩))).1
    exact (ContinuousAt.comp (f := fun t : ℝ => F z + (t : ℂ)) h6 (by fun_prop)).continuousWithinAt
  · simpa using hz1
  · intro t ht
    have h6 := (hb (hdist t (abs_lt.2 ⟨by linarith [(abs_lt.1 habs).1, ht.1],
      by linarith [ht.2]⟩))).2
    exact ⟨h6.2, h6.1⟩
  · intro h7
    have : F z + T = F u := by apply Complex.ext <;> simp [hzm, hm, h7]
    simp only [this]; exact hGu

/-- The whole forward path: it lasts forever, or stops at a time where nothing in `S` is
approached. -/
theorem exists_max (hS : IsOpen S) {z : ℂ} (hz : z ∈ S) (hm : (F z).im = m) :
    ∃ e : ℝ → ℂ, (∀ t, 0 ≤ t → Reach S F z t (e t)) ∨
      ∃ T, 0 < T ∧ (∀ t ∈ Ico 0 T, Reach S F z t (e t)) ∧
        ∀ u ∈ S, ¬ MapClusterPt u (𝓝[<] T) e := by
  classical
  let J : Set ℝ := {T | ∃ w, Reach S F z T w}
  let e : ℝ → ℂ := fun T => if h : T ∈ J then h.choose else 0
  have he : ∀ T ∈ J, Reach S F z T (e T) := by
    intro T hT; simp only [e, dite_eq_left hT]; exact hT.choose_spec
  have hJ0 : (0 : ℝ) ∈ J := ⟨z, Reach.refl hz⟩
  have hJd : ∀ T ∈ J, ∀ t, 0 ≤ t → t ≤ T → t ∈ J := by
    rintro T ⟨w, hw⟩ t h0 h1
    obtain ⟨v, hv, -⟩ := hw.split h0 h1
    exact ⟨v, hv⟩
  have hJe : ∀ T ∈ J, ∃ T' ∈ J, T < T' := by
    rintro T ⟨w, hw⟩
    obtain ⟨U, hU, ε, hε, h⟩ := exists_near hF hreg hS hw.mem_right (hw.im_eq.trans hm)
    obtain ⟨v, hv, -⟩ := (h w (mem_of_mem_nhds hU) (hw.im_eq.trans hm)).2 (ε / 2) (by linarith)
      (by linarith)
    exact ⟨T + ε / 2, ⟨v, hw.trans hv⟩, by linarith⟩
  refine ⟨e, ?_⟩
  by_cases hbd : BddAbove J
  · right
    set T := sSup J with hT
    have hlt : ∀ t ∈ J, t < T := by
      intro t ht
      obtain ⟨t', ht', h1⟩ := hJe t ht
      exact h1.trans_le (le_csSup hbd ht')
    have hmem : ∀ t ∈ Ico 0 T, t ∈ J := by
      intro t ht
      obtain ⟨t', ht', h1⟩ := exists_lt_of_lt_csSup ⟨0, hJ0⟩ ht.2
      exact hJd t' ht' t ht.1 h1.le
    refine ⟨T, hlt 0 hJ0, fun t ht => he t (hmem t ht), fun u hu hcl => ?_⟩
    have hFu : F u = F z + T := by
      have h1 : MapClusterPt (F u) (𝓝[<] T) (F ∘ e) :=
        hcl.continuousAt_comp (hF u hu).hasDerivAt.continuousAt
      have h2 : Tendsto (F ∘ e) (𝓝[<] T) (𝓝 (F z + T)) := by
        have h3 : Tendsto (fun t : ℝ => F z + (t : ℂ)) (𝓝[<] T) (𝓝 (F z + T)) :=
          ((by fun_prop : Continuous fun t : ℝ => F z + (t : ℂ)).tendsto T).mono_left
            nhdsWithin_le_nhds
        refine h3.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (hlt 0 hJ0)] with t ht
        exact (he t (hmem t ⟨ht.1.le, ht.2⟩)).F_eq.symm
      have := h1.clusterPt.mono h2
      exact eq_of_nhds_neBot this
    have hmu : (F u).im = m := by rw [hFu]; simpa using hm
    obtain ⟨U, hU, ε, hε, h⟩ := exists_near hF hreg hS hu hmu
    obtain ⟨t, ht1, ht2⟩ := ((mapClusterPt_iff_frequently.1 hcl U hU).and_eventually
      (Ioo_mem_nhdsLT (hlt 0 hJ0))).exists
    have hr := he t (hmem t ⟨ht2.1.le, ht2.2⟩)
    obtain ⟨w, hw, -⟩ := (h (e t) ht1 (hr.im_eq.trans hm)).2 (T - t) (by linarith [ht2.2]) (by
      rw [hr.F_eq, hFu]; simp; linarith)
    have := hlt _ ⟨w, hr.trans hw⟩
    linarith
  · left
    intro t ht
    obtain ⟨t', ht', h1⟩ := not_bddAbove_iff.1 hbd t
    exact he t (hJd t' ht' t ht h1.le)

/-- Points of a finite set `Z` on the line are at most two more than those of `K`, if between two
of `Z` there is one of `K` and there are only two ways out. -/
theorem card_le_add_two {Z K : Finset ℂ} (hZ : ∀ z ∈ Z, z ∈ S ∧ (F z).im = m)
    (hroll : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ T, 0 < T → Reach S F z T z' →
      ∃ κ ∈ K, ∃ t, 0 < t ∧ t < T ∧ Reach S F z t κ)
    (kind : ℂ → Bool) (hkind : ∀ z ∈ Z, ∀ z' ∈ Z, kind z = kind z' →
      ∃ w T T', Reach S F z T w ∧ Reach S F z' T' w) : Z.card ≤ K.card + 2 := by
  classical
  let P : ℂ → ℂ → Prop := fun z κ => ∃ T, 0 < T ∧ Reach S F z T κ
  have hfirst : ∀ z, (∃ κ ∈ K, P z κ) →
      ∃ κ ∈ K, P z κ ∧ ∀ κ' ∈ K, P z κ' → (F κ).re ≤ (F κ').re := by
    rintro z ⟨κ, hκ, h⟩
    obtain ⟨κ', h1, h2⟩ := Finset.exists_min_image (K.filter (P z)) (fun κ => (F κ).re)
      ⟨κ, Finset.mem_filter.2 ⟨hκ, h⟩⟩
    rw [Finset.mem_filter] at h1
    exact ⟨κ', h1.1, h1.2, fun κ'' h3 h4 => h2 κ'' (Finset.mem_filter.2 ⟨h3, h4⟩)⟩
  let f : ℂ → ℂ ⊕ Bool := fun z =>
    if h : ∃ κ ∈ K, P z κ then Sum.inl (hfirst z h).choose else Sum.inr (kind z)
  have hcard : (K.disjSum (Finset.univ : Finset Bool)).card = K.card + 2 := by simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro z _
    by_cases h : ∃ κ ∈ K, P z κ
    · simpa [f, dite_eq_left h] using (hfirst z h).choose_spec.1
    · simp [f, dite_eq_right h]
  -- one direction is enough
  have main : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∀ T, Reach S F z T z' → f z = f z' → False := by
    intro z hz z' hz' hne T hT hf
    have hT0 : 0 < T := hT.1.lt_of_ne (by rintro rfl; exact hne hT.eq_of_zero)
    obtain ⟨κ, hκ, t, ht0, htT, hr⟩ := hroll z hz z' hz' T hT0 hT
    have hz1 : ∃ κ ∈ K, P z κ := ⟨κ, hκ, t, ht0, hr⟩
    by_cases hz2 : ∃ κ ∈ K, P z' κ
    · simp only [f, dite_eq_left hz1, dite_eq_left hz2, Sum.inl.injEq] at hf
      have h1 := (hfirst z hz1).choose_spec.2.2 κ hκ ⟨t, ht0, hr⟩
      obtain ⟨T2, hT2, h2⟩ := (hfirst z' hz2).choose_spec.2.1
      rw [hf, h2.F_eq, hr.F_eq, hT.F_eq] at h1
      simp at h1; linarith
    · simp [f, dite_eq_left hz1, dite_eq_right hz2] at hf
  intro z hz z' hz' hf
  by_contra hne
  obtain ⟨w, T, T', h1, h2⟩ : ∃ w T T', Reach S F z T w ∧ Reach S F z' T' w := by
    by_cases hz1 : ∃ κ ∈ K, P z κ <;> by_cases hz2 : ∃ κ ∈ K, P z' κ
    · have hf' := hf
      simp only [f, dite_eq_left hz1, dite_eq_left hz2, Sum.inl.injEq] at hf'
      obtain ⟨T1, -, h1⟩ := (hfirst z hz1).choose_spec.2.1
      obtain ⟨T2, -, h2⟩ := (hfirst z' hz2).choose_spec.2.1
      exact ⟨_, T1, T2, h1, hf' ▸ h2⟩
    · simp [f, dite_eq_left hz1, dite_eq_right hz2] at hf
    · simp [f, dite_eq_right hz1, dite_eq_left hz2] at hf
    · have hf' := hf
      simp only [f, dite_eq_right hz1, dite_eq_right hz2, Sum.inr.injEq] at hf'
      exact hkind z hz z' hz' hf'
  rcases le_total T T' with h | h
  · exact main z' hz' z hz (Ne.symm hne) _ (h1.back hF hreg (hZ z hz).2 h2 h) hf.symm
  · exact main z hz z' hz' hne _ (h2.back hF hreg (hZ z' hz').2 h1 h) hf

end

end LensShearBound
