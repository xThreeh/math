import ZeilbergerUnfairBet.Exact.Zone
import ZeilbergerUnfairBet.Exact.Cross2
import ZeilbergerUnfairBet.Exact.Tail
import ZeilbergerUnfairBet.Fixed.Full

/-!
# Between two crossings
-/

open Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {α β : ℝ}

/-- All the pairs except the classes of `I` lose by a margin. -/
theorem zone_gen (hq : 2 ≤ q) (hα : 0 < α) {M : ℝ → ℝ} (hM : Top q α β M) (I : Set ℕ)
    (hI : ∀ i, i ∉ I → ∃ η, 0 < η ∧ ∀ x ∈ Icc α β, Jq q (En q i * x) + η ≤ M x)
    (hT : ∃ η, 0 < η ∧ ∀ x ∈ Icc α β, Jq q ((1 + Gq q) * x) + η ≤ M x) : ∃ η, 0 < η ∧ ∀ᶠ l in atTop,
    ∀ A B : ℕ → Fin q, 0 < gW l A B → (∃ c, (∀ i < l, B i = c) ∧ ∃ i ∈ I, Cls l i A c ∨ Cls l i (rv l A) c) ∨
      ∀ x ∈ Icc α β, Ga l A B x + η ≤ M x := by
  obtain ⟨η1, h1, f1⟩ := far_nonconst hq hα hM
  obtain ⟨η2, h2, f2⟩ := hT
  obtain ⟨K, f3⟩ := far_small hq hα β (show 0 < η2 / 2 by positivity)
  obtain ⟨η3, h3, f4⟩ := far_const hq hα hM I hI K
  refine ⟨min η1 (min (η2 / 2) η3), lt_min h1 (lt_min (by positivity) h3), ?_⟩
  have n1 : min η1 (min (η2 / 2) η3) ≤ η1 := min_le_left _ _
  have n2 : min η1 (min (η2 / 2) η3) ≤ η2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have n3 : min η1 (min (η2 / 2) η3) ≤ η3 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [f1, f3, f4] with l f1 f3 f4 A B hg
  by_cases hB : Shift l B B 1
  · have hB : ∀ i < l, B i = B 0 := by
      intro i hi
      have := shift_mul hB i 0 (by omega)
      rwa [one_mul, zero_add] at this
    rcases f4 A B hg (B 0) hB with h | h | h
    · exact Or.inl ⟨B 0, hB, h⟩
    · refine Or.inr fun x hx => ?_
      have a1 := (abs_lt.1 (f3 A B (B 0) hB h x hx)).2
      have a2 := f2 x hx
      rw [Ga]; linarith
    · exact Or.inr fun x hx => by have := h x hx; linarith
  · exact Or.inr fun x hx => by have := f1 A B hg hB x hx; linarith

theorem Jq_cont (hq : 2 ≤ q) (hα : 0 < α) {E : ℝ} (hE : 0 ≤ E) : ContinuousOn (fun x => Jq q (E * x)) (Icc α β) :=
  (Jq_shape hq).1.comp (by fun_prop) fun x hx => mul_nonneg hE (hα.le.trans hx.1)

/-- A strict inequality on an interval has a margin. -/
theorem margin_of {F M : ℝ → ℝ} (hF : ContinuousOn F (Icc α β)) (hM : ContinuousOn M (Icc α β)) (h : ∀ x ∈ Icc α β, F x < M x) :
    ∃ η, 0 < η ∧ ∀ x ∈ Icc α β, F x + η ≤ M x := by
  obtain ⟨m, hm, h1⟩ := pos_min (hM.sub hF) fun x hx => sub_pos.2 (h x hx)
  exact ⟨m, hm, fun x hx => by have := h1 x hx; simp only [Pi.sub_apply] at this; linarith⟩

/-- The largest of the two functions of the classes `j` and `j + 1`. -/
noncomputable def Mj (q j : ℕ) (x : ℝ) : ℝ := max (Jq q (En q j * x)) (Jq q (En q (j + 1) * x))

theorem Mj_facts (hq : 2 ≤ q) (j : ℕ) (hα : xq hq (j + 1) < α) (hβ : j = 0 ∨ β < xq hq (j - 1)) :
    Top q α β (Mj q j) ∧ (∀ i, i ∉ ({j, j + 1} : Set ℕ) → ∃ η, 0 < η ∧ ∀ x ∈ Icc α β, Jq q (En q i * x) + η ≤ Mj q j x) ∧
      ∃ η, 0 < η ∧ ∀ x ∈ Icc α β, Jq q ((1 + Gq q) * x) + η ≤ Mj q j x := by
  have hα0 : 0 < α := (xq_spec hq (j + 1)).1.trans hα
  have hG := Gq_pos hq
  have e0 : ∀ i, 0 < En q i := fun i => lt_of_lt_of_le one_pos (En_one_le hq i)
  have cM : ContinuousOn (Mj q j) (Icc α β) := (Jq_cont hq hα0 (e0 j).le).sup (Jq_cont hq hα0 (e0 (j + 1)).le)
  have low : ∀ i < j, ∀ x ∈ Icc α β, Jq q (En q i * x) < Mj q j x := by
    intro i hi x hx
    have hx0 : 0 < x := hα0.trans_le hx.1
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hβ' : β < xq hq k := by simpa using hβ
    refine lt_of_lt_of_le ((xq_spec hq k).before hq hx0 (hx.2.trans_lt hβ') (by have := e0 i; positivity) ?_) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right ((En_strictMono hq).monotone (by omega)) hx0.le
  have high : ∀ x ∈ Icc α β, ∀ z, En q (j + 2) * x ≤ z → Jq q z < Mj q j x := fun x hx z hz =>
    lt_of_lt_of_le ((xq_spec hq (j + 1)).after hq (hα.trans_le hx.1) hz) (le_max_right _ _)
  have high' : ∀ i, j + 2 ≤ i → ∀ x ∈ Icc α β, Jq q (En q i * x) < Mj q j x := fun i hi x hx =>
    high x hx _ (mul_le_mul_of_nonneg_right ((En_strictMono hq).monotone hi) (hα0.le.trans hx.1))
  have htop : ∀ x ∈ Icc α β, Jq q ((1 + Gq q) * x) < Mj q j x := fun x hx =>
    high x hx _ (mul_le_mul_of_nonneg_right (En_lt_top hq _).le (hα0.le.trans hx.1))
  have hout : ∀ i, i ∉ ({j, j + 1} : Set ℕ) → ∀ x ∈ Icc α β, Jq q (En q i * x) < Mj q j x := by
    intro i hi
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hi
    rcases lt_or_ge i j with h | h
    · exact low i h
    · exact high' i (by omega)
  refine ⟨⟨?_, fun i x hx => ?_, fun x hx => (htop x hx).le⟩, fun i hi => margin_of (Jq_cont hq hα0 (e0 i).le) cM (hout i hi),
    margin_of (Jq_cont hq hα0 (by linarith)) cM htop⟩
  · exact pos_min cM fun x hx => lt_of_lt_of_le ((Jq_shape hq).2.1 _ (mul_pos (e0 j) (hα0.trans_le hx.1))) (le_max_left _ _)
  · by_cases hi : i ∈ ({j, j + 1} : Set ℕ)
    · rcases hi with rfl | hi
      · exact le_max_left _ _
      · rw [mem_singleton_iff] at hi; subst hi; exact le_max_right _ _
    · exact (hout i hi x hx).le

/-! ### Words of length `l` -/

/-- `B = c ⋯ c` and `A`, or its reverse, is a best word of the class `j`: its first `l - j - 1` letters are `c`, the next letter and the last one
are not. -/
def Best (j : ℕ) (A B : Fin l → Fin q) : Prop := ∃ c, (∀ i, B i = c) ∧ (Wn l j (ext0 A) c ∨ Wn l j (ext0 (A ∘ Fin.rev)) c)

theorem ext0_rev (A : Fin l → Fin q) {i : ℕ} (hi : i < l) : ext0 (A ∘ Fin.rev) i = rv l (ext0 A) i := by
  rw [ext0_apply _ hi, rv, ext0_apply _ (by omega)]
  simp only [Function.comp]
  congr 1; ext; simp only [Fin.val_rev]; omega

theorem Cls.congr {i : ℕ} {A A' : ℕ → Fin q} {c : Fin q} (h : ∀ k < l, A k = A' k) (hA : Cls l i A c) : Cls l i A' c :=
  ⟨hA.1, fun k hk => by rw [← h k (by omega)]; exact hA.2.1 k hk, by rw [← h _ (by have := hA.1; omega)]; exact hA.2.2⟩

theorem Wn.ne {j : ℕ} {A B : Fin l → Fin q} {c : Fin q} (h : Wn l j (ext0 A) c) (hB : ∀ i, B i = c) : A ≠ B := by
  rintro rfl
  have hl : l - 1 < l := by have := h.1.1; omega
  exact h.2 (by rw [ext0_apply _ hl, hB])

theorem const_ext {B : Fin l → Fin q} {c : Fin q} (hB : ∀ i, B i = c) : ∀ i < l, ext0 B i = c := fun i hi => by rw [ext0_apply _ hi, hB]

theorem Wn.bias (j : ℕ) (hl : 2 * j < l) {A B A' B' : Fin l → Fin q} {c c' : Fin q} (h : Wn l j (ext0 A) c) (hB : ∀ i, B i = c)
    (h' : Wn l j (ext0 A') c') (hB' : ∀ i, B' i = c') (n : ℕ) : LittThreshold.bias n A B = LittThreshold.bias n A' B' := by
  have key : ∀ {A B : Fin l → Fin q} {c : Fin q}, Wn l j (ext0 A) c → (∀ i, B i = c) → ∀ s, 0 < s → s < l →
      (Shift l (ext0 A) (ext0 A) s ↔ False) ∧ (Shift l (ext0 B) (ext0 B) s ↔ True) ∧ (Shift l (ext0 A) (ext0 B) s ↔ False) ∧
        (Shift l (ext0 B) (ext0 A) s ↔ j < s) := by
    intro A B c h hB s hs hsl
    have hB' := const_ext hB
    have nAB : ¬ Shift l (ext0 A) (ext0 B) s := fun h1 => by
      have := h1 (l - 1 - s) (by omega)
      rw [hB' _ (by omega), Nat.sub_add_cancel (by omega)] at this
      exact h.2 this
    exact ⟨iff_false_intro fun h1 => nAB ((h.1.AA_AB hB' hl hs hsl).1 h1), iff_true_intro fun i hi => by rw [hB' _ hi, hB' _ (by omega)],
      iff_false_intro nAB, h.1.BA hB' hsl⟩
  refine LittFixed.bias_of_shifts (h.ne hB) (h'.ne hB') (fun s hs hsl => ?_) n
  obtain ⟨a, b, c, d⟩ := key h hB s hs hsl
  obtain ⟨a', b', c', d'⟩ := key h' hB' s hs hsl
  exact ⟨a.trans a'.symm, b.trans b'.symm, c.trans c'.symm, d.trans d'.symm⟩

theorem Best.reduce {j : ℕ} {A B : Fin l → Fin q} (h : Best j A B) (n : ℕ) :
    ∃ A' : Fin l → Fin q, ∃ c, Wn l j (ext0 A') c ∧ (∀ i, B i = c) ∧ LittThreshold.bias n A B = LittThreshold.bias n A' B := by
  obtain ⟨c, hB, h | h⟩ := h
  · exact ⟨A, c, h, hB, rfl⟩
  · refine ⟨A ∘ Fin.rev, c, h, hB, ?_⟩
    have : B ∘ Fin.rev = B := by funext i; simp [hB]
    rw [← bias_rev (by have := h.1.1; omega) n A B, this]

theorem Best.bias {j : ℕ} (hl : 2 * j < l) {A B A' B' : Fin l → Fin q} (h : Best j A B) (h' : Best j A' B') (n : ℕ) :
    LittThreshold.bias n A B = LittThreshold.bias n A' B' := by
  obtain ⟨A1, c1, w1, b1, e1⟩ := h.reduce n
  obtain ⟨A2, c2, w2, b2, e2⟩ := h'.reduce n
  rw [e1, e2, Wn.bias j hl w1 b1 w2 b2]

theorem Best.ne {j : ℕ} {A B : Fin l → Fin q} (h : Best j A B) : A ≠ B := by
  obtain ⟨c, hB, h | h⟩ := h
  · exact h.ne hB
  · rintro rfl
    exact h.ne (B := A ∘ Fin.rev) (fun i => hB _) rfl

/-- The best word of the class `j` with the letters `c` and `d`. -/
def wj (l j : ℕ) (c d : Fin q) : Fin l → Fin q := fun i => if i.val + j + 1 < l then c else d

theorem wj_spec {j : ℕ} (hj : j < l) {c d : Fin q} (hcd : d ≠ c) : Wn l j (ext0 (wj l j c d)) c := by
  refine ⟨⟨hj, fun k hk => ?_, ?_⟩, ?_⟩
  · rw [ext0_apply _ (by omega), wj, if_pos (by simpa using hk)]
  · rw [ext0_apply _ (by omega), wj, if_neg (by simp only; omega)]; exact hcd
  · rw [ext0_apply _ (by omega), wj, if_neg (by simp only; omega)]; exact hcd

theorem best_exists (hq : 2 ≤ q) {j : ℕ} (hj : j < l) : ∃ A B : Fin l → Fin q, Best j A B :=
  ⟨wj l j ⟨0, by omega⟩ ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩, _, fun _ => rfl, Or.inl (wj_spec hj (by simp [Fin.ext_iff]))⟩

end LittExact
