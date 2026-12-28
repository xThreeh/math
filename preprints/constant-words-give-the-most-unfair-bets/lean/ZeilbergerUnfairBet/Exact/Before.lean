import ZeilbergerUnfairBet.Exact.Least2
import ZeilbergerUnfairBet.Exact.Final

/-!
# The most unfair bets before all the crossings
-/

open Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q} {c : Fin q} {α β : ℝ}

/-- `A` has no border and overlaps the constant word `c ⋯ c` as little as possible. -/
def Low (l : ℕ) (A : ℕ → Fin q) (c : Fin q) : Prop :=
  (∀ s, 0 < s → s < l → ¬ Shift l A A s) ∧ ((A 0 ≠ c ∧ A (l - 1) ≠ c) ∨ (q = 2 ∧ A 0 = c ∧ A 1 ≠ c))

theorem Low.last (h : Low l A c) (hl : 2 ≤ l) : A (l - 1) ≠ c := by
  rcases h.2 with h1 | ⟨-, h1, -⟩
  · exact h1.2
  · intro h2
    refine h.1 (l - 1) (by omega) (by omega) fun i hi => ?_
    obtain rfl : i = 0 := by omega
    rw [zero_add, h2, h1]

theorem Low.BA (h : Low l A c) (hl : 3 ≤ l) (hB : ∀ i < l, B i = c) {s : ℕ} (hs : s < l) : Shift l B A s ↔ q = 2 ∧ s = l - 1 := by
  rw [shift_BA hB]
  constructor
  · intro h1
    have h0 := h1 0 (by omega)
    rcases h.2 with h2 | ⟨h2, h3, h4⟩
    · exact absurd h0 h2.1
    · refine ⟨h2, ?_⟩
      by_contra h5
      exact h4 (h1 1 (by omega))
  · rintro ⟨h1, rfl⟩ i hi
    obtain rfl : i = 0 := by omega
    rcases h.2 with h2 | ⟨h2, h3, h4⟩
    · exfalso
      refine h.1 (l - 1) (by omega) (by omega) fun i hi => ?_
      obtain rfl : i = 0 := by omega
      subst h1
      rw [zero_add]
      have a := h2.1; have b := h2.2
      simp only [ne_eq, Fin.ext_iff] at a b ⊢
      omega
    · exact h3

theorem Low.AB (h : Low l A c) (hl : 3 ≤ l) (hB : ∀ i < l, B i = c) {s : ℕ} (hs : s < l) : ¬ Shift l A B s := by
  rw [shift_AB hB]
  intro h1
  have := h1 (l - 1 - s) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  exact h.last (by omega) this

theorem Low.congr {A' : ℕ → Fin q} (hl : 2 ≤ l) (h : ∀ k < l, A k = A' k) (hA : Low l A c) : Low l A' c := by
  refine ⟨fun s hs hsl h1 => hA.1 s hs hsl fun i hi => by rw [h _ hi, h _ (by omega)]; exact h1 i hi, ?_⟩
  rw [← h 0 (by omega), ← h 1 (by omega), ← h (l - 1) (by omega)]; exact hA.2

theorem vv_zero {u v : ℕ → Fin q} (h : ∀ s, 0 < s → s < l → ¬ Shift l u v s) : vv l u v = 0 := by
  classical
  refine Finset.sum_eq_zero fun s hs => if_neg fun h1 => h s h1.1 (Finset.mem_range.1 hs) h1.2

theorem vv_ge {u v : ℕ → Fin q} {s : ℕ} (hs : 0 < s) (hsl : s < l) (h : Shift l u v s) : ((q:ℝ)⁻¹) ^ s ≤ vv l u v := by
  classical
  have := Finset.single_le_sum (f := fun s => if 0 < s ∧ Shift l u v s then ((q:ℝ)⁻¹) ^ s else 0) (fun s _ => by split_ifs <;> positivity)
    (Finset.mem_range.2 hsl)
  simp only [hs, h, and_self, if_true] at this
  refine this.trans (le_of_eq ?_)
  unfold vv; congr

theorem Low.ww (h : Low l A c) (hl : 3 ≤ l) (hB : ∀ i < l, B i = c) :
    vv l A A = 0 ∧ vv l A B = 0 ∧ vv l B A = if q = 2 then ((q:ℝ)⁻¹) ^ (l - 1) else 0 := by
  classical
  refine ⟨vv_zero h.1, vv_zero fun s _ hs => h.AB hl hB hs, ?_⟩
  split_ifs with hq
  · rw [vv, Finset.sum_eq_single_of_mem (l - 1) (Finset.mem_range.2 (by omega))]
    · rw [if_pos ⟨by omega, (h.BA hl hB (by omega)).2 ⟨hq, rfl⟩⟩]
    · intro s hs hne
      exact if_neg fun h1 => hne ((h.BA hl hB (Finset.mem_range.1 hs)).1 h1.2).2
  · exact vv_zero fun s _ hs h1 => hq ((h.BA hl hB hs).1 h1).1

/-- For each letter there is a word of this kind. -/
theorem low_exists (hq : 2 ≤ q) (hl : 3 ≤ l) (c : Fin q) : ∃ R : ℕ → Fin q, Low l R c := by
  rcases Nat.lt_or_ge 2 q with h | h
  · obtain ⟨a, ha⟩ : ∃ a : Fin q, a ∉ ({c} : Finset (Fin q)) := Finset.exists_mem_notMem_of_card_lt_card (s := {c}) (t := Finset.univ)
      (by simp; omega) |>.imp fun a h => h.2
    obtain ⟨b, hb⟩ : ∃ b : Fin q, b ∉ ({c, a} : Finset (Fin q)) := Finset.exists_mem_notMem_of_card_lt_card (s := {c, a}) (t := Finset.univ)
      ((Finset.card_le_two).trans_lt (by simp; omega)) |>.imp fun a h => h.2
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at ha hb
    refine ⟨fun i => if i = l - 1 then b else a, fun s hs hsl h1 => ?_, Or.inl ⟨?_, ?_⟩⟩
    · have := h1 (l - 1 - s) (by omega)
      beta_reduce at this
      rw [if_pos (by omega), if_neg (by omega)] at this
      exact hb.2 this
    · beta_reduce; rw [if_neg (by omega)]; exact ha
    · beta_reduce; rw [if_pos rfl]; exact hb.1
  · obtain ⟨a, ha⟩ : ∃ a : Fin q, a ∉ ({c} : Finset (Fin q)) := Finset.exists_mem_notMem_of_card_lt_card (s := {c}) (t := Finset.univ)
      (by simp; omega) |>.imp fun a h => h.2
    rw [Finset.mem_singleton] at ha
    refine ⟨fun i => if i = 0 then c else a, fun s hs hsl h1 => ?_, Or.inr ⟨by omega, if_pos rfl, ?_⟩⟩
    · have := h1 0 (by omega)
      beta_reduce at this
      rw [if_neg (by omega), if_pos rfl] at this
      exact ha this
    · beta_reduce; rw [if_neg (by omega)]; exact ha

/-- The other words have a larger total overlap, or a border. -/
theorem low_dich (hq : 2 ≤ q) (hl : 3 ≤ l) (hB : ∀ i < l, B i = c) {R : ℕ → Fin q} (hR : Low l R c) (h1 : ¬ Low l A c) (h2 : ¬ Low l (rv l A) c) :
    c0 q l ≤ ww3 l A B ∧ ww3 l R B ≤ ww3 l A B ∧ ww3 l A B / 2 ≤ ww3 l A B - ww3 l R B + vv l A A := by
  obtain ⟨hy0, hy1⟩ := inv_bounds hq
  obtain ⟨r1, r2, r3⟩ := hR.ww hl hB
  have hA := vv_nonneg l A A
  have hP := vv_nonneg l B A
  have hQ := vv_nonneg l A B
  have hy1' : (q:ℝ)⁻¹ ≤ 1 := by linarith
  set r := ((q:ℝ)⁻¹) ^ (l - 1) with hr
  have hr0 : 0 < r := by positivity
  have hc : c0 q l ≤ r := pow_le_pow_of_le_one hy0.le hy1' (by omega)
  have hRr : ww3 l R B ≤ r := by rw [ww3, r1, r2, r3]; split_ifs <;> linarith
  by_cases hb : ∃ s, 0 < s ∧ s < l ∧ Shift l A A s
  · obtain ⟨s, s0, s1, s2⟩ := hb
    have : r ≤ vv l A A := (pow_le_pow_of_le_one hy0.le hy1' (by omega)).trans (vv_ge s0 s1 s2)
    have : ww3 l A B = vv l A A + vv l B A + vv l A B := rfl
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  push Not at hb
  have hb' : ∀ s, 0 < s → s < l → ¬ Shift l (rv l A) (rv l A) s := fun s s0 s1 h => hb s s0 s1 ((shift_rv A A s).1 h)
  have eA : ww3 l A B = vv l A A + vv l B A + vv l A B := rfl
  -- one of the overlaps is large
  have key : ∀ X : ℝ, 0 ≤ X → X ≤ ww3 l A B → r ≤ X → (q = 2 → ((q:ℝ)⁻¹) ^ (l - 2) ≤ X) →
      c0 q l ≤ ww3 l A B ∧ ww3 l R B ≤ ww3 l A B ∧ ww3 l A B / 2 ≤ ww3 l A B - ww3 l R B + vv l A A := by
    intro X x0 x1 x2 x3
    refine ⟨by linarith, by linarith, ?_⟩
    by_cases h : q = 2
    · have h4 : ((q:ℝ)⁻¹) ^ (l - 2) = 2 * r := by
        rw [hr, show l - 1 = (l - 2) + 1 by omega, pow_succ]
        have : (q:ℝ)⁻¹ = 1 / 2 := by rw [h]; norm_num
        rw [this]; ring
      have := x3 h
      linarith
    · have : ww3 l R B = 0 := by rw [ww3, r1, r2, r3, if_neg h]; ring
      linarith
  by_cases h0 : A 0 = c
  · refine key (vv l B A) hP (by linarith) (vv_ge (by omega) (by omega) ((shift_BA hB _).2 fun i hi => ?_)) fun h => ?_
    · obtain rfl : i = 0 := by omega
      exact h0
    · have h3 : A 1 = c := by
        by_contra h3; exact h1 ⟨hb, Or.inr ⟨h, h0, h3⟩⟩
      refine vv_ge (by omega) (by omega) ((shift_BA hB _).2 fun i hi => ?_)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact h0
      · exact h3
  · have hl' : A (l - 1) = c := by
      by_contra h3; exact h1 ⟨hb, Or.inl ⟨h0, h3⟩⟩
    refine key (vv l A B) hQ (by linarith) (vv_ge (by omega) (by omega) ((shift_AB hB _).2 fun i hi => ?_)) fun h => ?_
    · obtain rfl : i = 0 := by omega
      rw [zero_add]; exact hl'
    · have h3 : A (l - 2) = c := by
        by_contra h3
        exact h2 ⟨hb', Or.inr ⟨h, by rw [rv]; exact hl', by rw [rv, Nat.sub_sub]; exact h3⟩⟩
      refine vv_ge (by omega) (by omega) ((shift_AB hB _).2 fun i hi => ?_)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [zero_add]; exact h3
      · rw [show 1 + (l - 2) = l - 1 by omega]; exact hl'

/-- `B = c ⋯ c` and `A`, or its reverse, has no border and overlaps `B` as little as possible. -/
def Least (A B : Fin l → Fin q) : Prop := ∃ c, (∀ i, B i = c) ∧ (Low l (ext0 A) c ∨ Low l (ext0 (A ∘ Fin.rev)) c)

theorem Low.ne {A B : Fin l → Fin q} (hl : 2 ≤ l) (h : Low l (ext0 A) c) (hB : ∀ i, B i = c) : A ≠ B := by
  rintro rfl
  exact h.last hl (by rw [ext0_apply _ (by omega), hB])

theorem Low.bias (hl : 3 ≤ l) {A B A' B' : Fin l → Fin q} {c c' : Fin q} (h : Low l (ext0 A) c) (hB : ∀ i, B i = c)
    (h' : Low l (ext0 A') c') (hB' : ∀ i, B' i = c') (n : ℕ) : LittThreshold.bias n A B = LittThreshold.bias n A' B' := by
  refine LittFixed.bias_of_shifts (h.ne (by omega) hB) (h'.ne (by omega) hB') (fun s hs hsl => ?_) n
  have b := const_ext hB
  have b' := const_ext hB'
  have full : ∀ {B : ℕ → Fin q} {c : Fin q}, (∀ i < l, B i = c) → Shift l B B s := fun hB i hi => by rw [hB _ hi, hB _ (by omega)]
  exact ⟨iff_of_false (h.1 s hs hsl) (h'.1 s hs hsl), iff_of_true (full b) (full b'), iff_of_false (h.AB hl b hsl) (h'.AB hl b' hsl),
    (h.BA hl b hsl).trans (h'.BA hl b' hsl).symm⟩

theorem Least.reduce (hl : 3 ≤ l) {A B : Fin l → Fin q} (h : Least A B) (n : ℕ) :
    ∃ A' : Fin l → Fin q, ∃ c, Low l (ext0 A') c ∧ (∀ i, B i = c) ∧ LittThreshold.bias n A B = LittThreshold.bias n A' B := by
  obtain ⟨c, hB, h | h⟩ := h
  · exact ⟨A, c, h, hB, rfl⟩
  · refine ⟨A ∘ Fin.rev, c, h, hB, ?_⟩
    have : B ∘ Fin.rev = B := by funext i; simp [hB]
    rw [← bias_rev (by omega) n A B, this]

theorem Least.bias (hl : 3 ≤ l) {A B A' B' : Fin l → Fin q} (h : Least A B) (h' : Least A' B') (n : ℕ) :
    LittThreshold.bias n A B = LittThreshold.bias n A' B' := by
  obtain ⟨A1, c1, w1, b1, e1⟩ := h.reduce hl n
  obtain ⟨A2, c2, w2, b2, e2⟩ := h'.reduce hl n
  rw [e1, e2, w1.bias hl b1 w2 b2]

theorem Least.ne (hl : 3 ≤ l) {A B : Fin l → Fin q} (h : Least A B) : A ≠ B := by
  obtain ⟨c, hB, h | h⟩ := h
  · exact h.ne (by omega) hB
  · rintro rfl
    exact h.ne (B := A ∘ Fin.rev) (by omega) (fun i => hB _) rfl

theorem least_word (hq : 2 ≤ q) (hl : 3 ≤ l) (c : Fin q) : ∃ R : Fin l → Fin q, Low l (ext0 R) c := by
  obtain ⟨R, hR⟩ := low_exists hq hl c
  exact ⟨fun i => R i, hR.congr (by omega) fun k hk => by rw [ext0_apply _ hk]⟩

set_option maxHeartbeats 1000000 in
/-- **The most unfair bets before all the crossings.** -/
theorem before_all (hq : 2 ≤ q) (hα : 0 < α) (hβ : β < xtop hq) : ∀ᶠ l in atTop, ∀ n : ℕ, α ≤ n * c0 q l → n * c0 q l ≤ β →
    ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ Least A B ∨ Least B A := by
  have hG := Gq_pos hq
  have hT : Top q α β fun x => Jq q ((1 + Gq q) * x) := by
    refine ⟨pos_min (Jq_cont hq hα (by linarith)) fun x hx => (Jq_shape hq).2.1 _ (mul_pos (by linarith) (hα.trans_le hx.1)), fun i x hx => ?_, fun x _ => le_rfl⟩
    have hx0 := hα.trans_le hx.1
    exact (before_top hq (hx.2.trans hβ.le) hx0 (mul_nonneg (by linarith [En_one_le hq i]) hx0.le) (mul_lt_mul_of_pos_right (En_lt_top hq i) hx0)).le
  obtain ⟨m0, hm0, hTm⟩ := hT.m0
  obtain ⟨m, hm, hcmp⟩ := least_cmp hq hα hβ
  obtain ⟨ω, hω, cmp⟩ := hcmp (m / 4) (by positivity)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ω / 3 by positivity) (show (1:ℝ) / 2 < 1 by norm_num)
  obtain ⟨η1, h1, f1⟩ := far_nonconst hq hα hT
  -- the classes lose by a margin
  obtain ⟨η2, h2, f2⟩ := far_const hq hα hT ∅ (fun i _ => margin_of (Jq_cont hq hα (by linarith [En_one_le hq i])) (Jq_cont hq hα (by linarith)) fun x hx => by
    have hx0 := hα.trans_le hx.1
    exact before_top hq (hx.2.trans hβ.le) hx0 (mul_nonneg (by linarith [En_one_le hq i]) hx0.le) (mul_lt_mul_of_pos_right (En_lt_top hq i) hx0)) K
  set e := min m0 (min η1 η2) / 8 with he
  have he0 : 0 < e := by have := lt_min hm0 (lt_min h1 h2); positivity
  have k1 : 8 * e ≤ m0 := by rw [he]; linarith [min_le_left m0 (min η1 η2)]
  have k2 : 8 * e ≤ η1 := by rw [he]; linarith [(min_le_right m0 (min η1 η2)).trans (min_le_left _ _)]
  have k3 : 8 * e ≤ η2 := by rw [he]; linarith [(min_le_right m0 (min η1 η2)).trans (min_le_right _ _)]
  obtain ⟨K0, f3⟩ := far_small hq hα β he0
  filter_upwards [f1, f2, f3, ga_close hq hα he0, cmp, large_ev hq, eventually_ge_atTop 3, eventually_gt_atTop (K0 + 1)]
    with l f1 f2 f3 gc cmp hlarge hl hlK n hn hnβ
  have hx : (n:ℝ) * c0 q l ∈ Icc α β := ⟨hn, hnβ⟩
  have hTx := hTm _ hx
  set x := (n:ℝ) * c0 q l with hxd
  have hGl : 0 < Gl q l := by
    obtain ⟨hy0, -⟩ := inv_bounds hq
    have := vv_ge (u := fun _ => (0 : Fin q)) (v := fun _ => 0) one_pos (show 1 < l by omega) (fun _ _ => rfl)
    rw [vv_const (c := 0) fun _ _ => rfl, pow_one] at this
    linarith
  have hlow : ∀ C D : Fin l → Fin q, Least C D → Jq q ((1 + Gq q) * x) - 2 * e ≤ bias n C D := by
    intro C D h
    obtain ⟨A', c, w, hB, e1⟩ := h.reduce hl n
    have hB' := const_ext hB
    have hg : 0 < gW l (ext0 A') (ext0 D) := by rw [gW, vv_const hB', (w.ww hl hB').1]; linarith
    have a1 := (gc _ _ hg n hn).1
    have a2 := f3 _ _ c hB' (fun s s0 s1 s2 => ⟨fun h => by have := ((w.BA hl hB' s1).1 h).2; omega, w.AB hl hB' s1, w.1 s s0 s1⟩) x hx
    rw [dlt_bias (by omega), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at a1
    have a3 := (abs_le.1 a1).1
    have a4 := (abs_lt.1 a2).1
    rw [← hxd, Ga] at a3
    rw [e1]; linarith
  have key : ∀ A B : Fin l → Fin q, 0 < gW l (ext0 A) (ext0 B) → Least A B ∨ ∀ C D : Fin l → Fin q, Least C D → |bias n A B| < bias n C D := by
    intro A B hg
    obtain ⟨a3, a4⟩ := gc _ _ hg n hn
    rw [dlt_bias (by omega), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at a3
    obtain ⟨a5, a6⟩ := abs_le.1 a3
    have far : ∀ η, 8 * e ≤ η → Ga l (ext0 A) (ext0 B) x + η ≤ Jq q ((1 + Gq q) * x) → ∀ C D : Fin l → Fin q, Least C D → |bias n A B| < bias n C D := by
      intro η h1 h2 C D h
      have := hlow C D h
      rw [abs_lt]; constructor <;> linarith
    by_cases hB : Shift l (ext0 B) (ext0 B) 1
    · have hB : ∀ i < l, ext0 B i = ext0 B 0 := by
        intro i hi
        have := shift_mul hB i 0 (by omega)
        rwa [one_mul, zero_add] at this
      generalize ext0 B 0 = c at hB
      have hBf : ∀ i, B i = c := fun i => by have := hB i i.2; rwa [ext0_apply _ i.2] at this
      rcases f2 _ _ hg c hB with ⟨i, hi, -⟩ | h | h
      · exact absurd hi (Set.notMem_empty i)
      · by_cases c1 : Low l (ext0 A) c
        · exact Or.inl ⟨c, hBf, Or.inl c1⟩
        by_cases c2 : Low l (rv l (ext0 A)) c
        · exact Or.inl ⟨c, hBf, Or.inr (c2.congr (by omega) fun k hk => (ext0_rev A hk).symm)⟩
        right
        intro C D hCD
        obtain ⟨R, hR⟩ := least_word hq hl c
        obtain ⟨d1, d2, d3⟩ := low_dich hq hl hB hR c1 c2
        have hw : ww3 l (ext0 A) (ext0 B) ≤ ω := by
          have v1 : vv l (ext0 B) (ext0 A) ≤ (1 / 2) ^ K := vv_le_tail hq fun s a b d => by by_contra hc; exact (h s a b (by omega)).1 d
          have v2 : vv l (ext0 A) (ext0 B) ≤ (1 / 2) ^ K := vv_le_tail hq fun s a b d => by by_contra hc; exact (h s a b (by omega)).2.1 d
          have v3 : vv l (ext0 A) (ext0 A) ≤ (1 / 2) ^ K := vv_le_tail hq fun s a b d => by by_contra hc; exact (h s a b (by omega)).2.2 d
          rw [ww3]; linarith
        have hne : ∃ i < l, ext0 A i ≠ ext0 B i := by
          by_contra hc
          push Not at hc
          have hAc : ∀ i < l, ext0 A i = c := fun i hi => (hc i hi).trans (hB i hi)
          rw [gW, vv_const hAc, vv_const hB, sub_self] at hg
          exact lt_irrefl _ hg
        have a := cmp _ (ext0 R) _ c hB hne (ne_iff.1 (hR.ne (by omega) hBf)) hw d2 (hR.ww hl hB).1 d1 n hn hnβ
        rw [re_bias (by omega), re_bias (by omega)] at a
        have hLR : Least R B := ⟨c, hBf, Or.inl hR⟩
        rw [hLR.bias hl hCD n] at a
        have hw0 : 0 < ww3 l (ext0 A) (ext0 B) := lt_of_lt_of_le c0_pos d1
        have b1 := mul_le_mul_of_nonneg_left d3 hm.le
        have b2 := mul_pos hm hw0
        have b3 := hlow C D hCD
        rw [abs_lt]; constructor <;> linarith
      · exact Or.inr (far η2 k3 (h x hx))
    · exact Or.inr (far η1 k2 (f1 _ _ hg hB x hx))
  obtain ⟨C, D, hCD⟩ : ∃ C D : Fin l → Fin q, Least C D := by
    obtain ⟨R, hR⟩ := least_word (q := q) hq hl 0
    exact ⟨R, fun _ => 0, 0, fun _ => rfl, Or.inl hR⟩
  have h0 : 0 < bias n C D := by have := hlow C D hCD; linarith
  have heq : ∀ A B : Fin l → Fin q, Least A B ∨ Least B A → |bias n A B| = bias n C D := by
    rintro A B (h | h)
    · rw [h.bias hl hCD, abs_of_pos h0]
    · rw [bias_swap, abs_neg, h.bias hl hCD, abs_of_pos h0]
  have hother : ∀ A B : Fin l → Fin q, A ≠ B → ¬ (Least A B ∨ Least B A) → |bias n A B| < bias n C D := by
    intro A B hne hn'
    push Not at hn'
    rcases lt_trichotomy 0 (gW l (ext0 A) (ext0 B)) with h | h | h
    · exact ((key A B h).resolve_left hn'.1) C D hCD
    · rw [abs_bias (by omega), dlt_tie hq hlarge (ne_iff.1 hne) h.symm, norm_zero]; exact h0
    · have := ((key B A (by unfold gW at *; linarith)).resolve_left hn'.2) C D hCD
      rwa [bias_swap, abs_neg] at this
  intro A B
  constructor
  · rintro ⟨hne, h⟩
    by_contra h'
    have h1 := h C D (hCD.ne hl)
    rw [abs_of_pos h0] at h1
    exact absurd h1 (not_le.2 (hother A B hne h'))
  · intro h
    refine ⟨by rcases h with h | h; exacts [h.ne hl, (h.ne hl).symm], fun A' B' hne => ?_⟩
    rw [heq A B h]
    by_cases h' : Least A' B' ∨ Least B' A'
    · exact (heq A' B' h').le
    · exact (hother A' B' hne h').le

end LittExact
