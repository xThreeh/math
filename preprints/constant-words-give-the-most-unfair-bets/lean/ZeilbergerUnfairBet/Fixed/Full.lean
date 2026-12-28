import ZeilbergerUnfairBet.Fixed.All

/-!
# The bets that use the whole alphabet

The same theorem when the two words together have to use all the letters, for every length and every alphabet.
-/

open Finset LittThreshold ZeilbergerUnfairBet Filter Topology

namespace LittFixed

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ}

/-- The two words use all the letters. -/
def Covers (A B : Fin l → Fin q) : Prop := ∀ x : Fin q, (∃ i, A i = x) ∨ ∃ i, B i = x

/-- The pair is one of the most unfair ones at time `n` among those that use the whole alphabet. -/
def MostUnfairFull (n : ℕ) (A B : Fin l → Fin q) : Prop :=
  A ≠ B ∧ Covers A B ∧ ∀ A' B' : Fin l → Fin q, A' ≠ B' → Covers A' B' → |bias n A' B'| ≤ |bias n A B|

/-- The bias depends only on the overlaps. -/
theorem bias_of_shifts {A B A' B' : Fin l → Fin q} (hAB : A ≠ B) (hAB' : A' ≠ B')
    (h : ∀ s, 0 < s → s < l → (Shift l (ext0 A) (ext0 A) s ↔ Shift l (ext0 A') (ext0 A') s) ∧
      (Shift l (ext0 B) (ext0 B) s ↔ Shift l (ext0 B') (ext0 B') s) ∧
      (Shift l (ext0 A) (ext0 B) s ↔ Shift l (ext0 A') (ext0 B') s) ∧
      (Shift l (ext0 B) (ext0 A) s ↔ Shift l (ext0 B') (ext0 A') s)) (n : ℕ) : bias n A B = bias n A' B' := by
  classical
  have hl : 0 < l := by obtain ⟨i, hi, _⟩ := ne_iff.1 hAB; omega
  have ho : ∀ u v u' v' : ℕ → Fin q, (∀ s, 0 < s → s < l → (Shift l u v s ↔ Shift l u' v' s)) → ov l u v = ov l u' v' := by
    intro u v u' v' h1
    ext s
    simp only [ov, PowerSeries.coeff_mk]
    by_cases h2 : 0 < s ∧ s < l
    · simp only [h1 s h2.1 h2.2]
    · rw [if_neg fun h3 => h2 h3.1, if_neg fun h3 => h2 h3.1]
  have o1 := ho _ _ _ _ fun s a b => (h s a b).1
  have o2 := ho _ _ _ _ fun s a b => (h s a b).2.1
  have o3 := ho _ _ _ _ fun s a b => (h s a b).2.2.1
  have o4 := ho _ _ _ _ fun s a b => (h s a b).2.2.2
  have hc : ∀ τ, chi l (ext0 A) (ext0 B) (pt τ) n = chi l (ext0 A') (ext0 B') (pt τ) n := by
    intro τ
    have h1 := HS_mul l _ _ (ne_iff.1 hAB) τ
    have h2 := HS_mul l _ _ (ne_iff.1 hAB') τ
    have eH : HS l (ext0 A') (ext0 B') τ = HS l (ext0 A) (ext0 B) τ := by simp only [HS, o1, o2, o3, o4]
    have eE : ES l (ext0 A') (ext0 B') = ES l (ext0 A) (ext0 B) := by simp only [ES, o1, o2, o3, o4]
    rw [eH, eE] at h2
    set D := HS l (ext0 A) (ext0 B) τ * (1 - PowerSeries.X) +
      PowerSeries.C ((q : ℂ)⁻¹ ^ l) * PowerSeries.X ^ l * ES l (ext0 A) (ext0 B) with hD
    have h3 : D * (chiS l (ext0 A) (ext0 B) (pt τ) - chiS l (ext0 A') (ext0 B') (pt τ)) = 0 := by
      rw [hD]; linear_combination h1 - h2
    have h4 : D ≠ 0 := by
      intro h5
      have h6 := congrArg PowerSeries.constantCoeff h5
      have o : ∀ u v : ℕ → Fin q, PowerSeries.constantCoeff (ov l u v) = 0 := fun u v => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [ov]
      simp [hD, HS, o, hl.ne'] at h6
      exact h6.elim (hp_ne τ) (hp_ne (-τ))
    have h6 := congrArg (PowerSeries.coeff n) (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h4))
    simpa [chiS] using h6
  obtain ⟨-, e⟩ := dlt_eq l (ext0 A) (ext0 B) n
  obtain ⟨-, e'⟩ := dlt_eq l (ext0 A') (ext0 B') n
  simp only [hc] at e
  have h1 := mul_left_cancel₀ (by simp [Real.pi_ne_zero]) (e.trans e'.symm)
  rw [dlt_bias hl, dlt_bias hl] at h1
  exact_mod_cast h1

/-- From an inequality between integers, with its cases of equality, to the bets. -/
theorem race (hq : 2 ≤ q) (hl : 0 < l) (Ext : (Fin l → Fin q) → (Fin l → Fin q) → Prop) {W M : ℤ} (hW : 0 < W)
    (hle : ∀ A B : Fin l → Fin q, Covers A B → corr q l A A < corr q l B B → 0 < denomInt q l A B ∧
      W * ((corr q l B B : ℤ) - corr q l A A) ^ 2 ≤ M ^ 2 * denomInt q l A B ∧
      (W * ((corr q l B B : ℤ) - corr q l A A) ^ 2 = M ^ 2 * denomInt q l A B → Ext A B))
    (hE : ∀ A B, Ext A B → A ≠ B ∧ Covers A B ∧ corr q l A A < corr q l B B ∧
      W * ((corr q l B B : ℤ) - corr q l A A) ^ 2 = M ^ 2 * denomInt q l A B)
    (hsame : ∀ A B A' B', Ext A B → Ext A' B' → ∀ n, bias n A B = bias n A' B') (hex : ∃ A B, Ext A B) :
    ∃ n, ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfairFull m A B ↔ Ext A B ∨ Ext B A := by
  obtain ⟨C, D, hCD⟩ := hex
  obtain ⟨hCne, hCc, hCg, hCe⟩ := hE C D hCD
  have hswap : ∀ {A B : Fin l → Fin q}, Covers A B → Covers B A := fun h x => (h x).symm
  have hWR : (0:ℝ) < W := by exact_mod_cast hW
  have hp := Real.pi_pos
  have hL : lim C D ^ 2 = (M:ℝ) ^ 2 / (4 * (Real.pi * W)) := by
    have hD := (hle C D hCc hCg).1
    have hD' : (0:ℝ) < denomInt q l C D := by exact_mod_cast hD
    have h1 : (W:ℝ) * ((corr q l D D : ℝ) - corr q l C C) ^ 2 = (M : ℝ) ^ 2 * denomInt q l C D := by exact_mod_cast hCe
    rw [lim_sq hD, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (4 * Real.pi) * h1
  have hLpos : 0 < lim C D ^ 2 := by
    have hD' : (0:ℝ) < denomInt q l C D := by exact_mod_cast (hle C D hCc hCg).1
    have h3 : (corr q l C C : ℝ) < corr q l D D := by exact_mod_cast hCg
    exact pow_pos (div_pos (by linarith) (by positivity)) 2
  have hlt1 : ∀ A B : Fin l → Fin q, Covers A B → corr q l A A < corr q l B B → ¬ Ext A B → lim A B ^ 2 < lim C D ^ 2 := by
    intro A B hc hg hn
    obtain ⟨hD, h1, h2⟩ := hle A B hc hg
    have h3 := lt_of_le_of_ne h1 fun h => hn (h2 h)
    have hD' : (0:ℝ) < denomInt q l A B := by exact_mod_cast hD
    have h4 : (W:ℝ) * ((corr q l B B : ℝ) - corr q l A A) ^ 2 < (M : ℝ) ^ 2 * denomInt q l A B := by exact_mod_cast h3
    rw [hL, lim_sq hD, div_lt_div_iff₀ (by positivity) (by positivity)]
    have := mul_lt_mul_of_pos_left h4 (show 0 < 4 * Real.pi by positivity)
    linarith
  have key : ∀ A B : Fin l → Fin q, A ≠ B → Covers A B → ¬ (Ext A B ∨ Ext B A) → ∀ᶠ n : ℕ in atTop, |bias n A B| < |bias n C D| := by
    intro A B hAB hc hno
    have hlt : lim A B ^ 2 < lim C D ^ 2 := by
      rcases lt_trichotomy (corr q l A A) (corr q l B B) with h | h | h
      · exact hlt1 A B hc h fun h1 => hno (Or.inl h1)
      · have : lim A B = 0 := by rw [lim, h, sub_self, zero_div]
        rw [this]; simpa using hLpos
      · have := hlt1 B A (hswap hc) h fun h1 => hno (Or.inr h1)
        rwa [lim_swap, neg_sq] at this
    have h1 := (asymptotic hq hl hAB).abs
    have h2 := (asymptotic hq hl hCne).abs
    filter_upwards [h1.eventually_lt h2 (sq_lt_sq.1 hlt), eventually_gt_atTop 0] with n hn hn0
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    rw [abs_mul, abs_mul, abs_of_pos hs] at hn
    exact lt_of_mul_lt_mul_left hn hs.le
  have hall : ∀ᶠ n : ℕ in atTop, ∀ A B : Fin l → Fin q, A ≠ B → Covers A B → ¬ (Ext A B ∨ Ext B A) → |bias n A B| < |bias n C D| := by
    refine eventually_all.2 fun A => eventually_all.2 fun B => ?_
    by_cases h1 : A ≠ B ∧ Covers A B ∧ ¬ (Ext A B ∨ Ext B A)
    · exact (key A B h1.1 h1.2.1 h1.2.2).mono fun n hn _ _ _ => hn
    · exact Eventually.of_forall fun n a b c => absurd ⟨a, b, c⟩ h1
  obtain ⟨n, hn⟩ := eventually_atTop.1 hall
  have hs : ∀ m, ∀ A B : Fin l → Fin q, Ext A B ∨ Ext B A → |bias m A B| = |bias m C D| := by
    rintro m A B (h | h)
    · rw [hsame A B C D h hCD]
    · rw [bias_swap m B A, abs_neg, hsame B A C D h hCD]
  refine ⟨n, fun m hm A B => ⟨fun h => ?_, fun h => ⟨?_, ?_, fun A' B' hne hc => ?_⟩⟩⟩
  · by_contra hno
    exact absurd (h.2.2 C D hCne hCc) (not_le.2 (hn m hm A B h.1 h.2.1 hno))
  · rcases h with h | h
    · exact (hE _ _ h).1
    · exact (hE _ _ h).1.symm
  · rcases h with h | h
    · exact (hE _ _ h).2.1
    · exact hswap (hE _ _ h).2.1
  · rw [hs m A B h]
    by_cases h2 : Ext A' B' ∨ Ext B' A'
    · exact (hs m A' B' h2).le
    · exact (hn m hm A' B' hne hc h2).le

theorem shift_const {B : Fin l → Fin q} {c : Fin q} (hB : ∀ i, B i = c) (s : ℕ) : Shift l (ext0 B) (ext0 B) s := by
  intro i hi
  rw [ext0_apply B hi, ext0_apply B (show i < l by omega), hB, hB]

/-- `B = c ⋯ c`, and the only letters `c` of `A` are its first `l - q + 1`; the others are different. -/
def Normal (A B : Fin l → Fin q) : Prop :=
  ∃ c : Fin q, (∀ i, B i = c) ∧ (∀ i : Fin l, A i = c ↔ i.val + q < l + 1) ∧ ∀ i j : Fin l, A i = A j → A i ≠ c → i = j

theorem Normal.shifts (hq : 2 ≤ q) {A B : Fin l → Fin q} (h : Normal A B) (s : ℕ) (hs : 0 < s) (hsl : s < l) :
    (Shift l (ext0 A) (ext0 A) s ↔ False) ∧ (Shift l (ext0 B) (ext0 B) s ↔ True) ∧ (Shift l (ext0 A) (ext0 B) s ↔ False) ∧
      (Shift l (ext0 B) (ext0 A) s ↔ q ≤ s + 1) := by
  obtain ⟨c, hB, hA, hinj⟩ := h
  have hlast : A ⟨l - 1, by omega⟩ ≠ c := fun h => by have := (hA _).1 h; simp only at this; omega
  refine ⟨iff_false_intro fun h => ?_, iff_true_intro (shift_const hB s), iff_false_intro fun h => ?_, fun h => ?_, fun h i hi => ?_⟩
  · have h1 := h (l - 1 - s) (by omega)
    rw [ext0_apply A (show l - 1 - s + s < l by omega), ext0_apply A (show l - 1 - s < l by omega)] at h1
    have e : (⟨l - 1 - s + s, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := by ext; simp only; omega
    rw [e] at h1
    have := congrArg Fin.val (hinj _ _ h1 hlast)
    simp only at this; omega
  · have h1 := h (l - 1 - s) (by omega)
    rw [ext0_apply A (show l - 1 - s + s < l by omega), ext0_apply B (show l - 1 - s < l by omega), hB] at h1
    have e : (⟨l - 1 - s + s, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := by ext; simp only; omega
    rw [e] at h1; exact hlast h1
  · have h1 := h (l - 1 - s) (by omega)
    rw [ext0_apply B (show l - 1 - s + s < l by omega), ext0_apply A (show l - 1 - s < l by omega), hB] at h1
    have := (hA _).1 h1.symm
    simp only at this; omega
  · rw [ext0_apply B hi, ext0_apply A (show i < l by omega), hB]
    exact ((hA _).2 (by simp only; omega)).symm

theorem Normal.ne (hq : 2 ≤ q) (hl : 0 < l) {A B : Fin l → Fin q} (h : Normal A B) : A ≠ B := by
  obtain ⟨c, hB, hA, -⟩ := h
  intro h
  have := (hA ⟨l - 1, by omega⟩).1 (by rw [h, hB])
  simp only at this; omega

theorem normal_of (hlq : q ≤ l + 1) {A B : Fin l → Fin q} {c : Fin q} (hB : ∀ i, B i = c)
    (hcov : ∀ x, x ≠ c → ∃ i, A i = x) (hc : ∀ i : Fin l, i.val + q < l + 1 → A i = c) : Normal A B := by
  classical
  set P : Finset (Fin l) := univ.filter fun i => ¬ i.val + q < l + 1 with hP
  have hsub : univ.erase c ⊆ P.image A := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov x (ne_of_mem_erase hx)
    refine mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, fun h => ?_⟩, hi⟩
    exact ne_of_mem_erase hx (hi.symm.trans (hc i h))
  have hq0 := NeZero.pos q
  have hcard : #P ≤ q - 1 := by
    have h1 : P.image (fun i => i.val) ⊆ Finset.Ico (l + 1 - q) l := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      have := (mem_filter.1 hi).2
      have := i.2
      exact mem_Ico.2 ⟨by omega, by omega⟩
    have h2 := card_le_card h1
    rw [card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h2
    omega
  have hE : #((univ : Finset (Fin q)).erase c) = q - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have h1 := card_le_card hsub
  have h2 : #(P.image A) ≤ #P := card_image_le
  have h3 : univ.erase c = P.image A := eq_of_subset_of_card_le hsub (by omega)
  have h4 : Set.InjOn A P := card_image_iff.1 (by omega)
  have h5 : ∀ i : Fin l, ¬ i.val + q < l + 1 → A i ≠ c := fun i hi =>
    ne_of_mem_erase (h3 ▸ mem_image_of_mem A (mem_filter.2 ⟨mem_univ _, hi⟩) : A i ∈ univ.erase c)
  refine ⟨c, hB, fun i => ⟨fun h => by by_contra h6; exact h5 i h6 h, hc i⟩, fun i j hij hi => ?_⟩
  have hi' : i ∈ P := mem_filter.2 ⟨mem_univ _, fun h => hi (hc i h)⟩
  have hj' : j ∈ P := mem_filter.2 ⟨mem_univ _, fun h => hi (hij.trans (hc j h))⟩
  exact h4 hi' hj' hij

theorem normal_bias (hq : 2 ≤ q) (hl : 0 < l) {A B A' B' : Fin l → Fin q} (h : Normal A B) (h' : Normal A' B') (n : ℕ) :
    bias n A B = bias n A' B' := by
  refine bias_of_shifts (h.ne hq hl) (h'.ne hq hl) (fun s hs hsl => ?_) n
  obtain ⟨a, b, c, d⟩ := h.shifts hq s hs hsl
  obtain ⟨a', b', c', d'⟩ := h'.shifts hq s hs hsl
  exact ⟨a.trans a'.symm, b.trans b'.symm, c.trans c'.symm, d.trans d'.symm⟩

/-- **The version with the whole alphabet**, when it has at most `l` letters. -/
theorem full_alphabet (q l : ℕ) (hq : 2 ≤ q) (hlq : q ≤ l) :
    ∃ n, ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfairFull m A B ↔ isFullAlphabetExtremal l q hq hlq A B ∨ isFullAlphabetExtremal l q hq hlq B A := by
  have : NeZero q := ⟨by omega⟩
  have hl : 2 ≤ l := by omega
  have hW : 0 < dFull q l := by
    have h1 : tailSum q (l - q + 1) ≤ cMax q l := tailSum_mono q (by omega)
    have h2 : 0 < q ^ l := by positivity
    have h1' : (tailSum q (l - q + 1) : ℤ) ≤ cMax q l := by exact_mod_cast h1
    have h2' : (0:ℤ) < (q:ℤ) ^ l := by exact_mod_cast h2
    unfold dFull; omega
  have hcov : ∀ A B, isFullAlphabetExtremal l q hq hlq A B → Covers A B ∧ corr q l A A < corr q l B B := by
    rintro A B ⟨c, hB, hA, h0, -⟩
    refine ⟨fun x => ?_, ?_⟩
    · by_cases h : x = c
      · exact Or.inr ⟨⟨0, by omega⟩, by rw [hB, h]⟩
      · exact Or.inl (hA x h)
    · rw [h0, corr_const_self hl fun i j => by rw [hB, hB]]; exact cMax_pos (by omega) hl
  refine race hq (by omega) _ hW (M := cMax q l) (fun A B hc hg => ?_) (fun A B h => ?_) ?_ ?_
  · exact ⟨(zeilberger_most_unfair_bet hq hl A B hg).1, zeilberger_full_alphabet_bound hq hlq A B hc hg,
      (zeilberger_full_alphabet_eq_iff hq hlq A B hc hg).1⟩
  · obtain ⟨hc, hg⟩ := hcov A B h
    exact ⟨by rintro rfl; exact lt_irrefl _ hg, hc, hg, (zeilberger_full_alphabet_eq_iff hq hlq A B hc hg).2 h⟩
  · have hn : ∀ A B, isFullAlphabetExtremal l q hq hlq A B → ∃ A' B' : Fin l → Fin q, Normal A' B' ∧ ∀ n, bias n A B = bias n A' B' := by
      rintro A B ⟨c, hB, hA, -, h | h⟩
      · exact ⟨A, B, normal_of (by omega) hB hA fun i hi => h i (by omega), fun _ => rfl⟩
      · refine ⟨A ∘ Fin.rev, B ∘ Fin.rev, normal_of (by omega) (fun i => hB _) (fun x hx => ?_) fun i hi => h _ ?_,
          fun n => (bias_rev (by omega) n A B).symm⟩
        · obtain ⟨i, hi⟩ := hA x hx
          exact ⟨Fin.rev i, by simp [hi]⟩
        · rw [Fin.val_rev]; omega
    intro A B A' B' h h' n
    obtain ⟨A1, B1, n1, e1⟩ := hn A B h
    obtain ⟨A2, B2, n2, e2⟩ := hn A' B' h'
    rw [e1, e2, normal_bias hq (by omega) n1 n2]
  · obtain ⟨hc, hb, ha, -, he⟩ := full_alphabet_extremal_attains hq hlq
    exact ⟨_, _, (zeilberger_full_alphabet_eq_iff hq hlq _ _ hc (by rw [ha, hb]; exact cMax_pos (by omega) hl)).1 he⟩

/-- The version with the whole alphabet, when it has `l + 1` letters: a constant word against the other letters, in any order. -/
theorem full_alphabet_succ (l : ℕ) (hl : 2 ≤ l) :
    ∃ n, ∀ m, n ≤ m → ∀ A B : Fin l → Fin (l + 1), MostUnfairFull m A B ↔ Covers A B ∧ (isConst A ∨ isConst B) := by
  have hq : 2 ≤ l + 1 := by omega
  have hpow : (0:ℤ) < ((l + 1 : ℕ) : ℤ) ^ l := by positivity
  have hconst : ∀ A B : Fin l → Fin (l + 1), Covers A B → isConst B → Normal A B := by
    intro A B hc hB
    refine normal_of (c := B ⟨0, by omega⟩) (by omega) (fun i => hB _ _) (fun x hx => ?_) fun i hi => absurd hi (by omega)
    exact (hc x).resolve_right fun ⟨i, hi⟩ => hx (hi.symm.trans (hB _ _))
  have hgt : ∀ A B : Fin l → Fin (l + 1), Covers A B → isConst B → corr (l + 1) l A A < corr (l + 1) l B B := by
    intro A B hc hB
    rw [corr_const_self hl hB, corr_eq_zero_of_all_false]
    · exact cMax_pos (by omega) hl
    · intro s h1 h2
      have := ((hconst A B hc hB).shifts hq s h1 h2).1
      rw [← shift_iff A A h1 h2] at this
      simpa using this
  have hb := fun A B hc hg => zeilberger_full_alphabet_q_minus_one (q := l + 1) (by omega) A B hc hg
  simp only [Nat.add_sub_cancel] at hb
  obtain ⟨n, hn⟩ := race hq (by omega) (fun A B : Fin l → Fin (l + 1) => Covers A B ∧ isConst B)
    (W := ((l + 1 : ℕ) : ℤ) ^ l + cMax (l + 1) l) (M := cMax (l + 1) l) (by positivity)
    (fun A B hc hg => ⟨(zeilberger_most_unfair_bet hq hl A B hg).1, (hb A B hc hg).1, fun h => ⟨hc, (hb A B hc hg).2.1 h⟩⟩)
    (fun A B h => ⟨(hconst A B h.1 h.2).ne hq (by omega), h.1, hgt A B h.1 h.2, (hb A B h.1 (hgt A B h.1 h.2)).2.2 h.2⟩)
    (fun A B A' B' h h' n => normal_bias hq (by omega) (hconst A B h.1 h.2) (hconst A' B' h'.1 h'.2) n)
    ⟨Fin.succ, fun _ => 0, fun x => by
      rcases Fin.eq_zero_or_eq_succ x with h | ⟨i, h⟩
      · exact Or.inr ⟨⟨0, by omega⟩, h.symm⟩
      · exact Or.inl ⟨i, h.symm⟩, fun _ _ => rfl⟩
  refine ⟨n, fun m hm A B => (hn m hm A B).trans ⟨?_, ?_⟩⟩
  · rintro (⟨h, h1⟩ | ⟨h, h1⟩)
    · exact ⟨h, Or.inr h1⟩
    · exact ⟨fun x => (h x).symm, Or.inl h1⟩
  · rintro ⟨h, h1 | h1⟩
    · exact Or.inr ⟨fun x => (h x).symm, h1⟩
    · exact Or.inl ⟨h, h1⟩

/-- The version with the whole alphabet, when it has between `l + 2` and `2 l - 1` letters: the pairs of `isBlockPair`. -/
theorem full_alphabet_large (q l : ℕ) (h1 : l + 2 ≤ q) (h2 : q < 2 * l) :
    ∃ n, ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfairFull m A B ↔ Covers A B ∧ (isBlockPair A B ∨ isBlockPair B A) := by
  have : NeZero q := ⟨by omega⟩
  have hq : 2 ≤ q := by omega
  have hl : 2 ≤ l := by omega
  have hsh : ∀ A B : Fin l → Fin q, isBlockPair A B → ∀ s, 0 < s → s < l →
      (Shift l (ext0 A) (ext0 A) s ↔ False) ∧ (Shift l (ext0 B) (ext0 B) s ↔ (q - l) ∣ s) ∧
      (Shift l (ext0 A) (ext0 B) s ↔ False) ∧ (Shift l (ext0 B) (ext0 A) s ↔ False) := by
    rintro A B ⟨hB, hA, hAB⟩ s hs hsl
    refine ⟨iff_false_intro fun h => ?_, ⟨fun h => ?_, fun h i hi => ?_⟩, iff_false_intro fun h => ?_, iff_false_intro fun h => ?_⟩
    · have := h 0 (by omega)
      rw [ext0_apply A (show 0 + s < l by omega), ext0_apply A (show 0 < l by omega)] at this
      have := congrArg Fin.val (hA _ _ this); simp only at this; omega
    · have := h 0 (by omega)
      rw [ext0_apply B (show 0 + s < l by omega), ext0_apply B (show 0 < l by omega), hB] at this
      simp only [Nat.zero_add, Nat.zero_mod] at this
      exact Nat.dvd_of_mod_eq_zero this
    · rw [ext0_apply B hi, ext0_apply B (show i < l by omega), hB]
      obtain ⟨k, rfl⟩ := h
      simp
    · have := h 0 (by omega)
      rw [ext0_apply A (show 0 + s < l by omega), ext0_apply B (show 0 < l by omega)] at this
      exact hAB _ _ this
    · have := h 0 (by omega)
      rw [ext0_apply B (show 0 + s < l by omega), ext0_apply A (show 0 < l by omega)] at this
      exact hAB _ _ this.symm
  have hgt : ∀ A B : Fin l → Fin q, isBlockPair A B → corr q l A A < corr q l B B := by
    intro A B h
    have h3 : (corr q l A A : ℝ) < corr q l B B := by
      rw [(blockPair_values A B h).1, corr_vv (by omega) B B, Nat.cast_zero]
      have hqr : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      refine mul_pos (by positivity) ?_
      classical
      unfold vv
      refine sum_pos' (fun s _ => ?_) ⟨q - l, mem_range.2 (by omega), ?_⟩
      · split_ifs <;> positivity
      · rw [if_pos ⟨by omega, ((hsh A B h (q - l) (by omega) (by omega)).2.1).2 dvd_rfl⟩]; positivity
    exact_mod_cast h3
  have hne : ∀ A B : Fin l → Fin q, isBlockPair A B → A ≠ B := fun A B h he => h.2.2 ⟨0, by omega⟩ ⟨0, by omega⟩ (by rw [he])
  have hqz : (0:ℤ) < (q:ℤ) ^ l := by exact_mod_cast (show 0 < q ^ l by positivity)
  obtain ⟨n, hn⟩ := race hq (by omega) (fun A B : Fin l → Fin q => Covers A B ∧ isBlockPair A B)
    (W := (q:ℤ) ^ l + blockCorr q l) (M := blockCorr q l) (by positivity)
    (fun A B hc hg => ⟨(zeilberger_most_unfair_bet hq hl A B hg).1, large_alphabet_bound h1 h2 A B hc hg,
      fun h => ⟨hc, (large_alphabet_eq_iff h1 h2 A B hc hg).1 h⟩⟩)
    (fun A B h => ⟨hne A B h.2, h.1, hgt A B h.2, block_eq A B h.2⟩)
    (fun A B A' B' h h' n => bias_of_shifts (hne A B h.2) (hne A' B' h'.2) (fun s hs hsl => by
      obtain ⟨a, b, c, d⟩ := hsh A B h.2 s hs hsl
      obtain ⟨a', b', c', d'⟩ := hsh A' B' h'.2 s hs hsl
      exact ⟨a.trans a'.symm, b.trans b'.symm, c.trans c'.symm, d.trans d'.symm⟩) n)
    ⟨fun i => ⟨q - l + i.val, by have := i.2; omega⟩, fun i => ⟨i.val % (q - l), by have := Nat.mod_lt i.val (show 0 < q - l by omega); omega⟩,
      fun x => by
        by_cases h : x.val < q - l
        · exact Or.inr ⟨⟨x.val, by omega⟩, by ext; simp only; exact Nat.mod_eq_of_lt h⟩
        · exact Or.inl ⟨⟨x.val - (q - l), by have := x.2; omega⟩, by ext; simp only; omega⟩,
      fun i j => by simp only [Fin.mk.injEq], fun i j h => by simp only [Fin.mk.injEq] at h; ext; omega,
      fun i j h => by
        simp only [Fin.mk.injEq] at h
        have := Nat.mod_lt j.val (show 0 < q - l by omega); omega⟩
  refine ⟨n, fun m hm A B => (hn m hm A B).trans ⟨?_, ?_⟩⟩
  · rintro (⟨h, h1⟩ | ⟨h, h1⟩)
    · exact ⟨h, Or.inl h1⟩
    · exact ⟨fun x => (h x).symm, Or.inr h1⟩
  · rintro ⟨h, h1 | h1⟩
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨fun x => (h x).symm, h1⟩

/-- With `2 l` letters or more, every bet that uses the whole alphabet is fair, for every number of letters `n`. -/
theorem full_alphabet_fair (q l : ℕ) (hl : 2 ≤ l) (hq : 2 * l ≤ q) (A B : Fin l → Fin q) (hc : Covers A B) (n : ℕ) : bias n A B = 0 := by
  have : NeZero q := ⟨by omega⟩
  by_cases hAB : A = B
  · subst hAB; have := bias_swap n A A; linarith
  obtain ⟨h1, h2⟩ := very_large_alphabet_fair hl hq A B hc
  have hqr : (0:ℝ) < (q:ℝ) ^ l := by
    have : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    positivity
  have h3 : vv l (ext0 A) (ext0 A) = vv l (ext0 B) (ext0 B) := by
    refine mul_left_cancel₀ hqr.ne' ?_
    rw [← corr_vv (by omega), ← corr_vv (by omega), h1, h2]
  have h4 := dlt_fair (by omega) (ne_iff.1 hAB) h3 n
  rw [dlt_bias (by omega)] at h4; exact_mod_cast h4

#print axioms full_alphabet
#print axioms full_alphabet_succ
#print axioms full_alphabet_large
#print axioms full_alphabet_fair

end LittFixed
