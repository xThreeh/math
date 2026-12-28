import ZeilbergerUnfairBet.Exact.Before

/-!
# The exact threshold of Litt's game and the best bets before it
-/

open Set Filter Topology

namespace LittExact

open LittThreshold LittFixed

/-- The place `x` of the crossing `j`: there `J` takes the same value at `(1 + 1/q + … + 1/q ^ j) x` and at `(1 + 1/q + … + 1/q ^ (j + 1)) x`. -/
def IsCrossing (q j : ℕ) (x : ℝ) : Prop := 0 < x ∧ J q (En q j * x) = J q (En q (j + 1) * x)

/-- The difference of the slopes at the crossing. -/
noncomputable def steep (q j : ℕ) (x : ℝ) : ℝ := En q j * deriv (J q) (En q j * x) - En q (j + 1) * deriv (J q) (En q (j + 1) * x)

/-- The coefficient of `l`. -/
noncomputable def coefA (q j : ℕ) (x : ℝ) : ℝ := (Pq q (j + 1) x - Pq q j x) / steep q j x

/-- The constant coefficient. -/
noncomputable def coefB (q j : ℕ) (x : ℝ) : ℝ := (Wq q (j + 1) 0 x - Wq q j 0 x) / steep q j x

/-- The exact place of the crossing for the words of length `l`. -/
noncomputable def place (q j : ℕ) (x : ℝ) (l : ℕ) : ℝ := x * q ^ l + coefA q j x * l + coefB q j x

variable {q l : ℕ}

/-- The first `l - j - 1` letters are `c`; the next one and the last one are not. -/
def Tail (j : ℕ) (A : Fin l → Fin q) (c : Fin q) : Prop :=
  j < l ∧ ∀ i : Fin l, (i.val + j + 1 < l → A i = c) ∧ (i.val + j + 1 = l ∨ i.val + 1 = l → A i ≠ c)

/-- The bets of the class `j`: `B = c ⋯ c` and `A`, read in one of the two directions, is `c ⋯ c` followed by `j + 1` letters, the first and the
last of them different from `c`. -/
def Class (j : ℕ) (A B : Fin l → Fin q) : Prop := ∃ c, (∀ i, B i = c) ∧ (Tail j A c ∨ Tail j (A ∘ Fin.rev) c)

/-- `A` has no border, and it does not begin or end with `c`; with two letters, it begins with one `c` only. -/
def Free (A : Fin l → Fin q) (c : Fin q) : Prop :=
  (∀ s, 0 < s → s < l → ∃ i : Fin l, ∃ h : i.val + s < l, A ⟨i.val + s, h⟩ ≠ A i) ∧
    ((∀ i : Fin l, i.val = 0 ∨ i.val + 1 = l → A i ≠ c) ∨ (q = 2 ∧ ∀ i : Fin l, (i.val = 0 → A i = c) ∧ (i.val = 1 → A i ≠ c)))

/-- The bets with the fewest overlaps. -/
def FreePair (A B : Fin l → Fin q) : Prop := ∃ c, (∀ i, B i = c) ∧ (Free A c ∨ Free (A ∘ Fin.rev) c)

/-- From `n` on, the most unfair bets that use the whole alphabet are the ones of the class `q - 2`, in any order, and no other. -/
def settledAll (q l n : ℕ) : Prop :=
  ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfairFull m A B ↔ Covers A B ∧ (Class (q - 2) A B ∨ Class (q - 2) B A)

/-- The first time from which they are settled. -/
noncomputable def nAll (q l : ℕ) : ℕ := sInf {n | settledAll q l n}

theorem tail_iff [NeZero q] (j : ℕ) (A : Fin l → Fin q) (c : Fin q) : Tail j A c ↔ Wn l j (ext0 A) c := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun k hk => by rw [ext0_apply _ (by omega)]; exact (h2 _).1 (by simpa using hk), by
      rw [ext0_apply _ (by omega)]; exact (h2 _).2 (Or.inl (by simp only; omega))⟩, by
      rw [ext0_apply _ (by omega)]; exact (h2 _).2 (Or.inr (by simp only; omega))⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, fun i => ⟨fun h => ?_, ?_⟩⟩
    · have := h2 i h; rwa [ext0_apply _ i.2] at this
    · rintro (h | h)
      · rw [show l - j - 1 = i.val by omega, ext0_apply _ i.2] at h3; exact h3
      · rw [show l - 1 = i.val by omega, ext0_apply _ i.2] at h4; exact h4

theorem class_iff [NeZero q] (j : ℕ) (A B : Fin l → Fin q) : Class j A B ↔ Best j A B := by
  simp only [Class, Best, tail_iff]

theorem free_iff [NeZero q] (hl : 2 ≤ l) (A : Fin l → Fin q) (c : Fin q) : Free A c ↔ Low l (ext0 A) c := by
  refine and_congr (forall₃_congr fun s hs hsl => ?_) (or_congr ?_ (and_congr_right fun _ => ?_))
  · constructor
    · rintro ⟨i, h, h1⟩ h2
      have := h2 i h
      rw [ext0_apply _ h, ext0_apply _ i.2] at this
      exact h1 this
    · intro h
      by_contra h1
      push Not at h1
      exact h fun i hi => by rw [ext0_apply _ hi, ext0_apply _ (by omega)]; exact h1 ⟨i, by omega⟩ hi
  · rw [ext0_apply _ (by omega), ext0_apply _ (by omega)]
    constructor
    · exact fun h => ⟨h _ (Or.inl rfl), h _ (Or.inr (by simp only; omega))⟩
    · rintro ⟨h1, h2⟩ i (h | h)
      · have : i = ⟨0, by omega⟩ := Fin.ext h
        rwa [this]
      · have : i = ⟨l - 1, by omega⟩ := Fin.ext (by simp only; omega)
        rwa [this]
  · rw [ext0_apply _ (by omega), ext0_apply _ (by omega)]
    constructor
    · exact fun h => ⟨(h _).1 rfl, (h _).2 rfl⟩
    · rintro ⟨h1, h2⟩ i
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : i = ⟨0, by omega⟩ := Fin.ext h
        rwa [this]
      · have : i = ⟨1, by omega⟩ := Fin.ext h
        rwa [this]

theorem freePair_iff [NeZero q] (hl : 2 ≤ l) (A B : Fin l → Fin q) : FreePair A B ↔ Least A B := by
  simp only [FreePair, Least, free_iff hl]

theorem J_Jq (q : ℕ) : J q = Jq q := by
  funext x; rw [J_eq]; rfl

theorem isCrossing_iff [NeZero q] (hq : 2 ≤ q) (j : ℕ) (x : ℝ) : IsCrossing q j x ↔ x = xq hq j := by
  rw [IsCrossing, J_Jq]
  exact ⟨fun h => ((xq_spec hq j).unique hq h).symm, fun h => h ▸ xq_spec hq j⟩

theorem place_eq [NeZero q] (hq : 2 ≤ q) (j l : ℕ) : place q j (xq hq j) l = tq hq j l := by
  rw [place, tq, coefA, coefB, aq, bq, steep, slope, J_Jq]; ring

theorem settledAll_eq [NeZero q] (l : ℕ) : settledAll q l = fun n => settledFull q l n := by
  funext n; simp only [settledAll, settledFull, class_iff]

/-- **The crossings.** For each `j` there is one and only one crossing; they decrease to a positive limit. -/
theorem crossings (q : ℕ) (hq : 2 ≤ q) : ∃ x : ℕ → ℝ, (∀ j y, IsCrossing q j y ↔ y = x j) ∧ StrictAnti x ∧ ∃ t, 0 < t ∧ Tendsto x atTop (𝓝 t) := by
  have : NeZero q := ⟨by omega⟩
  exact ⟨xq hq, isCrossing_iff hq, strictAnti_nat_of_succ_lt (xq_anti hq), xtop hq, xtop_pos hq, xq_tendsto hq⟩

/-- **The exact threshold.** The first time from which the most unfair bets are the conjectured ones is `x q ^ l + a l + b`, rounded up, with an
error that tends to zero before the rounding. -/
theorem exact_threshold (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : IsCrossing q 0 x) (η : ℝ) (hη : 0 < η) : ∀ᶠ l in atTop,
    (∃ n, settled q l n) ∧ place q 0 x l - η < n0 q l ∧ (n0 q l : ℝ) < place q 0 x l + η + 1 := by
  have : NeZero q := ⟨by omega⟩
  obtain rfl := (isCrossing_iff hq 0 x).1 hx
  filter_upwards [n0_exact hq hη, after_last hq hη, eventually_gt_atTop 0] with l h1 h2 hl
  rw [place_eq]
  refine ⟨⟨⌈tq hq 0 l + η⌉₊, fun m hm A B => ?_⟩, h1⟩
  rw [h2 m ((Nat.le_ceil _).trans (by exact_mod_cast hm)) A B, best_zero hl, best_zero hl]

/-- **The exact threshold for the bets that use the whole alphabet.** -/
theorem exact_threshold_all (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : IsCrossing q (q - 2) x) (η : ℝ) (hη : 0 < η) : ∀ᶠ l in atTop,
    (∃ n, settledAll q l n) ∧ place q (q - 2) x l - η < nAll q l ∧ (nAll q l : ℝ) < place q (q - 2) x l + η + 1 := by
  have : NeZero q := ⟨by omega⟩
  obtain rfl := (isCrossing_iff hq _ x).1 hx
  filter_upwards [nFull_exact hq hη] with l h
  rw [place_eq, nAll, settledAll_eq]
  exact h

/-- **The most unfair bets between two crossings** are the ones of one class. -/
theorem between_crossings (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (x y : ℝ) (hx : IsCrossing q j x) (hy : IsCrossing q (j + 1) y) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ l in atTop, ∀ n : ℕ, place q (j + 1) y l + η ≤ n → n ≤ place q j x l - η →
      ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ Class (j + 1) A B ∨ Class (j + 1) B A := by
  have : NeZero q := ⟨by omega⟩
  obtain rfl := (isCrossing_iff hq _ x).1 hx
  obtain rfl := (isCrossing_iff hq _ y).1 hy
  filter_upwards [between hq j hη] with l h
  simp only [place_eq, class_iff]
  exact h

/-- **The most unfair bets before all the crossings** are the ones with the fewest overlaps. -/
theorem before_crossings (q : ℕ) (hq : 2 ≤ q) (α β γ : ℝ) (hα : 0 < α) (hβ : β < γ) (hγ : ∀ j x, IsCrossing q j x → γ ≤ x) :
    ∀ᶠ l in atTop, ∀ n : ℕ, α * q ^ l ≤ n → n ≤ β * q ^ l →
      ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ FreePair A B ∨ FreePair B A := by
  have : NeZero q := ⟨by omega⟩
  have h1 : γ ≤ xtop hq := ge_of_tendsto (xq_tendsto hq) (Eventually.of_forall fun j => hγ j _ ((isCrossing_iff hq j _).2 rfl))
  filter_upwards [before_all hq hα (hβ.trans_le h1), eventually_ge_atTop 2] with l h hl n hn hn' A B
  have hc := c0_pos (q := q) (l := l)
  have e := q_c0 (q := q) l
  rw [freePair_iff hl, freePair_iff hl]
  refine h n ?_ ?_ A B
  · calc α = α * q ^ l * c0 q l := by rw [mul_assoc, e, mul_one]
      _ ≤ _ := by gcongr
  · calc _ ≤ β * q ^ l * c0 q l := by gcongr
      _ = β := by rw [mul_assoc, e, mul_one]

end LittExact
