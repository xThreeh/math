import ConvexPentagons.Step

/-!
Reflections and new labels change nothing, so the search may keep one of several equal configurations.
-/
open Finset
namespace ConvexPentagons
variable {ι : Type*} [DecidableEq ι] {s : ι → ι → ι → Bool}

/-! ### Reflections -/

/-- The orientations after a reflection. -/
def Flip (s : ι → ι → ι → Bool) (a b c : ι) : Bool := s b a c

theorem flip_flip : Flip (Flip s) = s := rfl

theorem corner_flip (O : Orient s) {a b c d e : ι} : Corner (Flip s) a b c d e ↔ Corner s e d c b a := by
  have h : ∀ x y z, Flip s x y z = s z y x := fun x y z => O.rot z y x
  unfold Corner
  simp only [h]
  tauto

theorem pent_flip (O : Orient s) (T : Finset ι) : Pent (Flip s) T ↔ Pent s T := by
  have r : ∀ a b c d e : ι, ({a, b, c, d, e} : Finset ι) = {e, d, c, b, a} := by
    intro a b c d e; ext x; simp only [mem_insert, mem_singleton]; tauto
  constructor
  · rintro ⟨h, a, b, c, d, e, h1, h2⟩
    exact ⟨h, e, d, c, b, a, h1.trans (r a b c d e), (corner_flip O).mp h2⟩
  · rintro ⟨h, a, b, c, d, e, h1, h2⟩
    exact ⟨h, e, d, c, b, a, h1.trans (r a b c d e), (corner_flip O).mpr h2⟩

theorem total_flip (O : Orient s) (F : Finset ι) : total (Flip s) F = total s F := by
  classical
  unfold total
  exact congrArg card (filter_congr fun T _ => pent_flip O T)

theorem degree_flip (O : Orient s) (F : Finset ι) (p : ι) : degree (Flip s) F p = degree s F p := by
  classical
  unfold degree
  exact congrArg card (filter_congr fun T _ => and_congr_left fun _ => pent_flip O T)

theorem left_flip (O : Orient s) {F : Finset ι} {p q : ι} (hp : p ∈ F) (hq : q ∈ F) (h : p ≠ q) :
    left s F p q + left (Flip s) F p q = F.card - 2 := by
  have e : F.card - 2 = (F.filter fun x => x ≠ p ∧ x ≠ q).card := by
    have : (F.filter fun x => x ≠ p ∧ x ≠ q) = (F.erase p).erase q := by
      ext x; simp only [mem_filter, mem_erase]; tauto
    rw [this, card_erase_of_mem (mem_erase.mpr ⟨h.symm, hq⟩), card_erase_of_mem hp]; omega
  rw [e, ← card_filter_add_card_filter_not (s := F.filter fun x => x ≠ p ∧ x ≠ q) (fun x => s p q x = true), filter_filter, filter_filter]
  unfold left
  congr 1
  · refine congrArg card (filter_congr fun x _ => ?_); tauto
  · refine congrArg card (filter_congr fun x _ => ?_)
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have := O.swap p q x h h1.symm h2.symm
      simp only [Flip] at h3
      rw [h3] at this
      intro h4; rw [h4] at this; exact absurd this (by decide)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, ?_⟩
      simp only [Flip]
      rw [O.swap p q x h h1.symm h2.symm]
      simpa using h3

theorem tie_flip (O : Orient s) {F : Finset ι} {p : ι} (hp : p ∈ F) : tie (Flip s) F p = tie s F p := by
  unfold tie
  refine sum_congr rfl fun q hq => ?_
  split_ifs with h
  · rfl
  · have := left_flip O hp hq (Ne.symm h)
    rw [degree_flip O, show F.card - 2 - left (Flip s) F p q = left s F p q by omega,
      show F.card - 2 - left s F p q = left (Flip s) F p q by omega, mul_comm (left (Flip s) F p q)]

theorem top_flip (O : Orient s) {G : Finset ι} {p : ι} (hp : p ∈ G) (h : Top s G p) : Top (Flip s) G p := by
  intro q hq
  rw [degree_flip O, degree_flip O, tie_flip O hq, tie_flip O hp]
  exact h q hq

theorem reach_flip (O : Orient s) {N T : ℕ} {F : Finset ι} (h : Reach s N T F) : Reach (Flip s) N T F := by
  induction h with
  | top h1 h2 => exact .top h1 (by rw [total_flip O]; exact h2)
  | step h1 h2 _ ih => exact .step h1 (top_flip O (mem_insert_self _ _) h2) ih

/-! ### New labels -/

theorem same_rep {c d : Conf} {σ : Array ℕ} {m : Bool} (h : same c d σ m = true) (O : Orient s) {F : Finset ι} {f : ℕ → ι}
    (R : Rep s d F f) : d.n = c.n ∧ ∃ f', Rep (if m then Flip s else s) c F f' := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hn, ht⟩, hd⟩, h⟩ := h
  refine ⟨hn, ?_⟩
  have g1 : ∀ i < c.n, σ.getD i 0 < c.n := fun i hi => (h i hi).1.1
  have g2 : ∀ i < c.n, ∀ j < c.n, σ.getD i 0 = σ.getD j 0 → i = j := fun i hi j hj e =>
    List.inj_on_of_nodup_map hd (List.mem_range.mpr hi) (List.mem_range.mpr hj) e
  have g3 : ∀ y, ∃ i, y < c.n → i < c.n ∧ σ.getD i 0 = y := by
    intro y
    by_cases hy : y < c.n
    · have := Finset.surjOn_of_injOn_of_card_le (s := range c.n) (t := range c.n) (fun i => σ.getD i 0)
        (fun i hi => by simpa using g1 i (by simpa using hi))
        (fun i hi j hj e => g2 i (by simpa using hi) j (by simpa using hj) e) le_rfl
      obtain ⟨i, hi, e⟩ := this (show y ∈ (range c.n : Set ℕ) by simpa using hy)
      exact ⟨i, fun _ => ⟨by simpa using hi, e⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose τ hτ using g3
  refine ⟨fun i => f (τ i), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi j hj e
    have := R.inj _ (by rw [hn]; exact (hτ i hi).1) _ (by rw [hn]; exact (hτ j hj).1) e
    rw [← (hτ i hi).2, ← (hτ j hj).2, this]
  · ext x
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact R.mem (by rw [hn]; exact (hτ i hi).1)
    · intro hx
      obtain ⟨i, hi, rfl⟩ := R.ex hx
      rw [hn] at hi
      have := hτ _ (g1 i hi)
      exact ⟨_, g1 i hi, by rw [g2 _ this.1 i hi this.2]⟩
  · intro a ha b hb hab x
    obtain ⟨a1, a2⟩ := hτ a ha
    obtain ⟨b1, b2⟩ := hτ b hb
    have hne : τ a ≠ τ b := fun e => hab (by rw [← a2, ← b2, e])
    obtain ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ := ((h _ a1).2 _ b1).resolve_left hne
    rw [a2, b2] at y1 y2 y3 y4
    by_cases hx : x < c.n
    · by_cases xa : x = a
      · subst xa; rw [y2]; simp
      · by_cases xb : x = b
        · subst xb; rw [y3]; simp
        · obtain ⟨x1, x2⟩ := hτ x hx
          have xa' : τ x ≠ τ a := fun e => xa (by rw [← a2, ← x2, e])
          have xb' : τ x ≠ τ b := fun e => xb (by rw [← b2, ← x2, e])
          have := (y4 _ x1).resolve_left (by simp [xa', xb'])
          rw [x2, R.pos _ (by omega) _ (by omega) hne] at this
          have sw := O.swap (f (τ a)) (f (τ b)) (f (τ x)) (R.ne (by omega) (by omega) hne)
            (R.ne (by omega) (by omega) xa'.symm) (R.ne (by omega) (by omega) xb'.symm)
          simp only [hn, x1, xa', xb', ne_eq, not_false_eq_true, and_self, decide_true, Bool.true_and] at this
          simp only [hx, xa, xb, ne_eq, not_false_eq_true, and_self, decide_true, Bool.true_and]
          cases m
          · simpa using this.symm
          · simp only [if_true, Flip]
            rw [sw, this]; simp
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le y1 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp [hx]
  · intro i hi
    obtain ⟨i1, i2⟩ := hτ i hi
    have := (h _ i1).1.2
    rw [i2] at this
    rw [← this, R.deg _ (by omega)]
    cases m
    · rfl
    · simp only [if_true]; rw [degree_flip O]
  · rw [← ht, R.tot]
    cases m
    · rfl
    · simp only [if_true]; rw [total_flip O]

/-! ### The search keeps what can be completed -/

variable (ι) in
/-- The points of `c` are some points that can be completed to `N` points with at most `T` convex pentagons. -/
def Alive (N T : ℕ) (c : Conf) : Prop :=
  ∃ s : ι → ι → ι → Bool, Orient s ∧ Orient (Flip s) ∧ ∃ F f, Rep s c F f ∧ Reach s N T F

variable {N T : ℕ}

theorem Alive.same {c d : Conf} {σ : Array ℕ} {m : Bool} (h : same c d σ m = true) (A : Alive ι N T d) :
    d.n = c.n ∧ Alive ι N T c := by
  obtain ⟨s, O, O', F, f, R, H⟩ := A
  obtain ⟨hn, f', R'⟩ := same_rep h O R
  refine ⟨hn, ?_⟩
  cases m
  · exact ⟨s, O, O', F, f', R', H⟩
  · exact ⟨Flip s, O', O, F, f', R', reach_flip O H⟩

variable (ι) in
/-- Something went wrong, or the list has a configuration of `n` points that can be completed. -/
def Holds (N T n : ℕ) (x : Found) : Prop := x.ok = false ∨ ∃ c ∈ x.list, Alive ι N T c ∧ c.n = n

theorem Found.has_same {x : Found} {c : Conf} {σ : Array ℕ} {m : Bool} {e : ℕ × Array ℕ × Bool} (h : x.has c σ m e = true) :
    ∃ d ∈ x.list, ∃ σ' m', ConvexPentagons.same d c σ' m' = true := by
  obtain ⟨i, σ', m'⟩ := e
  unfold Found.has at h
  simp only at h
  split_ifs at h with hi
  exact ⟨x.list[i], Array.getElem_mem hi, _, _, h⟩

theorem Found.add_cases (c : Conf) (x : Found) : ((∃ d ∈ x.list, ∃ σ m, ConvexPentagons.same d c σ m = true) ∧ Found.add c x = x) ∨
    (Found.add c x).ok = false ∨ ((Found.add c x).list = x.list.push c ∧ (Found.add c x).ok = x.ok) := by
  unfold Found.add
  rcases canon c with ⟨key, σ, m⟩
  simp only
  split
  · split_ifs with h
    · exact Or.inl ⟨Found.has_same h, rfl⟩
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem add_keep {n : ℕ} (c : Conf) (x : Found) (h : Holds ι N T n x) : Holds ι N T n (Found.add c x) := by
  rcases Found.add_cases c x with ⟨_, e⟩ | e | ⟨e1, e2⟩
  · rw [e]; exact h
  · exact Or.inl e
  · rcases h with h | ⟨d, hd, h⟩
    · exact Or.inl (e2.trans h)
    · exact Or.inr ⟨d, by rw [e1]; exact Array.mem_push_of_mem _ hd, h⟩

theorem add_find {n : ℕ} {c : Conf} (A : Alive ι N T c) (hn : c.n = n) (x : Found) : Holds ι N T n (Found.add c x) := by
  rcases Found.add_cases c x with ⟨⟨d, hd, σ, m, h⟩, e⟩ | e | ⟨e1, e2⟩
  · rw [e]
    obtain ⟨h1, h2⟩ := A.same h
    exact Or.inr ⟨d, hd, h2, by rw [← h1, hn]⟩
  · exact Or.inl e
  · exact Or.inr ⟨c, by rw [e1]; exact Array.mem_push_self, A, hn⟩

theorem level_find {n : ℕ} {L : Array Conf} (hn2 : 2 ≤ n) (hN : n < N) (h : ∃ c ∈ L, Alive ι N T c ∧ c.n = n) :
    Holds ι N T (n + 1) (level T N L) := by
  have keep : ∀ (c : Conf) (x : Found), Holds ι N T (n + 1) x → Holds ι N T (n + 1) (expand T N Found.add Found.fail c x) :=
    fun c x => expand_keep (fun c x => add_keep c x) (fun _ => Or.inl rfl) c x
  have key : ∀ (l : List Conf) (x : Found), ((∃ c ∈ l, Alive ι N T c ∧ c.n = n) ∨ Holds ι N T (n + 1) x) →
      Holds ι N T (n + 1) (l.foldl (fun x c => expand T N Found.add Found.fail c x) x) := by
    intro l
    induction l with
    | nil => rintro x (⟨c, hc, _⟩ | h)
             · simp at hc
             · exact h
    | cons d l ih =>
      rintro x (⟨c, hc, A, hcn⟩ | h)
      · rcases List.mem_cons.mp hc with rfl | hc
        · refine ih _ (Or.inr ?_)
          obtain ⟨s, O, O', F, f, R, H⟩ := A
          refine expand_find (fun c x => add_keep c x) (fun _ => Or.inl rfl) R O (by omega) (by omega) H ?_ x
          intro c' F' f' R' hF' H' x
          exact add_find ⟨s, O, O', F', f', R', H'⟩ (by rw [← R'.card, hF', hcn]) x
        · exact ih _ (Or.inl ⟨c, hc, A, hcn⟩)
      · exact ih _ (Or.inr (keep d x h))
  unfold level
  rw [← Array.foldl_toList]
  obtain ⟨c, hc, h⟩ := h
  exact key _ _ (Or.inl ⟨c, by simpa using hc, h⟩)

theorem search_none : ∀ (k n : ℕ) (L : Array Conf), search T N k L = true → 2 ≤ n → n + k = N →
    ¬ ∃ c ∈ L, Alive ι N T c ∧ c.n = n
  | 0, n, L, h, _, _ => by
    rintro ⟨c, hc, _⟩
    simp only [search, Array.isEmpty_iff] at h
    subst h; simp at hc
  | k + 1, n, L, h, h2, hN => by
    intro H
    simp only [search, Bool.and_eq_true] at h
    rcases level_find h2 (by omega) H with e | e
    · rw [h.1] at e; exact absurd e (by decide)
    · exact search_none k (n + 1) _ h.2 (by omega) (by omega) e

/-- Three points. -/
theorem start_alive (O : Orient s) (O' : Orient (Flip s)) {F : Finset ι} (hF : F.card = 3) (H : Reach s N T F) :
    Alive ι N T start ∧ start.n = 3 := by
  refine ⟨?_, rfl⟩
  have h5 : F.powersetCard 5 = ∅ := powersetCard_eq_empty.mpr (by omega)
  have key : ∀ a b c : ι, a ≠ b → a ≠ c → b ≠ c → F = {a, b, c} → s a b c = true → Alive ι N T start := by
    intro a b c hab hac hbc e h
    have h1 : s b c a = true := by rw [O.rot]; exact h
    have h2 : s c a b = true := by rw [O.rot]; exact h1
    have g0 : s b a c = false := by rw [O.swap _ _ _ hab hac hbc, h]; rfl
    have g1 : s c b a = false := by rw [O.swap _ _ _ hbc hab.symm hac.symm, h1]; rfl
    have g2 : s a c b = false := by rw [O.swap _ _ _ hac.symm hbc.symm hab, h2]; rfl
    refine ⟨s, O, O', F, fun i => match i with | 0 => a | 1 => b | _ => c, ⟨?_, ?_, ?_, ?_, ?_⟩, H⟩
    · intro i hi j hj
      change i < 3 at hi; change j < 3 at hj
      interval_cases i <;> interval_cases j <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    · rw [e]; ext x
      simp only [mem_image, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        change i < 3 at hi
        interval_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩]
    · intro i hi j hj hij x
      change i < 3 at hi; change j < 3 at hj
      by_cases hx : x < 3
      · interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | skip
        all_goals interval_cases x <;> simp [start, Conf.P, h, h1, h2, g0, g1, g2] <;> decide
      · have : start.P i j < 2 ^ 3 := by interval_cases i <;> interval_cases j <;> decide
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        have : ¬ x < start.n := hx
        simp [this]
    · intro i hi
      change i < 3 at hi
      have : ∀ q, degree s F q = 0 := fun q => by unfold degree; rw [h5]; simp
      rw [this]; interval_cases i <;> rfl
    · rw [total_eq_zero (by omega)]; rfl
  obtain ⟨a, b, c, hab, hac, hbc, e⟩ := card_eq_three.mp hF
  cases h : s a b c
  · refine key b a c hab.symm hbc hac (by rw [e, insert_comm]) ?_
    rw [O.swap _ _ _ hab hac hbc, h]; rfl
  · exact key a b c hab hac hbc e h

end ConvexPentagons
