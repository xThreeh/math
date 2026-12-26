import BanLinial.Patterns

/-!
# The same search with fewer large numbers

A set of words of length `W` is a number of `2 ^ W` bits, and a kernel keeps every value it meets. Here a round
of the search is a list of closed entries, so that each mask is evaluated once, and a step makes few new values.
-/

namespace BanLinial

/-- The codes of length `n` whose digit `j` is zero. -/
def low : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, j => cond (Nat.beq j n) (mask.full n) (low n j ||| low n j <<< 2 ^ n)

/-- The codes in `N` whose digit `e` agrees with the set `G`. -/
def fit (W G N e : Nat) : Nat := (low W e ^^^ G) &&& N

def fill (s A : Nat) : Nat := A ||| A <<< s

/-- The digit `j` becomes free. -/
def free (W j A : Nat) : Nat := fill (2 ^ j) ((A ||| A >>> 2 ^ j) &&& low W j)

/-- One place forward: the rule at the digits of the entry, and then its first digit becomes free. -/
def step (W G N : Nat) (r : Nat × List Nat) (A : Nat) : Nat :=
  free W r.1 (r.2.foldl (fun A e => A &&& fit W G N e) A)

/-- What the step at the place `x` does. -/
def entry (W : Nat) (T : List (List Nat)) (x : Nat) : Nat × List Nat :=
  (x % W, (T.getD (x % W) []).map fun e => (x + e) % W)

def walk (W : Nat) (T : List (List Nat)) : Nat → Nat → List (Nat × List Nat)
  | 0, _ => []
  | n + 1, x => entry W T x :: walk W T n (x + 1)

/-- No code survives the steps of the list. -/
def ends (W G N : Nat) : List (Nat × List Nat) → Nat → Bool
  | [], A => Nat.beq A 0
  | r :: l, A => Nat.beq A 0 || ends W G N l (step W G N r A)

/-- One round, together with the windows that just left a constant one. -/
def tour (W G N : Nat) : List (Nat × List Nat) → Nat → Nat
  | [], A => A
  | r :: l, A => tour W G N l (step W G N r A ||| flips W r.1)

/-- In one round from `A` no window becomes constant, and the codes at the end are in `B`. -/
def holds (W G N B : Nat) : List (Nat × List Nat) → Nat → Bool
  | [], A => Nat.beq (A ||| B) B
  | r :: l, A => Nat.beq (step W G N r A &&& flat W) 0 && holds W G N B l (step W G N r A ||| flips W r.1)

theorem low_bit : ∀ n j w, j < n → (low n j).testBit w = (decide (w < 2 ^ n) && !w.testBit j) := by
  intro n
  induction n with
  | zero => intro j w h; omega
  | succ n ih =>
    intro j w hj
    have hp : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ ..
    by_cases e : j = n
    · subst e
      have r : Nat.beq j j = true := Nat.beq_refl j
      simp only [low, r, Bool.cond_true, full_bit]
      by_cases hw : w < 2 ^ (j + 1)
      · rw [lt_pow_succ_bit hw]
        by_cases c : 2 ^ j ≤ w
        · have : ¬ w < 2 ^ j := by omega
          simp [c, this]
        · have : w < 2 ^ j := by omega
          simp [c, this, hw]
      · have : ¬ w < 2 ^ j := by omega
        simp [this, hw]
    · have r : Nat.beq j n = false := by
        cases c : Nat.beq j n
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true c) e
      simp only [low, r, Bool.cond_false, Nat.testBit_or, testBit_shl]
      rw [ih j (w - 2 ^ n) (by omega), ih j w (by omega)]
      by_cases c : 2 ^ n ≤ w
      · rw [bit_sub c (by omega)]
        have a : ¬ w < 2 ^ n := by omega
        by_cases hw : w < 2 ^ (n + 1)
        · have : w - 2 ^ n < 2 ^ n := by omega
          simp [a, c, hw, this]
        · have : ¬ w - 2 ^ n < 2 ^ n := by omega
          simp [a, hw, this]
      · have a : w < 2 ^ n := by omega
        have : w < 2 ^ (n + 1) := by omega
        simp [a, c, this]

theorem fit_mem {W G N e w : Nat} (he : e < W) (hw : w < 2 ^ W) (hN : N.testBit w = true)
    (h : w.testBit e = G.testBit w) : (fit W G N e).testBit w = true := by
  simp only [fit, Nat.testBit_and, Nat.testBit_xor, low_bit W e w he, hw, hN, ← h]
  cases w.testBit e <;> rfl

/-- Two codes that agree outside the digit `j`. -/
theorem free_mem {W j A w w' : Nat} (hj : j < W) (hw' : w' < 2 ^ W) (ha : A.testBit w = true)
    (h : ∀ i, i ≠ j → w'.testBit i = w.testBit i) : (free W j A).testBit w' = true := by
  have base : ∀ u, u < 2 ^ W → u.testBit j = false → (∀ i, i ≠ j → u.testBit i = w.testBit i) →
      ((A ||| A >>> 2 ^ j) &&& low W j).testBit u = true := by
    intro u hu h0 hh
    have m : (A ||| A >>> 2 ^ j).testBit u = true := by
      rw [Nat.testBit_or, Nat.testBit_shiftRight]
      cases c : w.testBit j
      · have : u = w := Nat.eq_of_testBit_eq fun i => by
          by_cases e : i = j
          · rw [e, h0, c]
          · exact hh i e
        rw [this, ha]; rfl
      · obtain ⟨c1, c2, c3⟩ := clear c
        have : u = w - 2 ^ j := Nat.eq_of_testBit_eq fun i => by
          by_cases e : i = j
          · rw [e, h0, c2]
          · rw [hh i e, c3 i e]
        rw [this, show 2 ^ j + (w - 2 ^ j) = w by omega, ha]; simp
    rw [Nat.testBit_and, m, low_bit W j u hj, h0]; simp [hu]
  rw [free, fill, Nat.testBit_or, testBit_shl]
  cases c : w'.testBit j
  · rw [base w' hw' c h]; rfl
  · obtain ⟨c1, c2, c3⟩ := clear c
    rw [base (w' - 2 ^ j) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hw') c2 (fun i hi => by rw [c3 i hi, h i hi])]
    simp [c1]

theorem fits_mem {W G N w : Nat} (hw : w < 2 ^ W) (hN : N.testBit w = true) : ∀ (es : List Nat) (A : Nat),
    (∀ e, e ∈ es → e < W ∧ w.testBit e = G.testBit w) → A.testBit w = true →
    (es.foldl (fun A e => A &&& fit W G N e) A).testBit w = true := by
  intro es
  induction es with
  | nil => intro A _ h; exact h
  | cons e es ih =>
    intro A h ha
    have := h e (by simp)
    exact ih _ (fun e' he' => h e' (by simp [he'])) (by
      rw [Nat.testBit_and, ha, fit_mem this.1 hw hN this.2]; rfl)

theorem step_mem {W θ G N : Nat} {T : List (List Nat)} {q x A w w' : Nat} {b : Nat → Bool} (hW : 0 < W) (hG : Level W θ G)
    (h : Rule W W θ T b) (hx : W ≤ W * q + x) (h1 : Win W b (W * q + x) w) (h2 : Win W b (W * q + x + 1) w')
    (hN : N.testBit w = true) (ha : A.testBit w = true) : (step W G N (entry W T x) A).testBit w' = true := by
  have rx : (W * q + x) % W = x % W := Nat.mul_add_mod _ _ _
  refine free_mem (w := w) (Nat.mod_lt _ hW) h2.1 (fits_mem h1.1 hN _ _ ?_ ha) ?_
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    refine ⟨Nat.mod_lt _ hW, ?_⟩
    obtain ⟨r1, r2⟩ := h _ hx e' (by rw [rx]; exact he')
    have := h1.2 (W * q + x + e') (by omega) (by omega)
    rw [Nat.add_assoc, Nat.mul_add_mod, ← Nat.add_assoc] at this
    rw [this, hG]
    rw [win_count h1] at r2
    rw [Bool.eq_iff_iff, r2]
    simp [h1.1]
  · intro i hi
    by_cases c : i < W
    · obtain ⟨y, y1, y2, y3⟩ := place (W * q + x) i c
      have : y ≠ W * q + x := by intro e; rw [e, rx] at y3; exact hi y3.symm
      have a1 := h1.2 y y1 y2
      have a2 := h2.2 y (by omega) (by omega)
      rw [y3] at a1 a2
      rw [a1, a2]
    · rw [high h1.1 (by omega), high h2.1 (by omega)]

/-- The codes that are not constant. -/
def rest (W : Nat) : Nat := mask.full W ^^^ flat W

theorem rest_mem {W w : Nat} (hw : w < 2 ^ W) (h0 : w ≠ 0) (h1 : w ≠ 2 ^ W - 1) : (rest W).testBit w = true := by
  have a : (mask.full W).testBit w = true := by simp [full_bit, hw]
  have b := drop_mem a h0 h1
  rw [drop, Nat.testBit_xor, Nat.testBit_and, a] at b
  rw [rest, Nat.testBit_xor, a]
  simpa using b

theorem ends_sound {W θ G : Nat} {T : List (List Nat)} {q : Nat} {b : Nat → Bool} (hW : 0 < W) (hG : Level W θ G)
    (h : Rule W W θ T b) : ∀ n x A w, W ≤ W * q + x → (∀ y, W ≤ y → Mixed W b y) → Win W b (W * q + x) w →
    A.testBit w = true → ends W G (rest W) (walk W T n x) A = false := by
  intro n
  have nz : ∀ A w, A.testBit w = true → Nat.beq A 0 = false := by
    intro A w ha
    cases c : Nat.beq A 0
    · rfl
    · rw [Nat.eq_of_beq_eq_true c] at ha; simp at ha
  induction n with
  | zero => intro x A w _ _ _ ha; exact nz A w ha
  | succ n ih =>
    intro x A w hx m h1 ha
    obtain ⟨w', h2⟩ := win_exists hW b (W * q + x + 1)
    obtain ⟨c0, c1⟩ := mixed_code hW h1 (m _ hx)
    simp only [walk, ends, nz A w ha, Bool.false_or]
    exact ih (x + 1) _ w' (by omega) m h2 (step_mem hW hG h hx h1 h2 (rest_mem h1.1 c0 c1) ha)

theorem tour_succ (W G N : Nat) (T : List (List Nat)) : ∀ n x A, tour W G N (walk W T (n + 1) x) A =
    step W G N (entry W T (x + n)) (tour W G N (walk W T n x) A) ||| flips W ((x + n) % W) := by
  intro n
  induction n with
  | zero => intro x A; rfl
  | succ n ih =>
    intro x A
    rw [walk, tour, ih, show x + 1 + n = x + (n + 1) by omega]
    rfl

theorem holds_spec {W G N B : Nat} {T : List (List Nat)} : ∀ n x A, holds W G N B (walk W T n x) A = true →
    (∀ j, j < n → step W G N (entry W T (x + j)) (tour W G N (walk W T j x) A) &&& flat W = 0) ∧
    tour W G N (walk W T n x) A ||| B = B := by
  intro n
  induction n with
  | zero => intro x A h; exact ⟨fun j hj => by omega, Nat.eq_of_beq_eq_true h⟩
  | succ n ih =>
    intro x A h
    simp only [walk, holds, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ih _ _ h.2
    refine ⟨fun j hj => ?_, h2⟩
    cases j with
    | zero => exact Nat.eq_of_beq_eq_true h.1
    | succ j => rw [show x + (j + 1) = x + 1 + j by omega]; exact h1 j (by omega)

/-- Once a word leaves a constant window it never has another one. -/
theorem never_back {W θ G B : Nat} {T : List (List Nat)} {b : Nat → Bool} (hW : 0 < W) (hG : Level W θ G)
    (h : Rule W W θ T b) (hs : holds W G (mask.full W) B (walk W T W 0) B = true) {x : Nat} {c : Bool} (hx : W ≤ x)
    (e : ∀ i, i < W → b (x + i) = c) (hc : b (x + W) = !c) :
    ∀ m c', ¬ ∀ i, i < W → b (x + 1 + (m + 1) + i) = c' := by
  obtain ⟨s1, s2⟩ := holds_spec _ _ _ hs
  have all : ∀ {z w}, Win W b z w → (mask.full W).testBit w = true := by
    intro z w hw; rw [full_bit]; simp [hw.1]
  -- the code of each later window is in the set of its phase
  have inv : ∀ m, ∃ q r w, r < W ∧ x + 1 + m = W * q + r ∧ Win W b (x + 1 + m) w ∧
      (tour W G (mask.full W) (walk W T r 0) B).testBit w = true := by
    have wrap : ∀ z q r w, r < W → z = W * q + r → Win W b (z + 1) w →
        (tour W G (mask.full W) (walk W T (r + 1) 0) B).testBit w = true →
        ∃ q r w, r < W ∧ z + 1 = W * q + r ∧ Win W b (z + 1) w ∧ (tour W G (mask.full W) (walk W T r 0) B).testBit w = true := by
      intro z q r w hr hz hw hb
      by_cases g : r + 1 = W
      · refine ⟨q + 1, 0, w, hW, by rw [Nat.mul_add]; omega, hw, ?_⟩
        rw [g] at hb
        show B.testBit w = true
        rw [← s2, Nat.testBit_or, hb]; rfl
      · exact ⟨q, r + 1, w, by omega, by omega, hw, hb⟩
    intro m
    induction m with
    | zero =>
      obtain ⟨w, hw⟩ := win_exists hW b (x + 1)
      refine wrap x (x / W) (x % W) w (Nat.mod_lt _ hW) (Nat.div_add_mod x W).symm hw ?_
      have f := flips_mem hW hw e hc
      rw [tour_succ, Nat.testBit_or, Nat.zero_add]
      rw [flips] at f
      simp only [flips, Nat.mod_mod, f, Bool.or_true]
    | succ m ih =>
      obtain ⟨q, r, w, hr, hz, hw, hb⟩ := ih
      obtain ⟨w', hw'⟩ := win_exists hW b (x + 1 + m + 1)
      refine wrap _ q r w' hr hz hw' ?_
      rw [tour_succ, Nat.testBit_or, Nat.zero_add]
      have f := all hw
      rw [hz] at hw hw'
      rw [step_mem hW hG h (by omega) hw hw' f hb]; rfl
  intro m c' hcon
  obtain ⟨q, r, w, hr, hz, hw, hb⟩ := inv m
  obtain ⟨w', hw'⟩ := win_exists hW b (x + 1 + m + 1)
  have fl := flat_code c' hw' (by intro i hi; exact hcon i hi)
  have f := all hw
  rw [hz] at hw hw'
  have mem := step_mem hW hG h (by omega) hw hw' f hb
  have z := s1 r hr
  rw [Nat.zero_add] at z
  have : (step W G (mask.full W) (entry W T r) (tour W G (mask.full W) (walk W T r 0) B) &&& flat W).testBit w' = true := by
    rw [Nat.testBit_and, mem, fl, flat_bit]; rfl
  rw [z] at this; simp at this

/-- `rigid` from the two light computations. -/
theorem rigid_light {W θ G B k : Nat} {T : List (List Nat)} {b : Nat → Bool} {n : Nat} (hW : 0 < W) (hG : Level W θ G)
    (hd : ends W G (rest W) (walk W T k 0) (mask.full W) = true)
    (hs : holds W G (mask.full W) B (walk W T W 0) B = true)
    (h : Rule W W θ T b) (hn : 0 < n) (per : ∀ i, b (i + n) = b i) (x y : Nat) : b x = b y := by
  have perm : ∀ m i, b (i + m * n) = b i := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [Nat.succ_mul, ← Nat.add_assoc, per, ih]
  have far : ∀ z i, ∃ m, b (z + m) = b i := by
    intro z i
    refine ⟨i + z * n - z, ?_⟩
    have : z ≤ z * n := Nat.le_mul_of_pos_right z hn
    rw [show z + (i + z * n - z) = i + z * n by omega, perm]
  by_cases con : ∃ X c, W ≤ X ∧ ∀ i, i < W → b (X + i) = c
  · obtain ⟨X, c, hX, hc⟩ := con
    have all : ∀ m, b (X + m) = c := by
      intro m
      by_cases g : b (X + m) = c
      · exact g
      exfalso
      obtain ⟨t, t1, t2, t3⟩ := least (fun i => b i ≠ c) m X g
      have tz : X + W ≤ t := by
        rcases Nat.lt_or_ge t (X + W) with q | q
        · exact absurd (by rw [← hc (t - X) (by omega)]; congr 1; omega) t2
        · exact q
      have old : ∀ i, i < W → b (t - W + i) = c := by
        intro i hi
        have := t3 (t - W + i) (by omega) (by omega)
        simpa using this
      have new : b (t - W + W) = !c := by
        rw [show t - W + W = t by omega]
        cases c <;> cases hb : b t <;> simp_all
      refine never_back hW hG h hs (by omega) old new (2 * n - 2) c fun i hi => ?_
      rw [show t - W + 1 + (2 * n - 2 + 1) + i = t - W + i + 2 * n by omega, perm]
      exact old i hi
    obtain ⟨m, hm⟩ := far X x
    obtain ⟨m', hm'⟩ := far X y
    rw [← hm, ← hm', all, all]
  · exfalso
    obtain ⟨w, hw⟩ := win_exists hW b (W * 1 + 0)
    have := ends_sound (q := 1) hW hG h k 0 (mask.full W) w (by omega) ?_ hw (by rw [full_bit]; simp [hw.1])
    · rw [hd] at this; cases this
    · intro z hz c
      apply Classical.byContradiction
      intro no
      apply con
      refine ⟨z, !c, hz, fun i hi => ?_⟩
      have : b (z + i) ≠ c := fun q => no ⟨i, hi, q⟩
      cases c <;> cases hb : b (z + i) <;> simp_all

end BanLinial
