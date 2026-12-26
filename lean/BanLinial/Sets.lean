import BanLinial.Arcs

/-!
A faster search. A set of words of `W` letters is one number whose binary digit `w` says whether the
word with code `w` is in the set. The letter at position `y` is the digit `y mod W` of the code, so
moving the window one place changes one digit of the code, and it is a few operations on the number.
-/

namespace BanLinial

/-- The codes below `2 ^ n` whose digit `j` is one. -/
def mask : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, j => if j = n then full n <<< 2 ^ n else mask n j ||| mask n j <<< 2 ^ n
where
  /-- All the codes below `2 ^ n`. -/
  full : Nat → Nat
  | 0 => 1
  | n + 1 => full n ||| full n <<< 2 ^ n

/-- Entry `t` holds the codes below `2 ^ n` with at least `t` ones, for `t ≤ θ`. -/
def many (θ : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate θ 0
  | n + 1 => List.zipWith (fun a b => a ||| b <<< 2 ^ n) (many θ n) ((many θ n).headD 0 :: many θ n)

theorem lt_pow_succ_bit {w n : Nat} (h : w < 2 ^ (n + 1)) : w.testBit n = decide (2 ^ n ≤ w) := by
  rw [Nat.pow_succ] at h
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases c : 2 ^ n ≤ w
  · have : w / 2 ^ n = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [this, c]
  · have : w / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
    simp [this, c]

theorem bit_sub {w n j : Nat} (h : 2 ^ n ≤ w) (hj : j < n) : (w - 2 ^ n).testBit j = w.testBit j := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.testBit_two_pow_add_gt hj]

theorem testBit_shl (a s w : Nat) : (a <<< s).testBit w = (decide (s ≤ w) && a.testBit (w - s)) := by
  rw [Nat.testBit_shiftLeft]

theorem full_bit : ∀ n w, (mask.full n).testBit w = decide (w < 2 ^ n) := by
  intro n
  induction n with
  | zero => intro w; cases w <;> simp [mask.full, Nat.testBit_succ]
  | succ n ih =>
    intro w
    simp only [mask.full, Nat.testBit_or, testBit_shl, ih, Nat.pow_succ]
    by_cases a : w < 2 ^ n <;> by_cases c : 2 ^ n ≤ w <;> by_cases d : w - 2 ^ n < 2 ^ n <;>
      by_cases e : w < 2 ^ n * 2 <;> simp [a, c, d, e] <;> omega

theorem mask_bit : ∀ n j w, j < n → (mask n j).testBit w = (decide (w < 2 ^ n) && w.testBit j) := by
  intro n
  induction n with
  | zero => intro j w h; omega
  | succ n ih =>
    intro j w hj
    by_cases hw : w < 2 ^ (n + 1)
    · have hp := hw
      rw [Nat.pow_succ] at hp
      by_cases e : j = n
      · subst e
        rw [lt_pow_succ_bit hw]
        simp only [mask, if_true, testBit_shl, full_bit]
        by_cases c : 2 ^ j ≤ w
        · simp [c, hw]; omega
        · simp [c]
      · simp only [mask, e, if_false, Nat.testBit_or, testBit_shl]
        by_cases c : 2 ^ n ≤ w
        · rw [ih j (w - 2 ^ n) (by omega), ih j w (by omega), bit_sub c (by omega)]
          have : w - 2 ^ n < 2 ^ n := by omega
          have : ¬ w < 2 ^ n := by omega
          simp [*]
        · rw [ih j w (by omega)]
          have : w < 2 ^ n := by omega
          simp [*]
    · have hp := hw
      rw [Nat.pow_succ] at hp
      have a : ¬ w < 2 ^ n := by omega
      have b : ¬ w - 2 ^ n < 2 ^ n := by omega
      by_cases e : j = n
      · subst e; simp [mask, full_bit, hw, b]
      · simp only [mask, e, if_false, Nat.testBit_or, testBit_shl]
        rw [ih j (w - 2 ^ n) (by omega), ih j w (by omega)]
        simp [a, b, hw]

theorem many_spec (θ : Nat) : ∀ n t, t ≤ θ → ∃ a, (many θ n)[t]? = some a ∧
    ∀ w, a.testBit w = decide (w < 2 ^ n ∧ t ≤ cnt w.testBit n) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | zero => exact ⟨1, by simp [many], fun w => by cases w <;> simp [cnt, Nat.testBit_succ]⟩
    | succ t => exact ⟨0, by simp [many, List.getElem?_replicate]; omega, fun w => by simp [cnt]⟩
  | succ n ih =>
    intro t ht
    obtain ⟨a, ha, sa⟩ := ih t ht
    obtain ⟨c, hc, sc⟩ := ih (t - 1) (by omega)
    have second : ((many θ n).headD 0 :: many θ n)[t]? = some c := by
      cases t with
      | zero =>
        cases hm : many θ n with
        | nil => simp [hm] at hc
        | cons x l => simp [hm] at hc ⊢; exact hc
      | succ t => simpa using hc
    refine ⟨a ||| c <<< 2 ^ n, by rw [many, List.getElem?_zipWith, ha, second], ?_⟩
    intro w
    rw [Nat.testBit_or, testBit_shl, sa, sc]
    by_cases hw : w < 2 ^ (n + 1)
    · have hp := hw
      rw [Nat.pow_succ] at hp
      simp only [cnt, lt_pow_succ_bit hw]
      by_cases g : 2 ^ n ≤ w
      · have e : cnt (w - 2 ^ n).testBit n = cnt w.testBit n := cnt_congr n fun i hi => bit_sub g hi
        have a1 : ¬ w < 2 ^ n := by omega
        have a2 : w - 2 ^ n < 2 ^ n := by omega
        rw [e]; simp [g, a1, a2, hw]
      · have a1 : w < 2 ^ n := by omega
        simp [g, a1, hw]
    · have hp := hw
      rw [Nat.pow_succ] at hp
      have a1 : ¬ w < 2 ^ n := by omega
      have a2 : ¬ w - 2 ^ n < 2 ^ n := by omega
      simp [a1, a2, hw]

/-! ### The steps on sets -/

/-- Keep the codes whose digit `e` agrees with the set `G`. -/
def keep (W G A e : Nat) : Nat := A ^^^ (A &&& (mask W e ^^^ G))

/-- The digit `j` becomes free. -/
def loose (W j A : Nat) : Nat :=
  let lo := (A ||| A >>> 2 ^ j) ^^^ ((A ||| A >>> 2 ^ j) &&& mask W j)
  lo ||| lo <<< 2 ^ j

/-- The two constant codes. -/
def flat (W : Nat) : Nat := 1 ||| 1 <<< (2 ^ W - 1)

/-- Remove the two constant codes. -/
def drop (W A : Nat) : Nat := A ^^^ (A &&& flat W)

/-- The rule at the vertices whose arc is the window at `x`, and then one place forward. -/
def move (W G : Nat) (T : List (List Nat)) (x A : Nat) : Nat :=
  loose W (x % W) (((T.getD (x % W) []).map fun e => (x + e) % W).foldl (keep W G) A)

/-- No code survives `n` moves without being constant at some moment. -/
def dies (W G : Nat) (T : List (List Nat)) : Nat → Nat → Nat → Bool
  | 0, _, A => Nat.beq A 0
  | n + 1, x, A => Nat.beq A 0 || dies W G T n (x + 1) (move W G T x (drop W A))

/-- The codes one place after a constant window, when the new letter differs. -/
def flips (W x : Nat) : Nat := 1 <<< 2 ^ (x % W) ||| 1 <<< (2 ^ W - 1 - 2 ^ (x % W))

/-- After `n` moves from `A` at place `x`, together with the windows that just left a constant one,
no window is constant and the codes are in `B`. -/
def stays (W G : Nat) (T : List (List Nat)) (B : Nat) : Nat → Nat → Nat → Bool
  | 0, _, A => Nat.beq (A ||| B) B
  | n + 1, x, A =>
    Nat.beq (move W G T x A &&& flat W) 0 && stays W G T B n (x + 1) (move W G T x A ||| flips W x)

def grow (W G : Nat) (T : List (List Nat)) : Nat → Nat → Nat → Nat
  | 0, _, A => A
  | n + 1, x, A => grow W G T n (x + 1) (move W G T x A ||| flips W x)

theorem keep_mem {W G A e w : Nat} (he : e < W) (hw : w < 2 ^ W) (ha : A.testBit w = true)
    (h : w.testBit e = G.testBit w) : (keep W G A e).testBit w = true := by
  simp [keep, Nat.testBit_xor, Nat.testBit_and, mask_bit W e w he, hw, ha, h]

theorem drop_mem {W A w : Nat} (ha : A.testBit w = true) (h0 : w ≠ 0) (h1 : w ≠ 2 ^ W - 1) :
    (drop W A).testBit w = true := by
  have : (flat W).testBit w = false := by
    simp only [flat, Nat.testBit_or, testBit_shl, Bool.or_eq_false_iff]
    constructor
    · cases w with
      | zero => exact absurd rfl h0
      | succ w => simp [Nat.testBit_succ]
    · by_cases c : 2 ^ W - 1 ≤ w
      · obtain ⟨u, hu⟩ : ∃ u, w - (2 ^ W - 1) = u + 1 := ⟨w - (2 ^ W - 1) - 1, by omega⟩
        rw [hu]; simp [Nat.testBit_succ]
      · simp [c]
  simp [drop, Nat.testBit_xor, Nat.testBit_and, ha, this]

theorem clear {w j : Nat} (h : w.testBit j = true) : 2 ^ j ≤ w ∧ (w - 2 ^ j).testBit j = false ∧
    ∀ i, i ≠ j → (w - 2 ^ j).testBit i = w.testBit i := by
  have le : 2 ^ j ≤ w := Nat.ge_two_pow_of_testBit h
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  have hu : u.testBit j = false := by rw [Nat.testBit_two_pow_add_eq] at h; simpa using h
  refine ⟨le, hu, ?_⟩
  intro i hi
  rcases Nat.lt_or_ge i j with c | c
  · rw [Nat.testBit_two_pow_add_gt c]
  · obtain ⟨k, rfl⟩ : ∃ k, i = j + (1 + k) := ⟨i - j - 1, by omega⟩
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, Nat.pow_add, Nat.pow_one,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_div_left _ (Nat.two_pow_pos j)]
    rw [Nat.testBit_eq_decide_div_mod_eq] at hu
    simp only [decide_eq_false_iff_not] at hu
    rw [show u / 2 ^ j / 2 = (u / 2 ^ j).succ / 2 by omega]

/-- Two codes that agree outside the digit `j`. -/
theorem loose_mem {W j A w w' : Nat} (hj : j < W) (hw' : w' < 2 ^ W) (ha : A.testBit w = true)
    (h : ∀ i, i ≠ j → w'.testBit i = w.testBit i) : (loose W j A).testBit w' = true := by
  -- the code with digit `j` equal to zero is in the lower half
  have low : ∀ u, u < 2 ^ W → u.testBit j = false → (∀ i, i ≠ j → u.testBit i = w.testBit i) →
      ((A ||| A >>> 2 ^ j) ^^^ ((A ||| A >>> 2 ^ j) &&& mask W j)).testBit u = true := by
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
    rw [Nat.testBit_xor, Nat.testBit_and, m, mask_bit W j u hj, h0]; simp
  simp only [loose, Nat.testBit_or, testBit_shl]
  cases c : w'.testBit j
  · rw [low w' hw' c h]; rfl
  · obtain ⟨c1, c2, c3⟩ := clear c
    rw [low (w' - 2 ^ j) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hw') c2 (fun i hi => by rw [c3 i hi, h i hi])]
    simp [c1]

/-! ### Windows of a word -/

/-- `w` is the code of the window of `b` at `x`. -/
def Win (W : Nat) (b : Nat → Bool) (x w : Nat) : Prop :=
  w < 2 ^ W ∧ ∀ y, x ≤ y → y < x + W → w.testBit (y % W) = b y

theorem place {W : Nat} (x i : Nat) (hi : i < W) : ∃ y, x ≤ y ∧ y < x + W ∧ y % W = i := by
  have e := Nat.div_add_mod x W
  have l := Nat.mod_lt x (show 0 < W by omega)
  by_cases c : x % W ≤ i
  · refine ⟨W * (x / W) + i, by omega, by omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · refine ⟨W * (x / W + 1) + i, by rw [Nat.mul_add]; omega, by rw [Nat.mul_add]; omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem digits (g : Nat → Bool) : ∀ n, ∃ w, w < 2 ^ n ∧ ∀ i, i < n → w.testBit i = g i := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨w, hw, h⟩ := ih
    cases c : g n
    · refine ⟨w, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      by_cases e : i = n
      · rw [e, c, Nat.testBit_lt_two_pow hw]
      · exact h i (by omega)
    · refine ⟨2 ^ n + w, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      by_cases e : i = n
      · rw [e, c, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hw]; rfl
      · rw [Nat.testBit_two_pow_add_gt (by omega), h i (by omega)]

theorem win_exists {W : Nat} (hW : 0 < W) (b : Nat → Bool) (x : Nat) : ∃ w, Win W b x w := by
  obtain ⟨w, hw, h⟩ := digits (fun i => b (x + (i + W - x % W) % W)) W
  refine ⟨w, hw, fun y h1 h2 => ?_⟩
  rw [h _ (Nat.mod_lt _ hW)]
  show b (x + (y % W + W - x % W) % W) = b y
  congr 1
  rw [dmod hW (by omega), show y + W - x = (y - x) + W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem win_count {W : Nat} {b : Nat → Bool} {x w : Nat} (h : Win W b x w) :
    cnt b (x + W) = cnt b x + cnt w.testBit W := by
  have a := cnt_window (p := fun y => w.testBit (y % W)) (n := W) (by intro i; simp [Nat.add_mod_right]) x
  have c : cnt (fun y => w.testBit (y % W)) W = cnt w.testBit W :=
    cnt_congr W fun i hi => by simp [Nat.mod_eq_of_lt hi]
  have d := cnt_add (fun y => w.testBit (y % W)) x W
  have e : cnt (fun i => w.testBit ((x + i) % W)) W = cnt (fun i => b (x + i)) W :=
    cnt_congr W fun i hi => h.2 (x + i) (by omega) (by omega)
  rw [cnt_add b x W]
  omega

theorem high {W w i : Nat} (hw : w < 2 ^ W) (hi : W ≤ i) : w.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hi))

/-- `G` is the set of the codes with at least `θ` ones. -/
def Level (W θ G : Nat) : Prop := ∀ w, G.testBit w = decide (w < 2 ^ W ∧ θ ≤ cnt w.testBit W)

theorem fold_mem {W G w : Nat} (hw : w < 2 ^ W) : ∀ (es : List Nat) (A : Nat), (∀ e, e ∈ es → e < W ∧ w.testBit e = G.testBit w) →
    A.testBit w = true → (es.foldl (keep W G) A).testBit w = true := by
  intro es
  induction es with
  | nil => intro A _ h; exact h
  | cons e es ih =>
    intro A h ha
    have := h e (by simp)
    exact ih _ (fun e' he' => h e' (by simp [he'])) (keep_mem this.1 hw ha this.2)

theorem move_mem {W θ G : Nat} {T : List (List Nat)} {q x A w w' : Nat} {b : Nat → Bool} (hW : 0 < W) (hG : Level W θ G) (h : Rule W W θ T b)
    (hx : W ≤ W * q + x) (h1 : Win W b (W * q + x) w) (h2 : Win W b (W * q + x + 1) w') (ha : A.testBit w = true) :
    (move W G T x A).testBit w' = true := by
  have rx : (W * q + x) % W = x % W := Nat.mul_add_mod _ _ _
  refine loose_mem (w := w) (Nat.mod_lt _ hW) h2.1 (fold_mem h1.1 _ _ ?_ ha) ?_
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

/-- The window of `b` at `x` has both letters. -/
def Mixed (W : Nat) (b : Nat → Bool) (x : Nat) : Prop := ∀ c, ∃ i, i < W ∧ b (x + i) = c

theorem flat_code {W : Nat} {b : Nat → Bool} {x w : Nat} (c : Bool) (h : Win W b x w)
    (e : ∀ i, i < W → b (x + i) = c) : w = if c = true then 2 ^ W - 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · obtain ⟨y, y1, y2, y3⟩ := place x i hi
    have a := h.2 y y1 y2
    have d := e (y - x) (by omega)
    rw [show x + (y - x) = y by omega] at d
    rw [← y3, a, d, y3]
    cases c <;> simp [Nat.testBit_two_pow_sub_one, hi]
  · rw [high h.1 (by omega)]
    cases c <;> simp [Nat.testBit_two_pow_sub_one, hi]

theorem mixed_code {W : Nat} {b : Nat → Bool} {x w : Nat} (hW : 0 < W) (h : Win W b x w) (m : Mixed W b x) :
    w ≠ 0 ∧ w ≠ 2 ^ W - 1 := by
  constructor
  · intro e
    obtain ⟨i, hi, hb⟩ := m true
    have := h.2 (x + i) (by omega) (by omega)
    rw [e, hb] at this; simp at this
  · intro e
    obtain ⟨i, hi, hb⟩ := m false
    have := h.2 (x + i) (by omega) (by omega)
    rw [e, hb, Nat.testBit_two_pow_sub_one] at this
    simp [Nat.mod_lt _ hW] at this

theorem dies_sound {W θ G : Nat} {T : List (List Nat)} {q : Nat} {b : Nat → Bool} (hW : 0 < W) (hG : Level W θ G) (h : Rule W W θ T b) :
    ∀ n x A w, W ≤ W * q + x → (∀ y, W ≤ y → Mixed W b y) → Win W b (W * q + x) w → A.testBit w = true →
    dies W G T n x A = false := by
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
    simp only [dies, nz A w ha, Bool.false_or]
    exact ih (x + 1) _ w' (by omega) m h2 (move_mem hW hG h hx h1 h2 (drop_mem ha c0 c1))

/-! ### After a constant window -/

theorem grow_succ (W G : Nat) (T : List (List Nat)) : ∀ n x A,
    grow W G T (n + 1) x A = move W G T (x + n) (grow W G T n x A) ||| flips W (x + n) := by
  intro n
  induction n with
  | zero => intro x A; rfl
  | succ n ih =>
    intro x A
    rw [grow, ih, show x + 1 + n = x + (n + 1) by omega]
    rfl

theorem stays_spec {W G : Nat} {T : List (List Nat)} {B : Nat} : ∀ n x A, stays W G T B n x A = true →
    (∀ j, j < n → move W G T (x + j) (grow W G T j x A) &&& flat W = 0) ∧ grow W G T n x A ||| B = B := by
  intro n
  induction n with
  | zero => intro x A h; exact ⟨fun j hj => by omega, Nat.eq_of_beq_eq_true h⟩
  | succ n ih =>
    intro x A h
    simp only [stays, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ih _ _ h.2
    refine ⟨fun j hj => ?_, h2⟩
    cases j with
    | zero => exact Nat.eq_of_beq_eq_true h.1
    | succ j => rw [show x + (j + 1) = x + 1 + j by omega]; exact h1 j (by omega)

theorem flat_bit (W : Nat) (c : Bool) : (flat W).testBit (if c = true then 2 ^ W - 1 else 0) = true := by
  cases c <;> simp [flat]

theorem flips_mem {W : Nat} {b : Nat → Bool} {x w : Nat} {c : Bool} (hW : 0 < W) (h : Win W b (x + 1) w)
    (e : ∀ i, i < W → b (x + i) = c) (hc : b (x + W) = !c) : (flips W x).testBit w = true := by
  have hm := Nat.mod_lt x hW
  have lt : 2 ^ (x % W) < 2 ^ W := Nat.pow_lt_pow_right (by omega) hm
  have bits : ∀ i, i < W → w.testBit i = (if i = x % W then !c else c) := by
    intro i hi
    obtain ⟨y, y1, y2, y3⟩ := place (x + 1) i hi
    have a := h.2 y y1 y2
    rw [y3] at a
    rw [a]
    by_cases g : y = x + W
    · rw [g, Nat.add_mod_right] at y3
      rw [g, hc]; simp [y3]
    · have : i ≠ x % W := by
        intro q
        have e1 := Nat.div_add_mod x W
        have e2 := Nat.div_add_mod y W
        have lo : x / W ≤ y / W := Nat.div_le_div_right (by omega)
        have hi' : y / W < x / W + 1 := by
          rcases Nat.lt_or_ge (y / W) (x / W + 1) with r | r
          · exact r
          · have := Nat.mul_le_mul_left W r
            rw [Nat.mul_add] at this; omega
        have : y / W = x / W := by omega
        rw [this] at e2; omega
      have d := e (y - x) (by omega)
      rw [show x + (y - x) = y by omega] at d
      simp [this, d]
  have self : ∀ z, w = z → (1 <<< z).testBit w = true := by intro z hz; simp [hz]
  simp only [flips, Nat.testBit_or, Bool.or_eq_true]
  cases c
  · left
    apply self
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < W
    · rw [bits i hi, Nat.testBit_two_pow]
      by_cases g : i = x % W
      · simp [g]
      · simp [g, Ne.symm g]
    · rw [high h.1 (by omega), high lt (by omega)]
  · right
    apply self
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 2 ^ W - 1 - 2 ^ (x % W) = 2 ^ W - (2 ^ (x % W) + 1) by omega, Nat.testBit_two_pow_sub_succ lt]
    by_cases hi : i < W
    · rw [bits i hi, Nat.testBit_two_pow]
      by_cases g : i = x % W
      · simp [g]
      · simp [g, Ne.symm g, hi]
    · rw [high h.1 (by omega)]; simp [hi]

/-- Once a word leaves a constant window it never has another one. -/
theorem never_again {W θ G B : Nat} {T : List (List Nat)} {b : Nat → Bool} (hW : 0 < W) (hG : Level W θ G)
    (h : Rule W W θ T b) (hs : stays W G T B W 0 B = true) {x : Nat} {c : Bool} (hx : W ≤ x)
    (e : ∀ i, i < W → b (x + i) = c) (hc : b (x + W) = !c) :
    ∀ m c', ¬ ∀ i, i < W → b (x + 1 + (m + 1) + i) = c' := by
  obtain ⟨s1, s2⟩ := stays_spec _ _ _ hs
  -- the code of each later window is in the set of its phase
  have inv : ∀ m, ∃ q r w, r < W ∧ x + 1 + m = W * q + r ∧ Win W b (x + 1 + m) w ∧ (grow W G T r 0 B).testBit w = true := by
    have wrap : ∀ z q r w, r < W → z = W * q + r → Win W b (z + 1) w → (grow W G T (r + 1) 0 B).testBit w = true →
        ∃ q r w, r < W ∧ z + 1 = W * q + r ∧ Win W b (z + 1) w ∧ (grow W G T r 0 B).testBit w = true := by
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
      rw [grow_succ, Nat.testBit_or, Nat.zero_add]
      rw [flips] at f
      simp only [flips, Nat.mod_mod, f, Bool.or_true]
    | succ m ih =>
      obtain ⟨q, r, w, hr, hz, hw, hb⟩ := ih
      obtain ⟨w', hw'⟩ := win_exists hW b (x + 1 + m + 1)
      refine wrap _ q r w' hr hz hw' ?_
      rw [grow_succ, Nat.testBit_or, Nat.zero_add]
      rw [hz] at hw hw'
      rw [move_mem hW hG h (by omega) hw hw' hb]; rfl
  intro m c' hcon
  obtain ⟨q, r, w, hr, hz, hw, hb⟩ := inv m
  obtain ⟨w', hw'⟩ := win_exists hW b (x + 1 + m + 1)
  have fl := flat_code c' hw' (by intro i hi; exact hcon i hi)
  rw [hz] at hw hw'
  have mem := move_mem hW hG h (by omega) hw hw' hb
  have z := s1 r hr
  rw [Nat.zero_add] at z
  have : (move W G T r (grow W G T r 0 B) &&& flat W).testBit w' = true := by
    rw [Nat.testBit_and, mem, fl, flat_bit]; rfl
  rw [z] at this; simp at this

/-- The two finite computations force every periodic word that obeys the rule to be constant. -/
theorem rigid {W θ G B k : Nat} {T : List (List Nat)} {b : Nat → Bool} {n : Nat} (hW : 0 < W) (hG : Level W θ G)
    (hd : dies W G T k 0 (mask.full W) = true) (hs : stays W G T B W 0 B = true)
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
      refine never_again hW hG h hs (by omega) old new (2 * n - 2) c fun i hi => ?_
      rw [show t - W + 1 + (2 * n - 2 + 1) + i = t - W + i + 2 * n by omega, perm]
      exact old i hi
    obtain ⟨m, hm⟩ := far X x
    obtain ⟨m', hm'⟩ := far X y
    rw [← hm, ← hm', all, all]
  · exfalso
    obtain ⟨w, hw⟩ := win_exists hW b (W * 1 + 0)
    have := dies_sound (q := 1) hW hG h k 0 (mask.full W) w (by omega) ?_ hw (by rw [full_bit]; simp [hw.1])
    · rw [hd] at this; cases this
    · intro z hz c
      apply Classical.byContradiction
      intro no
      apply con
      refine ⟨z, !c, hz, fun i hi => ?_⟩
      have : b (z + i) ≠ c := fun q => no ⟨i, hi, q⟩
      cases c <;> cases hb : b (z + i) <;> simp_all

theorem level_many (θ W : Nat) : Level W θ ((many θ W).getD θ 0) := by
  obtain ⟨a, h1, h2⟩ := many_spec θ W θ (Nat.le_refl _)
  intro w
  rw [List.getD_eq_getElem?_getD, h1]
  exact h2 w

end BanLinial
