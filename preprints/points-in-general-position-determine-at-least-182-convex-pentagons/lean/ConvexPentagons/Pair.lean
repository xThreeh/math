import ConvexPentagons.Cost
import ConvexPentagons.Rep
import ConvexPentagons.Solver

/-!
The program's count of a segment is at most the number of convex pentagons that the segment sees.
-/
open Finset
namespace ConvexPentagons

/-! ### Masks -/

theorem mb_even (v a x : UInt64) (f t : ℕ) : mb (even v a x) f t = (mb v f t && (mb a f t == mb x f t)) := by
  simp only [even, mb_or, mb_and, mb_xor]
  cases mb v f t <;> cases mb a f t <;> cases mb x f t <;> rfl

theorem toNat_small {A : ℕ} (h : A < 65536) : A.toUInt64.toNat = A := toUInt64_toNat (by omega)

theorem mb_const {A : ℕ} (h : A < 65536) {f t : ℕ} (hf : f < 4) (ht : t < 16) :
    mb (pack4 (fun _ => A.toUInt64) 0 4 0) f t = A.testBit t := by
  rw [mb_pack4 _ _ (fun _ => by rw [toNat_small h]; exact h) hf ht, toNat_small h]

theorem mb_inside (xs : Array ℕ) (A lo : ℕ) {f t : ℕ} (hf : f < 4) (ht : t < 16) :
    mb (inside xs A lo) f t = A.testBit (xs.getD (lo + f) 64) := by
  rw [inside, mb_pack4 _ _ _ hf ht]
  · cases h : A.testBit (xs.getD (lo + f) 64)
    · simp
    · rw [if_pos rfl]; interval_cases t <;> decide
  · intro i; split_ifs <;> decide

/-- Does the new point make a pentagon with the quadrilateral of `x` and `y`? -/
def hit (A B x y : ℕ) : Bool :=
  (A.testBit y && !A.testBit x && (B.testBit y == B.testBit x)) || ((A.testBit y == A.testBit x) && (!B.testBit y && B.testBit x))

theorem mb_low (xs : Array ℕ) (v0 v1 : UInt64) (l r L R : ℕ) {A B : ℕ} (hA : A < 65536) (hB : B < 65536) {f t : ℕ} (hf : f < 4) (ht : t < 16) :
    mb (((leftSide xs v0 v1 l r L R A).z0 &&& (rightSide xs v0 v1 B).o0) ||| ((leftSide xs v0 v1 l r L R A).o0 &&& (rightSide xs v0 v1 B).z0)) f t =
      (mb v0 f t && hit A B (xs.getD (0 + f) 64) t) := by
  simp only [leftSide, rightSide, mb_or, mb_and, mb_xor, mb_even, mb_const hA hf ht, mb_const hB hf ht, mb_inside _ _ _ hf ht, hit]
  cases mb v0 f t <;> cases A.testBit t <;> cases B.testBit t <;> cases A.testBit (xs.getD (0 + f) 64) <;>
    cases B.testBit (xs.getD (0 + f) 64) <;> rfl

theorem mb_high (xs : Array ℕ) (v0 v1 : UInt64) (l r L R : ℕ) {A B : ℕ} (hA : A < 65536) (hB : B < 65536) {f t : ℕ} (hf : f < 4) (ht : t < 16) :
    mb (((leftSide xs v0 v1 l r L R A).z1 &&& (rightSide xs v0 v1 B).o1) ||| ((leftSide xs v0 v1 l r L R A).o1 &&& (rightSide xs v0 v1 B).z1)) f t =
      (mb v1 f t && hit A B (xs.getD (4 + f) 64) t) := by
  simp only [leftSide, rightSide, mb_or, mb_and, mb_xor, mb_even, mb_const hA hf ht, mb_const hB hf ht, mb_inside _ _ _ hf ht, hit]
  cases mb v1 f t <;> cases A.testBit t <;> cases B.testBit t <;> cases A.testBit (xs.getD (4 + f) 64) <;>
    cases B.testBit (xs.getD (4 + f) 64) <;> rfl

theorem pop_two (w0 w1 : UInt64) {Q : ℕ → ℕ → Bool} (h0 : ∀ f < 4, ∀ t < 16, mb w0 f t = Q (0 + f) t)
    (h1 : ∀ f < 4, ∀ t < 16, mb w1 f t = Q (4 + f) t) :
    (pop w0).toNat + (pop w1).toNat = ((range 128).filter fun i => Q (i / 16) (i % 16) = true).card := by
  rw [pop_card, pop_card, card_filter, card_filter, card_filter, show (128 : ℕ) = 64 + 64 from rfl, sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_) <;> rw [mem_range] at hi
  · have := h0 (i / 16) (by omega) (i % 16) (by omega)
    rw [mb, show 16 * (i / 16) + i % 16 = i by omega, zero_add] at this
    rw [this]
  · have := h1 (i / 16) (by omega) (i % 16) (by omega)
    rw [mb, show 16 * (i / 16) + i % 16 = i by omega] at this
    rw [this, show (64 + i) / 16 = 4 + i / 16 by omega, show (64 + i) % 16 = i % 16 by omega]

/-! ### The names in `Conf.pair` -/

def Conf.xs (c : Conf) (l r : ℕ) : Array ℕ := ((List.range c.n).filter fun x => (c.P l r).testBit x).toArray
def Conf.g (c : Conf) (l r k : ℕ) : UInt64 :=
  if k < (c.xs l r).size then (without (c.P r ((c.xs l r).getD k 64) &&& c.P r l) (c.P l ((c.xs l r).getD k 64))).toUInt64 else 0
def Conf.ls (c : Conf) (l r A : ℕ) : Side :=
  leftSide (c.xs l r) (pack4 (c.g l r) 0 4 0) (pack4 (c.g l r) 4 4 0) l r (c.P l r) (c.P r l) A
def Conf.rs (c : Conf) (l r B : ℕ) : Side := rightSide (c.xs l r) (pack4 (c.g l r) 0 4 0) (pack4 (c.g l r) 4 4 0) B

theorem Conf.xs_mem (c : Conf) (l r : ℕ) {k : ℕ} (h : k < (c.xs l r).size) :
    (c.xs l r).getD k 64 < c.n ∧ (c.P l r).testBit ((c.xs l r).getD k 64) = true := by
  have e : (c.xs l r).getD k 64 = (c.xs l r)[k] := by simp [Array.getD, h]
  have m : (c.xs l r)[k] ∈ c.xs l r := Array.getElem_mem h
  rw [e]
  have m' : (c.xs l r)[k] ∈ (List.range c.n).filter fun x => (c.P l r).testBit x := by
    simpa only [Conf.xs, List.mem_toArray] using m
  rw [List.mem_filter, List.mem_range] at m'
  exact m'

theorem Conf.xs_inj (c : Conf) (l r : ℕ) {k k' : ℕ} (h : k < (c.xs l r).size) (h' : k' < (c.xs l r).size)
    (e : (c.xs l r).getD k 64 = (c.xs l r).getD k' 64) : k = k' := by
  have e1 : (c.xs l r).getD k 64 = (c.xs l r)[k] := by simp [Array.getD, h]
  have e2 : (c.xs l r).getD k' 64 = (c.xs l r)[k'] := by simp [Array.getD, h']
  rw [e1, e2] at e
  have hn : ((List.range c.n).filter fun x => (c.P l r).testBit x).Nodup := List.nodup_range.filter _
  have h1 : k < ((List.range c.n).filter fun x => (c.P l r).testBit x).length := by simpa only [Conf.xs, List.size_toArray] using h
  have h2 : k' < ((List.range c.n).filter fun x => (c.P l r).testBit x).length := by simpa only [Conf.xs, List.size_toArray] using h'
  exact (hn.getElem_inj_iff (hi := h1) (hj := h2)).mp (by simpa only [Conf.xs, List.getElem_toArray] using e)

/-! ### The count of a segment -/

variable {ι : Type*} [DecidableEq ι] {s : ι → ι → ι → Bool} {c : Conf} {F : Finset ι} {f : ℕ → ι}

/-- The bits of `A` are the points on the left of the line from `a` to the new point. -/
def Sees (s : ι → ι → ι → Bool) (c : Conf) (f : ℕ → ι) (p : ι) (a A : ℕ) : Prop :=
  ∀ x, A.testBit x = (decide (x < c.n ∧ x ≠ a) && s (f a) (f x) p)

theorem Sees.lt {p : ι} {a A : ℕ} (S : Sees s c f p a A) (hn : c.n ≤ 16) : A < 65536 := by
  refine lt_of_lt_of_le (Nat.lt_pow_two_of_testBit (n := c.n) _ fun i hi => ?_) (Nat.pow_le_pow_right (n := 2) (by norm_num) hn)
  rw [S]; simp; omega

theorem Rep.g_bit (R : Rep s c F f) (hn : c.n ≤ 16) {l r : ℕ} (hl : l < c.n) (hr : r < c.n) (h : l ≠ r) (k : ℕ) :
    (c.g l r k).toNat < 65536 ∧ ∀ y, (c.g l r k).toNat.testBit y = true →
      k < (c.xs l r).size ∧ y < c.n ∧ y ≠ l ∧ y ≠ r ∧ y ≠ (c.xs l r).getD k 64 ∧ (c.xs l r).getD k 64 < c.n ∧
      (c.xs l r).getD k 64 ≠ l ∧ (c.xs l r).getD k 64 ≠ r ∧ Diag s (f l) (f r) (f ((c.xs l r).getD k 64)) (f y) := by
  by_cases hk : k < (c.xs l r).size
  · obtain ⟨h1, h2⟩ := c.xs_mem l r hk
    generalize e : (c.xs l r).getD k 64 = x at h1 h2 ⊢
    rw [R.pos l hl r hr h] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨_, h3, h4⟩, h5⟩ := h2
    have hb : ∀ y, (without (c.P r x &&& c.P r l) (c.P l x)).testBit y =
        (((decide (y < c.n ∧ y ≠ r ∧ y ≠ x) && s (f r) (f x) (f y)) && (decide (y < c.n ∧ y ≠ r ∧ y ≠ l) && s (f r) (f l) (f y))) &&
          !(decide (y < c.n ∧ y ≠ l ∧ y ≠ x) && s (f l) (f x) (f y))) := by
      intro y
      rw [testBit_without, Nat.testBit_and, R.pos r hr x h1 (Ne.symm h4), R.pos r hr l hl (Ne.symm h), R.pos l hl x h1 (Ne.symm h3)]
    have hlt : without (c.P r x &&& c.P r l) (c.P l x) < 65536 := by
      refine lt_of_lt_of_le (Nat.lt_pow_two_of_testBit (n := c.n) _ fun i hi => ?_) (Nat.pow_le_pow_right (n := 2) (by norm_num) hn)
      rw [hb, show decide (i < c.n ∧ i ≠ r ∧ i ≠ x) = false by simp; omega]; simp
    have hg : c.g l r k = (without (c.P r x &&& c.P r l) (c.P l x)).toUInt64 := by rw [Conf.g, if_pos hk, e]
    rw [hg, toNat_small hlt]
    refine ⟨hlt, fun y hy => ?_⟩
    rw [hb] at hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hy
    obtain ⟨⟨⟨⟨y1, y2, y3⟩, y4⟩, ⟨_, _, y5⟩, y6⟩, y7⟩ := hy
    refine ⟨hk, y1, y5, y2, y3, h1, h3, h4, h5, y6, y4, ?_⟩
    rcases y7 with y7 | y7
    · exact absurd ⟨y1, y5, y3⟩ y7
    · exact y7
  · have hg : c.g l r k = 0 := by rw [Conf.g, if_neg hk]
    rw [hg]; simp

variable {p : ι} {l r A B : ℕ}

theorem Rep.hits_le (R : Rep s c F f) (O : Orient s) (hn : c.n ≤ 16) (hp : p ∉ F) (hl : l < c.n) (hr : r < c.n) (h : l ≠ r)
    (SA : Sees s c f p l A) (SB : Sees s c f p r B) :
    ((range 128).filter fun i => ((c.g l r (i / 16)).toNat.testBit (i % 16) && hit A B ((c.xs l r).getD (i / 16) 64) (i % 16)) = true).card ≤
      (across s F p (f l) (f r)).card := by
  have hq : ∀ {i}, i < c.n → f i ≠ p := fun hi e => hp (e ▸ R.mem hi)
  refine card_le_card_of_injOn (fun i => {f l, f ((c.xs l r).getD (i / 16) 64), f r, f (i % 16), p}) ?_ ?_
  · intro i hi
    simp only [coe_filter, mem_range, Set.mem_setOf_eq, Bool.and_eq_true] at hi
    obtain ⟨_, h1, h2⟩ := hi
    obtain ⟨_, y1, y2, y3, y4, x1, x2, x3, hd⟩ := (R.g_bit hn hl hr h (i / 16)).2 _ h1
    beta_reduce
    generalize (c.xs l r).getD (i / 16) 64 = x at *
    generalize i % 16 = y at *
    have hc : ({f l, f x, f r, f y, p} : Finset ι).card = 5 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa using hq y1
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨R.ne hr y1 (Ne.symm y3), hq hr⟩
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨R.ne x1 hr x3, R.ne x1 y1 (Ne.symm y4), hq x1⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨R.ne hl x1 (Ne.symm x2), R.ne hl hr h, R.ne hl y1 (Ne.symm y2), hq hl⟩
    rw [mem_coe, mem_across]
    refine ⟨⟨?_, hc⟩, pent_of_seen O hc hd ?_, f x, f y, rfl, hd⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inr (R.mem hl), Or.inr (R.mem x1), Or.inr (R.mem hr), Or.inr (R.mem y1), Or.inl rfl]
    · have a1 := SA x; have a2 := SA y; have b1 := SB x; have b2 := SB y
      simp only [x1, x2, y1, y2, ne_eq, not_false_eq_true, and_self, decide_true, Bool.true_and] at a1 a2
      simp only [x1, x3, y1, y3, ne_eq, not_false_eq_true, and_self, decide_true, Bool.true_and] at b1 b2
      rw [hit, a1, a2, b1, b2] at h2
      revert h2
      cases s (f l) (f x) p <;> cases s (f l) (f y) p <;> cases s (f r) (f x) p <;> cases s (f r) (f y) p <;> simp
  · intro i hi j hj e
    simp only [coe_filter, mem_range, Set.mem_setOf_eq, Bool.and_eq_true] at hi hj
    obtain ⟨_, h1, _⟩ := hi
    obtain ⟨_, h2, _⟩ := hj
    obtain ⟨k1, y1, y2, y3, y4, x1, x2, x3, d1, d2, _, _⟩ := (R.g_bit hn hl hr h (i / 16)).2 _ h1
    obtain ⟨k2, v1, v2, v3, v4, u1, u2, u3, e1, e2, _, _⟩ := (R.g_bit hn hl hr h (j / 16)).2 _ h2
    simp only at e
    have hx : f ((c.xs l r).getD (i / 16) 64) ∈ ({f l, f ((c.xs l r).getD (j / 16) 64), f r, f (j % 16), p} : Finset ι) := by rw [← e]; simp
    have hy : f (i % 16) ∈ ({f l, f ((c.xs l r).getD (j / 16) 64), f r, f (j % 16), p} : Finset ι) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at hx hy
    have ex : (c.xs l r).getD (i / 16) 64 = (c.xs l r).getD (j / 16) 64 := by
      rcases hx with hx | hx | hx | hx | hx
      · exact absurd (R.inj _ x1 _ hl hx) x2
      · exact R.inj _ x1 _ u1 hx
      · exact absurd (R.inj _ x1 _ hr hx) x3
      · rw [hx, ← Bool.not_eq_false', ← O.swap (f l) (f r) _ (R.ne hl hr h) (R.ne hl v1 (Ne.symm v2)) (R.ne hr v1 (Ne.symm v3)), e2] at d1
        exact absurd d1 (by decide)
      · exact absurd hx (hq x1)
    have ey : i % 16 = j % 16 := by
      rcases hy with hy | hy | hy | hy | hy
      · exact absurd (R.inj _ y1 _ hl hy) y2
      · rw [hy, O.swap (f l) (f r) _ (R.ne hl hr h) (R.ne hl u1 (Ne.symm u2)) (R.ne hr u1 (Ne.symm u3)), e1] at d2
        exact absurd d2 (by decide)
      · exact absurd (R.inj _ y1 _ hr hy) y3
      · exact R.inj _ y1 _ v1 hy
      · exact absurd hy (hq y1)
    have := c.xs_inj l r k1 k2 ex
    omega

theorem Rep.mask (R : Rep s c F f) (O : Orient s) (hn : c.n ≤ 16) (hp : p ∉ F) (hl : l < c.n) (hr : r < c.n) (h : l ≠ r)
    (SA : Sees s c f p l A) (SB : Sees s c f p r B) : ((c.rs l r B).m &&& (c.ls l r A).k == (c.ls l r A).t) = true := by
  have hq : ∀ {i}, i < c.n → f i ≠ p := fun hi e => hp (e ▸ R.mem hi)
  have hlr := R.ne hl hr h
  have hAr : A.testBit r = s (f l) (f r) p := by rw [SA]; simp [hr, Ne.symm h]
  have hBl : B.testBit l = !s (f l) (f r) p := by rw [SB, O.swap _ _ _ hlr (hq hl) (hq hr)]; simp [hl, h]
  have hBlt := SB.lt hn
  have key : ∀ K t : ℕ, K < 65536 → t < 65536 → B &&& K = t → (B.toUInt64 &&& K.toUInt64 == t.toUInt64) = true := by
    intro K t hK ht e
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, toNat_small hBlt, toNat_small hK, toNat_small ht, e]
  have p16 : ∀ {K : ℕ}, (∀ i, c.n ≤ i → K.testBit i = false) → K < 65536 := fun hK =>
    lt_of_lt_of_le (Nat.lt_pow_two_of_testBit (n := c.n) _ fun i hi => hK i hi) (Nat.pow_le_pow_right (n := 2) (by norm_num) hn)
  simp only [Conf.rs, Conf.ls, leftSide, rightSide]
  by_cases b : A.testBit r = true
  · rw [if_pos b, if_pos b]
    have b' : s (f l) (f r) p = true := hAr ▸ b
    have bit : ∀ i, (without (c.P r l) A ||| 2 ^ l).testBit i =
        (((decide (i < c.n ∧ i ≠ r ∧ i ≠ l) && s (f r) (f l) (f i)) && !(decide (i < c.n ∧ i ≠ l) && s (f l) (f i) p)) || decide (l = i)) := by
      intro i; rw [Nat.testBit_or, testBit_without, testBit_pow, R.pos r hr l hl (Ne.symm h), SA]
    have := key (without (c.P r l) A ||| 2 ^ l) 0 (p16 fun i hi => by
      rw [bit, show decide (i < c.n ∧ i ≠ r ∧ i ≠ l) = false by simp; omega, show decide (l = i) = false by simp; omega]; rfl) (by norm_num) (by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, bit, Nat.zero_testBit]
      by_cases e : l = i
      · subst e; rw [hBl, b']; rfl
      · rw [SB]
        by_cases hi : i < c.n ∧ i ≠ r ∧ i ≠ l
        · obtain ⟨h1, h2, h3⟩ := hi
          cases g1 : s (f r) (f l) (f i)
          · simp [e]
          · cases g2 : s (f l) (f i) p
            · have g3 : s (f l) (f r) (f i) = false := by
                have := O.swap (f l) (f r) (f i) hlr (R.ne hl h1 e) (R.ne hr h1 (Ne.symm h2))
                rw [g1] at this; simpa using this.symm
              rw [right_of O (hq hl) (hq h1) (R.ne hl h1 e) b' g3 g2]; simp
            · simp [e, h1, h3]
        · rw [show decide (i < c.n ∧ i ≠ r ∧ i ≠ l) = false by simpa using hi]; simp [e])
    exact this
  · rw [if_neg b, if_neg b]
    have b' : s (f l) (f r) p = false := by rw [← hAr]; simpa using b
    have bit : ∀ i, ((A &&& c.P l r) ||| 2 ^ l).testBit i =
        (((decide (i < c.n ∧ i ≠ l) && s (f l) (f i) p) && (decide (i < c.n ∧ i ≠ l ∧ i ≠ r) && s (f l) (f r) (f i))) || decide (l = i)) := by
      intro i; rw [Nat.testBit_or, Nat.testBit_and, testBit_pow, R.pos l hl r hr h, SA]
    have hK : (A &&& c.P l r) ||| 2 ^ l < 65536 := p16 fun i hi => by
      rw [bit, show decide (i < c.n ∧ i ≠ l) = false by simp; omega, show decide (l = i) = false by simp; omega]; rfl
    refine key _ _ hK hK ?_
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, bit]
    by_cases e : l = i
    · subst e; rw [hBl, b']; simp
    · by_cases hi : i < c.n ∧ i ≠ l ∧ i ≠ r
      · obtain ⟨h1, h2, h3⟩ := hi
        cases g1 : s (f l) (f i) p
        · simp [e]
        · cases g2 : s (f l) (f r) (f i)
          · simp [e]
          · rw [SB, left_of O (hq hr) (hq hl) (hq h1) hlr (R.ne hr h1 (Ne.symm h3)) (R.ne hl h1 e) b' g2 g1]
            simp [h1, h3]
      · rw [show decide (i < c.n ∧ i ≠ l ∧ i ≠ r) = false by simpa using hi]; simp [e]

theorem count_lt {cap : UInt64} (h : cap.toNat ≤ 127) (a b : Side) : (count cap a b).toNat < 128 := by
  unfold count
  split_ifs
  · simp only
    split_ifs with g
    · have := UInt64.le_iff_toNat_le.mp g; omega
    · decide
  · decide

theorem Rep.count_le (R : Rep s c F f) (O : Orient s) (hn : c.n ≤ 16) (hp : p ∉ F) (hl : l < c.n) (hr : r < c.n) (h : l ≠ r)
    (SA : Sees s c f p l A) (SB : Sees s c f p r B) {cap : UInt64}
    (hcap : (across s F p (f l) (f r)).card ≤ cap.toNat ∨ cap.toNat = 127) :
    (ConvexPentagons.count cap (c.ls l r A) (c.rs l r B)).toNat ≤ (across s F p (f l) (f r)).card := by
  have hA := SA.lt hn
  have hB := SB.lt hn
  unfold ConvexPentagons.count
  rw [if_pos (R.mask O hn hp hl hr h SA SB)]
  have hg := fun k => (R.g_bit hn hl hr h k).1
  have key := pop_two (((c.ls l r A).z0 &&& (c.rs l r B).o0) ||| ((c.ls l r A).o0 &&& (c.rs l r B).z0))
    (((c.ls l r A).z1 &&& (c.rs l r B).o1) ||| ((c.ls l r A).o1 &&& (c.rs l r B).z1))
    (Q := fun k y => (c.g l r k).toNat.testBit y && hit A B ((c.xs l r).getD k 64) y)
    (fun i hi t ht => by rw [Conf.ls, Conf.rs, mb_low _ _ _ _ _ _ _ hA hB hi ht, mb_pack4 _ _ hg hi ht])
    (fun i hi t ht => by rw [Conf.ls, Conf.rs, mb_high _ _ _ _ _ _ _ hA hB hi ht, mb_pack4 _ _ hg hi ht])
  have le := R.hits_le O hn hp hl hr h SA SB
  rw [← key] at le
  have c128 : ∀ w : UInt64, (pop w).toNat ≤ 64 := fun w => by
    rw [pop_card]; exact (card_filter_le _ _).trans (by simp)
  have a1 := c128 (((c.ls l r A).z0 &&& (c.rs l r B).o0) ||| ((c.ls l r A).o0 &&& (c.rs l r B).z0))
  have a2 := c128 (((c.ls l r A).z1 &&& (c.rs l r B).o1) ||| ((c.ls l r A).o1 &&& (c.rs l r B).z1))
  simp only
  generalize (((c.ls l r A).z0 &&& (c.rs l r B).o0) ||| ((c.ls l r A).o0 &&& (c.rs l r B).z0)) = w0 at *
  generalize (((c.ls l r A).z1 &&& (c.rs l r B).o1) ||| ((c.ls l r A).o1 &&& (c.rs l r B).z1)) = w1 at *
  have e : (pop w0 + pop w1).toNat = (pop w0).toNat + (pop w1).toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  split_ifs with g
  · rw [e]; exact le
  · rw [UInt64.le_iff_toNat_le, e] at g
    change 127 ≤ _
    rcases hcap with h | h <;> omega

/-! ### Rows and columns -/

/-- What `Conf.pair` does with the counts. -/
def reduce (no : ℕ) (raw : Array Row) : Pair :=
  let ul := Row.of fun i => (raw.getD i full).min
  let r1 := tab no fun i => (raw.getD i full).sub (.splat (ul.at i))
  let ur := r1.foldl Row.inf full
  let r2 := tab no fun i => (r1.getD i full).sub ur
  ⟨r2, tab no fun j => .of fun i => (r2.getD i full).at j, ul, ur⟩

theorem foldl_inf : ∀ (L : List Row) (a : Row), a.Low → (∀ q ∈ L, q.Low) → (L.foldl Row.inf a).Low ∧
    ∀ j < 32, (L.foldl Row.inf a).v j ≤ a.v j ∧ ∀ q ∈ L, (L.foldl Row.inf a).v j ≤ q.v j
  | [], a, ha, _ => ⟨ha, fun j _ => ⟨le_rfl, fun q hq => absurd hq (by simp)⟩⟩
  | b :: L, a, ha, hL => by
    have hb := hL b (by simp)
    obtain ⟨h1, h2⟩ := foldl_inf L (a.inf b) (Row.low_inf ha hb) fun q hq => hL q (by simp [hq])
    refine ⟨h1, fun j hj => ?_⟩
    obtain ⟨h3, h4⟩ := h2 j hj
    rw [Row.inf_v ha hb hj] at h3
    refine ⟨h3.trans (min_le_left _ _), fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h3.trans (min_le_right _ _)
    · exact h4 q hq

theorem reduce_spec {no : ℕ} (hno : no ≤ 32) {raw : Array Row} (h : ∀ i, (raw.getD i full).Low) :
    (reduce no raw).ul.Low ∧ (reduce no raw).ur.Low ∧ (∀ i, ((reduce no raw).rows.getD i full).Low) ∧
    (∀ j, ((reduce no raw).cols.getD j full).Low) ∧ ∀ i < no, ∀ j < no,
      (reduce no raw).ul.v i + (reduce no raw).ur.v j + ((reduce no raw).rows.getD i full).v j = (raw.getD i full).v j ∧
      ((reduce no raw).cols.getD j full).v i = ((reduce no raw).rows.getD i full).v j := by
  have hm : ∀ i, (raw.getD i full).min.toNat < 256 := fun i => lt_trans (Row.min_le (h i)).1 (by norm_num)
  have ulv : ∀ i < 32, (reduce no raw).ul.v i = (raw.getD i full).min.toNat := fun i hi => Row.of_v _ hm hi
  have ulL : (reduce no raw).ul.Low := Row.low_of fun i hi => by rw [ulv i hi]; exact (Row.min_le (h i)).1
  let r1 : ℕ → Row := fun i => (raw.getD i full).sub (.splat (raw.getD i full).min)
  have r1L : ∀ i, (r1 i).Low := fun i => (Row.lower (h i)).1
  have e1 : (tab no fun i => (raw.getD i full).sub (.splat ((reduce no raw).ul.at i))) = tab no r1 := by
    unfold tab
    refine congrArg Array.ofFn (funext fun i => ?_)
    have : (reduce no raw).ul.at i.val = (raw.getD i.val full).min := by
      rw [← UInt64.toNat_inj, Row.at_toNat _ (by omega), ulv _ (by omega)]
    exact congrArg (fun m => (raw.getD i.val full).sub (.splat m)) this
  have eur : (reduce no raw).ur = (List.ofFn fun i : Fin no => r1 i.val).foldl Row.inf full := by
    change (tab no fun i => (raw.getD i full).sub (.splat ((reduce no raw).ul.at i))).foldl Row.inf full = _
    rw [e1, ← Array.foldl_toList]; simp [tab]
  obtain ⟨u1, u2⟩ := foldl_inf (List.ofFn fun i : Fin no => r1 i.val) full Row.low_full (by
    intro q hq; rw [List.mem_ofFn] at hq; obtain ⟨i, rfl⟩ := hq; exact r1L _)
  rw [← eur] at u1 u2
  have ule : ∀ i < no, ∀ j < 32, (reduce no raw).ur.v j ≤ (r1 i).v j := fun i hi j hj =>
    (u2 j hj).2 _ (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩)
  have rowsv : ∀ i, (reduce no raw).rows.getD i full = if i < no then (r1 i).sub (reduce no raw).ur else full := by
    intro i
    change (tab no fun i => ((tab no fun i => (raw.getD i full).sub (.splat ((reduce no raw).ul.at i))).getD i full).sub
      (reduce no raw).ur).getD i full = _
    rw [e1, tab_get]
    by_cases hi : i < no
    · rw [if_pos hi, if_pos hi, tab_get, if_pos hi]
    · rw [if_neg hi, if_neg hi]
  have rowsL : ∀ i, ((reduce no raw).rows.getD i full).Low := by
    intro i; rw [rowsv]
    split_ifs with hi
    · exact Row.low_sub (r1L i) (ule i hi)
    · exact Row.low_full
  have atlt : ∀ j < 32, ∀ i, (((reduce no raw).rows.getD i full).at j).toNat < 256 := fun j hj i => by
    rw [Row.at_toNat _ hj]; exact lt_trans (Row.v_lt (rowsL i) hj) (by norm_num)
  have colsv : ∀ j, (reduce no raw).cols.getD j full = if j < no then .of fun i => ((reduce no raw).rows.getD i full).at j else full := by
    intro j
    change (tab no fun j => .of fun i => ((reduce no raw).rows.getD i full).at j).getD j full = _
    rw [tab_get]
  refine ⟨ulL, u1, rowsL, fun j => ?_, fun i hi j hj => ⟨?_, ?_⟩⟩
  · rw [colsv]
    split_ifs with hj
    · exact Row.low_of fun i hi => by
        rw [Row.of_v _ (atlt j (by omega)) hi, Row.at_toNat _ (by omega)]; exact Row.v_lt (rowsL i) (by omega)
    · exact Row.low_full
  · obtain ⟨a1, a2⟩ := (Row.lower (h i)).2 j (by omega)
    have a3 := ule i hi j (by omega)
    rw [ulv i (by omega), rowsv, if_pos hi, Row.sub_v (ule i hi) (by omega)]
    have : (r1 i).v j = (raw.getD i full).v j - (raw.getD i full).min.toNat := a2
    omega
  · rw [colsv, if_pos hj, Row.of_v _ (atlt j (by omega)) (by omega), Row.at_toNat _ (by omega)]

theorem getD_map {α β : Type} (a : Array α) (g : α → β) {i : ℕ} (h : i < a.size) (d : α) (e : β) : (a.map g).getD i e = g (a.getD i d) := by
  simp [Array.getD, h]

/-- The counts of all the positions. -/
def Conf.raw (c : Conf) (ops : Array (Array ℕ)) (cap : UInt64) (l r : ℕ) : Array Row :=
  tab (2 * (c.n - 1)) fun i => Row.of fun j => if j < 2 * (c.n - 1) then
    count cap (((ops.getD l #[]).map (c.ls l r)).getD i default) (((ops.getD r #[]).map (c.rs l r)).getD j default) else 127

theorem Conf.pair_eq (c : Conf) (ops : Array (Array ℕ)) (cap : UInt64) (l r : ℕ) :
    c.pair ops cap l r = reduce (2 * (c.n - 1)) (c.raw ops cap l r) := rfl

theorem pair_spec (c : Conf) {ops : Array (Array ℕ)} {cap : UInt64} (hcap : cap.toNat ≤ 127) (hn : c.n ≤ 16) (l r : ℕ) :
    (c.pair ops cap l r).ul.Low ∧ (c.pair ops cap l r).ur.Low ∧ (∀ i, ((c.pair ops cap l r).rows.getD i full).Low) ∧
    (∀ j, ((c.pair ops cap l r).cols.getD j full).Low) ∧
    ((ops.getD l #[]).size = 2 * (c.n - 1) → (ops.getD r #[]).size = 2 * (c.n - 1) → ∀ i < 2 * (c.n - 1), ∀ j < 2 * (c.n - 1),
      (c.pair ops cap l r).ul.v i + (c.pair ops cap l r).ur.v j + ((c.pair ops cap l r).rows.getD i full).v j =
        (count cap (c.ls l r ((ops.getD l #[]).getD i 0)) (c.rs l r ((ops.getD r #[]).getD j 0))).toNat ∧
      ((c.pair ops cap l r).cols.getD j full).v i = ((c.pair ops cap l r).rows.getD i full).v j) := by
  have hg : ∀ i j, (if j < 2 * (c.n - 1) then
      count cap (((ops.getD l #[]).map (c.ls l r)).getD i default) (((ops.getD r #[]).map (c.rs l r)).getD j default) else 127).toNat < 128 := by
    intro i j; split_ifs
    · exact count_lt hcap _ _
    · decide
  have hraw : ∀ i, ((c.raw ops cap l r).getD i full).Low := by
    intro i
    rw [Conf.raw, tab_get]
    split_ifs
    · exact Row.low_of fun j hj => by rw [Row.of_v _ (fun j => lt_trans (hg i j) (by norm_num)) hj]; exact hg i j
    · exact Row.low_full
  obtain ⟨h1, h2, h3, h4, h5⟩ := reduce_spec (no := 2 * (c.n - 1)) (by omega) hraw
  rw [Conf.pair_eq]
  refine ⟨h1, h2, h3, h4, fun hl hr i hi j hj => ?_⟩
  obtain ⟨h6, h7⟩ := h5 i hi j hj
  refine ⟨?_, h7⟩
  rw [h6, Conf.raw, tab_get, if_pos hi, Row.of_v _ (fun j => lt_trans (hg i j) (by norm_num)) (by omega), if_pos hj,
    getD_map _ _ (by omega) 0, getD_map _ _ (by omega) 0]

end ConvexPentagons
