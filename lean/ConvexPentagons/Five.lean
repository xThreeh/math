import ConvexPentagons.Chain

/-!
Facts about the orientations of five points, checked on the ten bits that describe them.
-/
open Finset
namespace ConvexPentagons

/-- The number with these ten bits. -/
def ten (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℕ :=
  b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
    16 * (b4.toNat + 2 * b5.toNat + 4 * b6.toNat + 8 * b7.toNat + 16 * b8.toNat + 32 * b9.toNat)

theorem ten_bits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, let m := ten b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
    m < 1024 ∧ m.testBit 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧ m.testBit 3 = b3 ∧ m.testBit 4 = b4 ∧
      m.testBit 5 = b5 ∧ m.testBit 6 = b6 ∧ m.testBit 7 = b7 ∧ m.testBit 8 = b8 ∧ m.testBit 9 = b9 := by decide +kernel

section
variable {ι : Type*} {s : ι → ι → ι → Bool}

/-- The orientations of five points as a number. -/
def code (s : ι → ι → ι → Bool) (x : ℕ → ι) : ℕ :=
  ten (s (x 0) (x 1) (x 2)) (s (x 0) (x 1) (x 3)) (s (x 0) (x 2) (x 3)) (s (x 1) (x 2) (x 3)) (s (x 0) (x 1) (x 4))
    (s (x 0) (x 2) (x 4)) (s (x 1) (x 2) (x 4)) (s (x 0) (x 3) (x 4)) (s (x 1) (x 3) (x 4)) (s (x 2) (x 3) (x 4))

theorem code_lt (s : ι → ι → ι → Bool) (x : ℕ → ι) : code s x < 1024 := (ten_bits _ _ _ _ _ _ _ _ _ _).1

theorem code_bit (s : ι → ι → ι → Bool) (x : ℕ → ι) {i j k : ℕ} (h : i < j) (h' : j < k) (hk : k < 5) :
    (code s x).testBit (place i j k) = s (x i) (x j) (x k) := by
  obtain ⟨_, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ten_bits (s (x 0) (x 1) (x 2)) (s (x 0) (x 1) (x 3))
    (s (x 0) (x 2) (x 3)) (s (x 1) (x 2) (x 3)) (s (x 0) (x 1) (x 4)) (s (x 0) (x 2) (x 4)) (s (x 1) (x 2) (x 4))
    (s (x 0) (x 3) (x 4)) (s (x 1) (x 3) (x 4)) (s (x 2) (x 3) (x 4))
  interval_cases k <;> interval_cases j <;> interval_cases i <;> assumption

theorem code_look (O : Orient s) {x : ℕ → ι} (hx : ∀ i < 5, ∀ j < 5, x i = x j → i = j) {i j k : ℕ} (hi : i < 5) (hj : j < 5)
    (hk : k < 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : look (code s x) i j k = s (x i) (x j) (x k) := by
  have n1 : x i ≠ x j := fun e => hij (hx _ hi _ hj e)
  have n2 : x i ≠ x k := fun e => hik (hx _ hi _ hk e)
  have n3 : x j ≠ x k := fun e => hjk (hx _ hj _ hk e)
  unfold look
  split_ifs with a b c b c
  · exact code_bit s x a b hk
  · rw [code_bit s x c (by omega) hj, ← O.swap (x i) (x k) (x j) n2 n1 n3.symm]
    exact (O.rot _ _ _).symm
  · rw [code_bit s x (show k < i by omega) a hj]
    exact (O.rot _ _ _).symm
  · rw [code_bit s x (show j < i by omega) b hk]
    exact (O.swap _ _ _ n1.symm n3 n2).symm
  · rw [code_bit s x c (by omega) hi]
    exact O.rot _ _ _
  · rw [code_bit s x (show k < j by omega) (by omega) hi, ← O.swap (x k) (x j) (x i) n3.symm n2.symm n1.symm]
    exact O.rot _ _ _

/-- The properties of the orientations of five points in the plane that are used. -/
def valid (m : ℕ) : Bool :=
  let r := List.range 5
  (r.all fun a => r.all fun b => r.all fun x => r.all fun p => a == b || a == x || a == p || b == x || b == p || x == p ||
    !(look m a b p && look m b x p && look m x a p) || look m a b x) &&
  (r.all fun t => r.all fun p => r.all fun q => r.all fun u => r.all fun v => t == p || t == q || t == u || t == v || p == q ||
    p == u || p == v || q == u || q == v || u == v ||
    !(look m t q p && look m t q u && look m t q v && look m t p u && look m t u v) || look m t p v)

theorem code_valid (O : Orient s) {x : ℕ → ι} (hx : ∀ i < 5, ∀ j < 5, x i = x j → i = j) : valid (code s x) = true := by
  have L := fun {i j k} => code_look O hx (i := i) (j := j) (k := k)
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · intro a ha b hb y hy p hp
    by_contra h
    simp only [not_or, Bool.not_eq_false, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    rw [L ha hb hp h1 h3 h5, L hb hy hp h4 h5 h6, L hy ha hp (Ne.symm h2) h6 h3] at h7
    rw [L ha hb hy h1 h2 h4] at h8
    exact h8 (O.inside _ _ _ _ h7.1.1 h7.1.2 h7.2)
  · intro t ht p hp q hq u hu v hv
    by_contra h
    simp only [not_or, Bool.not_eq_false, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, g⟩, g'⟩ := h
    rw [L ht hq hp h2 h1 (Ne.symm h5), L ht hq hu h2 h3 h8, L ht hq hv h2 h4 h9, L ht hp hu h1 h3 h6, L ht hu hv h3 h4 h10] at g
    rw [L ht hp hv h1 h4 h7] at g'
    exact g' (O.trans _ _ _ _ _ g.1.1.1.1 g.1.1.1.2 g.1.1.2 g.1.2 g.2)

theorem mem_orders {l : List ℕ} : l ∈ orders ↔ ∃ a b c d e, l = [a, b, c, d, e] ∧ (a < 5 ∧ b < 5 ∧ c < 5 ∧ d < 5 ∧ e < 5) ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  simp only [orders, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, h⟩
    split_ifs at h with g
    · exact ⟨a, b, c, d, e, by simpa using h, ⟨ha, hb, hc, hd, he⟩, g⟩
    · simp at h
  · rintro ⟨a, b, c, d, e, h, ⟨ha, hb, hc, hd, he⟩, g⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, e, he, by rw [if_pos g]; simpa using h⟩

variable [DecidableEq ι]

theorem code_pent (O : Orient s) {x : ℕ → ι} (hx : ∀ i < 5, ∀ j < 5, x i = x j → i = j) :
    isPent (code s x) = true ↔ Pent s {x 0, x 1, x 2, x 3, x 4} := by
  have hs : ({x 0, x 1, x 2, x 3, x 4} : Finset ι) = (range 5).image x := by
    ext y; simp only [mem_insert, mem_singleton, mem_image, mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩, ⟨3, by norm_num, rfl⟩, ⟨4, by norm_num, rfl⟩]
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp
  have hc : ((range 5).image x).card = 5 := by
    rw [card_image_of_injOn]
    · simp
    · intro i hi j hj e; exact hx i (by simpa using hi) j (by simpa using hj) e
  have L := fun {i j k} => code_look O hx (i := i) (j := j) (k := k)
  rw [hs, isPent, List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨a, b, c, d, e, rfl, ⟨ha, hb, hc', hd, he⟩, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := mem_orders.mp hl
    simp only [cornerBits, Bool.and_eq_true] at h
    refine ⟨hc, x a, x b, x c, x d, x e, ?_, ?_⟩
    · have : (range 5) = {a, b, c, d, e} := by
        symm
        apply eq_of_subset_of_card_le
        · intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; omega
        · rw [card_insert_of_notMem (by simp [n1, n2, n3, n4]), card_insert_of_notMem (by simp [n5, n6, n7]),
            card_insert_of_notMem (by simp [n8, n9]), card_insert_of_notMem (by simp [n10])]; simp
      rw [this]; simp [image_insert]
    · rw [L ha hb hc' n1 n2 n5, L ha hb hd n1 n3 n6, L ha hb he n1 n4 n7, L ha hc' hd n2 n3 n8, L ha hc' he n2 n4 n9,
        L ha hd he n3 n4 n10, L hb hc' hd n5 n6 n8, L hb hc' he n5 n7 n9, L hb hd he n6 n7 n10, L hc' hd he n8 n9 n10] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h0⟩ := h
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h0⟩
  · rintro ⟨_, a, b, c, d, e, hT, h⟩
    have hm : ∀ y ∈ ({a, b, c, d, e} : Finset ι), ∃ i < 5, x i = y := by
      intro y hy; rw [← hT] at hy; simpa using hy
    obtain ⟨a, ha, rfl⟩ := hm a (by simp)
    obtain ⟨b, hb, rfl⟩ := hm b (by simp)
    obtain ⟨c, hc', rfl⟩ := hm c (by simp)
    obtain ⟨d, hd, rfl⟩ := hm d (by simp)
    obtain ⟨e, he, rfl⟩ := hm e (by simp)
    rw [hT] at hc
    have n : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e) ∧ (c ≠ d ∧ c ≠ e) ∧ d ≠ e := by
      have h4 : ∀ p q r t : ι, ({p, q, r, t} : Finset ι).card ≤ 4 := fun _ _ _ _ => card_le_four
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> rintro rfl
      · have := h4 (x a) (x c) (x d) (x e); simp only [insert_idem] at hc; omega
      · have := h4 (x b) (x a) (x d) (x e); rw [show ({x a, x b, x a, x d, x e} : Finset ι) = {x b, x a, x d, x e} by ext; simp <;> tauto] at hc; omega
      · have := h4 (x b) (x c) (x a) (x e); rw [show ({x a, x b, x c, x a, x e} : Finset ι) = {x b, x c, x a, x e} by ext; simp <;> tauto] at hc; omega
      · have := h4 (x b) (x c) (x d) (x a); rw [show ({x a, x b, x c, x d, x a} : Finset ι) = {x b, x c, x d, x a} by ext; simp <;> tauto] at hc; omega
      · have := h4 (x a) (x b) (x d) (x e); rw [show ({x a, x b, x b, x d, x e} : Finset ι) = {x a, x b, x d, x e} by ext; simp] at hc; omega
      · have := h4 (x a) (x c) (x b) (x e); rw [show ({x a, x b, x c, x b, x e} : Finset ι) = {x a, x c, x b, x e} by ext; simp <;> tauto] at hc; omega
      · have := h4 (x a) (x c) (x d) (x b); rw [show ({x a, x b, x c, x d, x b} : Finset ι) = {x a, x c, x d, x b} by ext; simp <;> tauto] at hc; omega
      · have := h4 (x a) (x b) (x c) (x e); rw [show ({x a, x b, x c, x c, x e} : Finset ι) = {x a, x b, x c, x e} by ext; simp] at hc; omega
      · have := h4 (x a) (x b) (x d) (x c); rw [show ({x a, x b, x c, x d, x c} : Finset ι) = {x a, x b, x d, x c} by ext; simp <;> tauto] at hc; omega
      · have := h4 (x a) (x b) (x c) (x d); rw [show ({x a, x b, x c, x d, x d} : Finset ι) = {x a, x b, x c, x d} by ext; simp] at hc; omega
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := n
    refine ⟨[a, b, c, d, e], mem_orders.mpr ⟨a, b, c, d, e, rfl, ⟨ha, hb, hc', hd, he⟩, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩, ?_⟩
    simp only [cornerBits]
    rw [L ha hb hc' n1 n2 n5, L ha hb hd n1 n3 n6, L ha hb he n1 n4 n7, L ha hc' hd n2 n3 n8, L ha hc' he n2 n4 n9,
      L ha hd he n3 n4 n10, L hb hc' hd n5 n6 n8, L hb hc' he n5 n7 n9, L hb hd he n6 n7 n10, L hc' hd he n8 n9 n10]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h0⟩ := h
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h0]

/-- `l` and `r` are opposite corners of the convex quadrilateral `l y r x`. -/
def Diag (s : ι → ι → ι → Bool) (l r x y : ι) : Prop :=
  s l r x = true ∧ s r l y = true ∧ s r x y = true ∧ s l x y = false

/-- What the program looks at to see a convex pentagon `l y r x p`. -/
def seen (m : ℕ) : Bool :=
  look m 0 2 1 && look m 2 0 3 && look m 2 1 3 && !look m 0 1 3 &&
    ((!look m 0 1 4 && look m 0 3 4 && look m 2 1 4 == look m 2 3 4) ||
      (look m 0 1 4 == look m 0 3 4 && (look m 2 1 4 && !look m 2 3 4)))

theorem seen_pent : ∀ m < 1024, seen m = true → valid m = true → isPent m = true := by decide +kernel

theorem five_inj {a b c d e : ι} (h : ({a, b, c, d, e} : Finset ι).card = 5) :
    ∃ x : ℕ → ι, x 0 = a ∧ x 1 = b ∧ x 2 = c ∧ x 3 = d ∧ x 4 = e ∧ ∀ i < 5, ∀ j < 5, x i = x j → i = j := by
  let x : ℕ → ι := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
  refine ⟨x, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hs : (range 5).image x = {a, b, c, d, e} := by
    ext y; simp only [mem_insert, mem_singleton, mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [x]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩, ⟨3, by norm_num, rfl⟩, ⟨4, by norm_num, rfl⟩]
  have := card_image_iff.mp (show ((range 5).image x).card = (range 5).card by rw [hs, h]; simp)
  intro i hi j hj e
  exact this (by simpa using hi) (by simpa using hj) e

theorem pent_of_seen (O : Orient s) {l r x y p : ι} (hc : ({l, x, r, y, p} : Finset ι).card = 5) (hd : Diag s l r x y)
    (h : (s l x p = false ∧ s l y p = true ∧ s r x p = s r y p) ∨ (s l x p = s l y p ∧ s r x p = true ∧ s r y p = false)) :
    Pent s {l, x, r, y, p} := by
  obtain ⟨z, rfl, rfl, rfl, rfl, rfl, hz⟩ := five_inj hc
  rw [← code_pent O hz]
  refine seen_pent _ (code_lt _ _) ?_ (code_valid O hz)
  have L := fun i j k h1 h2 h3 h4 h5 h6 => code_look O hz (i := i) (j := j) (k := k) h1 h2 h3 h4 h5 h6
  obtain ⟨h1, h2, h3, h4⟩ := hd
  unfold seen
  rw [L 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    L 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    L 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    L 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    L 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    L 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    L 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    L 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1, h2, h3, h4]
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · simp [a, b, c]
  · simp [a, b, c]

omit [DecidableEq ι] in
/-- Seen from the ends of a segment with the new point `p` on its left. -/
theorem right_of (O : Orient s) {l r y p : ι} (hlp : l ≠ p) (hyp : y ≠ p) (hly : l ≠ y) (h1 : s l r p = true) (h2 : s l r y = false) (h3 : s l y p = false) :
    s r y p = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have : s y l p = true := by rw [O.swap l y p hly hlp hyp, h3]; rfl
  have := O.inside l r y p h1 h this
  simp [h2] at this

omit [DecidableEq ι] in
theorem left_of (O : Orient s) {l r x p : ι} (hrp : r ≠ p) (hlp : l ≠ p) (hxp : x ≠ p) (hlr : l ≠ r) (hrx : r ≠ x) (hlx : l ≠ x)
    (h1 : s l r p = false) (h2 : s l r x = true) (h3 : s l x p = true) : s r x p = true := by
  by_contra h
  rw [Bool.not_eq_true] at h
  have a : s x r p = true := by rw [O.swap r x p hrx hrp hxp, h]; rfl
  have b : s r l p = true := by rw [O.swap l r p hlr hlp hrp, h1]; rfl
  have := O.inside r l x p b h3 a
  rw [O.swap l r x hlr hlx hrx, h2] at this
  simp at this

end
end ConvexPentagons
