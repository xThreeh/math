import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ConvexPentagons.Lanes

/-!
Rows of thirty-two small numbers, masks of sixteen bits, and the number of ones of a word.
-/
open Finset
namespace ConvexPentagons

theorem lane_less' {x y : UInt64} (hx : Low x) (hy : Low y) :
    ∀ j < 8, lane (less x y) j = lane x j + 128 - lane y j := by
  have hb : ∀ v < 128, v ||| 128 = v + 128 := by decide +kernel
  have ho : ∀ j < 8, lane (x ||| high) j = lane x j + 128 := fun j hj => by
    rw [lane_or, lane_high j hj, hb _ (hx j hj)]
  intro j hj
  rw [less, lane_sub (fun i hi => by rw [ho i hi]; have := hy i hi; omega) j hj, ho j hj]

theorem lane_flag (s : UInt64) : ∀ j < 8, lane (((s &&& high) >>> 7) * 127) j = 127 * (lane s j / 128) := by
  have ht := lane_top s
  have hl := fun j => lane_lt s j
  refine lane_of _ (fun j _ => by have := hl j; omega) ?_
  have e := toNat_eq ((s &&& high) >>> 7)
  rw [ht 0 (by norm_num), ht 1 (by norm_num), ht 2 (by norm_num), ht 3 (by norm_num), ht 4 (by norm_num),
    ht 5 (by norm_num), ht 6 (by norm_num), ht 7 (by norm_num)] at e
  have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3
  have h4 := hl 4; have h5 := hl 5; have h6 := hl 6; have h7 := hl 7
  rw [UInt64.toNat_mul, show (127 : UInt64).toNat = 127 from rfl]
  omega

theorem lane_minw {x y : UInt64} (hx : Low x) (hy : Low y) : ∀ j < 8, lane (minw x y) j = Min.min (lane x j) (lane y j) := by
  have h1 : ∀ v < 128, v &&& 127 = v ∧ v &&& 0 = 0 ∧ v &&& (127 ^^^ 127) = 0 ∧ v &&& (0 ^^^ 127) = v ∧ v ||| 0 = v ∧ 0 ||| v = v := by
    decide +kernel
  intro j hj
  have a := hx j hj; have b := hy j hj
  rw [minw]
  simp only [lane_or, lane_and, lane_xor, lane_seven j hj, lane_flag _ j hj, lane_less' hx hy j hj]
  rcases Nat.lt_or_ge (lane x j) (lane y j) with h | h
  · rw [show (lane x j + 128 - lane y j) / 128 = 0 by omega, Nat.mul_zero, (h1 _ b).2.1, (h1 _ a).2.2.2.1, (h1 _ a).2.2.2.2.2]
    omega
  · rw [show (lane x j + 128 - lane y j) / 128 = 1 by omega, Nat.mul_one, (h1 _ b).1, (h1 _ a).2.2.1, (h1 _ b).2.2.2.2.1]
    omega

theorem low_minw {x y : UInt64} (hx : Low x) (hy : Low y) : Low (minw x y) := fun j hj => by
  rw [lane_minw hx hy j hj]; have := hx j hj; omega

theorem byte_toNat (w : UInt64) {j : ℕ} (hj : j < 8) : (byte w j).toNat = lane w j := by
  have h : ((8 * j).toUInt64).toNat % 64 = 8 * j := by interval_cases j <;> rfl
  rw [byte, UInt64.toNat_and, UInt64.toNat_shiftRight, h, lane_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem pack_toNat (g : ℕ → UInt64) (lo : ℕ) (hg : ∀ i, (g i).toNat < 256) : ∀ (k : ℕ) (acc : UInt64),
    (acc.toNat + 1) * 256 ^ k ≤ 2 ^ 64 →
    (pack g lo k acc).toNat = acc.toNat * 256 ^ k + ∑ i ∈ range k, (g (lo + i)).toNat * 256 ^ i
  | 0, acc, _ => by simp [pack]
  | k + 1, acc, h => by
    have g1 := hg (lo + k)
    have hk : 1 ≤ 256 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have e : (acc * 256 + g (lo + k)).toNat = acc.toNat * 256 + (g (lo + k)).toNat := by
      have : (acc.toNat + 1) * 256 ≤ 2 ^ 64 := by
        refine le_trans ?_ h
        rw [pow_succ]; nlinarith
      rw [UInt64.toNat_add, UInt64.toNat_mul, show (256 : UInt64).toNat = 256 from rfl]
      omega
    rw [pack, pack_toNat g lo hg k _ ?_, e, sum_range_succ, pow_succ]
    · ring
    · rw [e]
      refine le_trans ?_ h
      rw [pow_succ, ← mul_assoc, mul_right_comm]
      exact Nat.mul_le_mul_right _ (by omega)

theorem lane_pack (g : ℕ → UInt64) (lo : ℕ) (hg : ∀ i, (g i).toNat < 256) :
    ∀ j < 8, lane (pack g lo 8 0) j = (g (lo + j)).toNat := by
  refine lane_of _ (fun j _ => hg _) ?_
  rw [pack_toNat g lo hg 8 0 (by norm_num)]
  simp [sum_range_succ]

/-! ### Rows -/

/-- The number in the place `j`. -/
def Row.v (r : Row) (j : ℕ) : ℕ :=
  if j < 8 then lane r.w0 j else if j < 16 then lane r.w1 (j - 8) else if j < 24 then lane r.w2 (j - 16) else lane r.w3 (j - 24)

def Row.Low (r : Row) : Prop :=
  ConvexPentagons.Low r.w0 ∧ ConvexPentagons.Low r.w1 ∧ ConvexPentagons.Low r.w2 ∧ ConvexPentagons.Low r.w3

theorem Row.v_lt {r : Row} (h : r.Low) {j : ℕ} (hj : j < 32) : r.v j < 128 := by
  unfold Row.v; split_ifs
  exacts [h.1 _ (by omega), h.2.1 _ (by omega), h.2.2.1 _ (by omega), h.2.2.2 _ (by omega)]

theorem Row.at_toNat (r : Row) {j : ℕ} (hj : j < 32) : (r.at j).toNat = r.v j := by
  unfold Row.at Row.v; split_ifs <;> exact byte_toNat _ (by omega)

theorem Row.add_v {r q : Row} (hr : r.Low) (hq : q.Low) {j : ℕ} (hj : j < 32) : (r.add q).v j = Min.min 127 (r.v j + q.v j) := by
  have key : ∀ {x y : UInt64}, ConvexPentagons.Low x → ConvexPentagons.Low y → ∀ j < 8,
      lane (sat (x + y)) j = Min.min 127 (lane x j + lane y j) := fun hx hy j hj => by
    rw [lane_sat _ j hj, lane_add (fun i hi => by have := hx i hi; have := hy i hi; omega) j hj]
  unfold Row.v Row.add; split_ifs
  exacts [key hr.1 hq.1 _ (by omega), key hr.2.1 hq.2.1 _ (by omega), key hr.2.2.1 hq.2.2.1 _ (by omega),
    key hr.2.2.2 hq.2.2.2 _ (by omega)]

theorem Row.low_add (r q : Row) : (r.add q).Low := ⟨low_sat _, low_sat _, low_sat _, low_sat _⟩

theorem Row.lanes_le {r q : Row} (h : ∀ j < 32, q.v j ≤ r.v j) :
    (∀ j < 8, lane q.w0 j ≤ lane r.w0 j) ∧ (∀ j < 8, lane q.w1 j ≤ lane r.w1 j) ∧ (∀ j < 8, lane q.w2 j ≤ lane r.w2 j) ∧
      ∀ j < 8, lane q.w3 j ≤ lane r.w3 j := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simpa [Row.v, hj] using h j (by omega)
  · simpa [Row.v, show ¬ j + 8 < 8 by omega, show j + 8 < 16 by omega] using h (j + 8) (by omega)
  · simpa [Row.v, show ¬ j + 16 < 8 by omega, show ¬ j + 16 < 16 by omega, show j + 16 < 24 by omega] using h (j + 16) (by omega)
  · simpa [Row.v, show ¬ j + 24 < 8 by omega, show ¬ j + 24 < 16 by omega, show ¬ j + 24 < 24 by omega] using h (j + 24) (by omega)

theorem Row.low_of {r : Row} (h : ∀ j < 32, r.v j < 128) : r.Low := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simpa [Row.v, hj] using h j (by omega)
  · simpa [Row.v, show ¬ j + 8 < 8 by omega, show j + 8 < 16 by omega] using h (j + 8) (by omega)
  · simpa [Row.v, show ¬ j + 16 < 8 by omega, show ¬ j + 16 < 16 by omega, show j + 16 < 24 by omega] using h (j + 16) (by omega)
  · simpa [Row.v, show ¬ j + 24 < 8 by omega, show ¬ j + 24 < 16 by omega, show ¬ j + 24 < 24 by omega] using h (j + 24) (by omega)

theorem Row.sub_v {r q : Row} (h : ∀ j < 32, q.v j ≤ r.v j) {j : ℕ} (hj : j < 32) : (r.sub q).v j = r.v j - q.v j := by
  obtain ⟨h0, h1, h2, h3⟩ := Row.lanes_le h
  unfold Row.v Row.sub; split_ifs
  exacts [lane_sub h0 _ (by omega), lane_sub h1 _ (by omega), lane_sub h2 _ (by omega), lane_sub h3 _ (by omega)]

theorem Row.low_sub {r q : Row} (hr : r.Low) (h : ∀ j < 32, q.v j ≤ r.v j) : (r.sub q).Low :=
  Row.low_of fun j hj => by rw [Row.sub_v h hj]; have := Row.v_lt hr hj; omega

theorem Row.splat_v {m : UInt64} (hm : m.toNat < 256) {j : ℕ} (hj : j < 32) : (Row.splat m).v j = m.toNat := by
  unfold Row.v Row.splat; split_ifs <;> exact lane_splat hm _ (by omega)

theorem Row.inf_v {r q : Row} (hr : r.Low) (hq : q.Low) {j : ℕ} (hj : j < 32) : (r.inf q).v j = Min.min (r.v j) (q.v j) := by
  unfold Row.v Row.inf; split_ifs
  exacts [lane_minw hr.1 hq.1 _ (by omega), lane_minw hr.2.1 hq.2.1 _ (by omega), lane_minw hr.2.2.1 hq.2.2.1 _ (by omega),
    lane_minw hr.2.2.2 hq.2.2.2 _ (by omega)]

theorem Row.low_inf {r q : Row} (hr : r.Low) (hq : q.Low) : (r.inf q).Low :=
  ⟨low_minw hr.1 hq.1, low_minw hr.2.1 hq.2.1, low_minw hr.2.2.1 hq.2.2.1, low_minw hr.2.2.2 hq.2.2.2⟩

theorem Row.of_v (g : ℕ → UInt64) (hg : ∀ i, (g i).toNat < 256) {j : ℕ} (hj : j < 32) : (Row.of g).v j = (g j).toNat := by
  unfold Row.v Row.of; split_ifs
  · simpa using lane_pack g 0 hg j (by omega)
  · simpa [show 8 + (j - 8) = j by omega] using lane_pack g 8 hg (j - 8) (by omega)
  · simpa [show 16 + (j - 16) = j by omega] using lane_pack g 16 hg (j - 16) (by omega)
  · simpa [show 24 + (j - 24) = j by omega] using lane_pack g 24 hg (j - 24) (by omega)

theorem Row.low_full : full.Low := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j hj <;> change lane seven j < 128 <;> rw [lane_seven j hj] <;> norm_num

theorem Row.full_v {j : ℕ} (hj : j < 32) : full.v j = 127 := by
  unfold Row.v full; split_ifs <;> exact lane_seven _ (by omega)

/-- The bytes of a word moved down. -/
theorem lane_down (z k : UInt64) (i : ℕ) (hk : (z >>> k).toNat = z.toNat / 256 ^ i) (j : ℕ) : lane (z >>> k) j = lane z (j + i) := by
  rw [lane, hk, lane, Nat.div_div_eq_div_mul, ← pow_add, add_comm]

theorem lane_big (z : UInt64) {j : ℕ} (hj : 8 ≤ j) : lane z j = 0 := by
  have : z.toNat / 256 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le z.toNat_lt (le_trans (by norm_num) (Nat.pow_le_pow_right (n := 256) (by norm_num) hj)))
  rw [lane, this]

theorem Row.min_le {r : Row} (hr : r.Low) : r.min.toNat < 128 ∧ ∀ j < 32, r.min.toNat ≤ r.v j := by
  set z1 := minw (minw r.w0 r.w1) (minw r.w2 r.w3) with e1
  have l1 : ConvexPentagons.Low z1 := low_minw (low_minw hr.1 hr.2.1) (low_minw hr.2.2.1 hr.2.2.2)
  have dn : ∀ (z k : UInt64) (i : ℕ), ConvexPentagons.Low z → (z >>> k).toNat = z.toNat / 256 ^ i → ConvexPentagons.Low (z >>> k) := by
    intro z k i hz hk j _
    rw [lane_down z k i hk]
    rcases Nat.lt_or_ge (j + i) 8 with h | h
    · exact hz _ h
    · rw [lane_big z h]; norm_num
  have s1 : (z1 >>> 32).toNat = z1.toNat / 256 ^ 4 := by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _
  set z2 := minw z1 (z1 >>> 32) with e2
  have l2 : ConvexPentagons.Low z2 := low_minw l1 (dn _ _ _ l1 s1)
  have s2 : (z2 >>> 16).toNat = z2.toNat / 256 ^ 2 := by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _
  set z3 := minw z2 (z2 >>> 16) with e3
  have l3 : ConvexPentagons.Low z3 := low_minw l2 (dn _ _ _ l2 s2)
  have s3 : (z3 >>> 8).toNat = z3.toNat / 256 ^ 1 := by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _
  set z4 := minw z3 (z3 >>> 8) with e4
  have hm : r.min.toNat = lane z4 0 := by
    have : r.min = z4 &&& 127 := rfl
    have l4 := low_minw l3 (dn _ _ _ l3 s3) 0 (by norm_num)
    rw [← e4] at l4
    rw [this, UInt64.toNat_and, show (127 : UInt64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [lane, pow_zero, Nat.div_one] at l4 ⊢
    omega
  have a4 := lane_minw l3 (dn _ _ _ l3 s3) 0 (by norm_num)
  have a3 := fun j hj => lane_minw l2 (dn _ _ _ l2 s2) j hj
  have a2 := fun j hj => lane_minw l1 (dn _ _ _ l1 s1) j hj
  rw [← e4, lane_down _ _ _ s3] at a4
  simp only [← e3, ← e2, lane_down _ _ _ s2, lane_down _ _ _ s1] at a3 a2
  have b0 := a3 0 (by norm_num); have b1 := a3 1 (by norm_num)
  have c0 := a2 0 (by norm_num); have c1 := a2 1 (by norm_num); have c2 := a2 2 (by norm_num); have c3 := a2 3 (by norm_num)
  simp only [Nat.reduceAdd] at a4 b0 b1 c0 c1 c2 c3
  have hz : ∀ j < 8, lane z4 0 ≤ lane z1 j := by
    intro j hj; interval_cases j <;> omega
  have hr1 : ∀ j < 8, lane z1 j = Min.min (Min.min (lane r.w0 j) (lane r.w1 j)) (Min.min (lane r.w2 j) (lane r.w3 j)) := fun j hj => by
    rw [e1, lane_minw (low_minw hr.1 hr.2.1) (low_minw hr.2.2.1 hr.2.2.2) j hj, lane_minw hr.1 hr.2.1 j hj,
      lane_minw hr.2.2.1 hr.2.2.2 j hj]
  rw [hm]
  refine ⟨lt_of_le_of_lt (hz 0 (by norm_num)) (l1 0 (by norm_num)), fun j hj => ?_⟩
  unfold Row.v; split_ifs
  · have := hz j (by omega); rw [hr1 j (by omega)] at this; omega
  · have := hz (j - 8) (by omega); rw [hr1 (j - 8) (by omega)] at this; omega
  · have := hz (j - 16) (by omega); rw [hr1 (j - 16) (by omega)] at this; omega
  · have := hz (j - 24) (by omega); rw [hr1 (j - 24) (by omega)] at this; omega

/-! ### Masks of sixteen bits -/

theorem pack4_toNat (g : ℕ → UInt64) (lo : ℕ) (hg : ∀ i, (g i).toNat < 65536) : ∀ (k : ℕ) (acc : UInt64),
    (acc.toNat + 1) * 65536 ^ k ≤ 2 ^ 64 →
    (pack4 g lo k acc).toNat = acc.toNat * 65536 ^ k + ∑ i ∈ range k, (g (lo + i)).toNat * 65536 ^ i
  | 0, acc, _ => by simp [pack4]
  | k + 1, acc, h => by
    have g1 := hg (lo + k)
    have hk : 1 ≤ 65536 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have e : (acc * 65536 + g (lo + k)).toNat = acc.toNat * 65536 + (g (lo + k)).toNat := by
      have : (acc.toNat + 1) * 65536 ≤ 2 ^ 64 := by
        refine le_trans ?_ h
        rw [pow_succ]; nlinarith
      rw [UInt64.toNat_add, UInt64.toNat_mul, show (65536 : UInt64).toNat = 65536 from rfl]
      omega
    rw [pack4, pack4_toNat g lo hg k _ ?_, e, sum_range_succ, pow_succ]
    · ring
    · rw [e]
      refine le_trans ?_ h
      rw [pow_succ, ← mul_assoc, mul_right_comm]
      exact Nat.mul_le_mul_right _ (by omega)

/-- The bit `t` of the mask `f`. -/
def mb (w : UInt64) (f t : ℕ) : Bool := w.toNat.testBit (16 * f + t)

theorem mb_pack4 (g : ℕ → UInt64) (lo : ℕ) (hg : ∀ i, (g i).toNat < 65536) {f t : ℕ} (hf : f < 4) (ht : t < 16) :
    mb (pack4 g lo 4 0) f t = (g (lo + f)).toNat.testBit t := by
  have e := pack4_toNat g lo hg 4 0 (by norm_num)
  have h0 := hg (lo + 0); have h1 := hg (lo + 1); have h2 := hg (lo + 2); have h3 := hg (lo + 3)
  simp only [sum_range_succ, range_zero, sum_empty, UInt64.toNat_zero, zero_mul, zero_add, pow_zero, mul_one, Nat.reducePow, pow_one] at e
  have : (g (lo + f)).toNat = (pack4 g lo 4 0).toNat / 2 ^ (16 * f) % 2 ^ 16 := by
    rw [e]; interval_cases f <;> simp only [Nat.reduceMul, Nat.reducePow, add_zero] at * <;> omega
  rw [mb, this, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [ht, add_comm]

theorem mb_and (x y : UInt64) (f t : ℕ) : mb (x &&& y) f t = (mb x f t && mb y f t) := by simp [mb]
theorem mb_or (x y : UInt64) (f t : ℕ) : mb (x ||| y) f t = (mb x f t || mb y f t) := by simp [mb]
theorem mb_xor (x y : UInt64) (f t : ℕ) : mb (x ^^^ y) f t = (mb x f t ^^ mb y f t) := by simp [mb]

/-! ### Ones -/

theorem bits_eq (v : ℕ) : bits v = ((range 8).filter fun i => v.testBit i = true).card := by
  have h : ∀ i, (if v.testBit i = true then 1 else 0) = v / 2 ^ i % 2 := fun i => by
    rw [Nat.testBit_eq_decide_div_mod_eq]; by_cases g : v / 2 ^ i % 2 = 1 <;> simp [g]; omega
  rw [card_filter]
  simp only [h, sum_range_succ, range_zero, sum_empty, bits]
  norm_num

theorem pop_card (x : UInt64) : (pop x).toNat = ((range 64).filter fun i => x.toNat.testBit i = true).card := by
  have key : ∀ k, ((range (8 * k)).filter fun i => x.toNat.testBit i = true).card = ∑ j ∈ range k, bits (lane x j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ← ih, bits_eq, card_filter, card_filter, card_filter, mul_add, mul_one, sum_range_add]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have : (lane x k).testBit i = x.toNat.testBit (8 * k + i) := by
        rw [lane_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]; simp [mem_range.mp hi, add_comm]
      rw [this]
  rw [show (64 : ℕ) = 8 * 8 from rfl, key 8, pop_toNat]
  simp [sum_range_succ]

end ConvexPentagons
