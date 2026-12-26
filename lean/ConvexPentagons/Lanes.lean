import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ConvexPentagons.Program

/-!
Eight small numbers in one machine word: the bytes of a `UInt64`.
-/
namespace ConvexPentagons

/-- The byte `j` of a word. -/
def lane (w : UInt64) (j : ℕ) : ℕ := w.toNat / 256 ^ j % 256

/-- Every byte is below 128. -/
def Low (w : UInt64) : Prop := ∀ j < 8, lane w j < 128

theorem lane_lt (w : UInt64) (j : ℕ) : lane w j < 256 := Nat.mod_lt _ (by norm_num)

theorem toNat_eq (w : UInt64) : w.toNat = lane w 0 + lane w 1 * 256 + lane w 2 * 65536 + lane w 3 * 16777216 +
    lane w 4 * 4294967296 + lane w 5 * 1099511627776 + lane w 6 * 281474976710656 + lane w 7 * 72057594037927936 := by
  have := w.toNat_lt
  simp only [lane, Nat.reducePow] at *
  omega

theorem lane_of {w : UInt64} (d : ℕ → ℕ) (hd : ∀ j < 8, d j < 256)
    (h : w.toNat = d 0 + d 1 * 256 + d 2 * 65536 + d 3 * 16777216 +
      d 4 * 4294967296 + d 5 * 1099511627776 + d 6 * 281474976710656 + d 7 * 72057594037927936) :
    ∀ j < 8, lane w j = d j := by
  have h0 := hd 0 (by norm_num); have h1 := hd 1 (by norm_num); have h2 := hd 2 (by norm_num)
  have h3 := hd 3 (by norm_num); have h4 := hd 4 (by norm_num); have h5 := hd 5 (by norm_num)
  have h6 := hd 6 (by norm_num); have h7 := hd 7 (by norm_num)
  intro j hj
  unfold lane
  interval_cases j <;> simp only [Nat.reducePow] <;> omega

theorem lane_eq (w : UInt64) (j : ℕ) : lane w j = w.toNat / 2 ^ (8 * j) % 2 ^ 8 := by
  rw [lane, pow_mul]; norm_num

theorem lane_and (x y : UInt64) (j : ℕ) : lane (x &&& y) j = lane x j &&& lane y j := by
  simp only [lane_eq, UInt64.toNat_and, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem lane_or (x y : UInt64) (j : ℕ) : lane (x ||| y) j = lane x j ||| lane y j := by
  simp only [lane_eq, UInt64.toNat_or, Nat.or_div_two_pow, Nat.or_mod_two_pow]

theorem lane_xor (x y : UInt64) (j : ℕ) : lane (x ^^^ y) j = lane x j ^^^ lane y j := by
  simp only [lane_eq, UInt64.toNat_xor, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

theorem lane_ones : ∀ j < 8, lane ones j = 1 := by decide +kernel
theorem lane_high : ∀ j < 8, lane high j = 128 := by decide +kernel
theorem lane_seven : ∀ j < 8, lane seven j = 127 := by decide +kernel

theorem lane_add {x y : UInt64} (h : ∀ j < 8, lane x j + lane y j < 256) :
    ∀ j < 8, lane (x + y) j = lane x j + lane y j := by
  refine lane_of _ h ?_
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num)
  have ex := toNat_eq x; have ey := toNat_eq y
  rw [UInt64.toNat_add]
  omega

theorem lane_sub {x y : UInt64} (h : ∀ j < 8, lane y j ≤ lane x j) :
    ∀ j < 8, lane (x - y) j = lane x j - lane y j := by
  refine lane_of _ (fun j _ => lt_of_le_of_lt (Nat.sub_le _ _) (lane_lt x j)) ?_
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num)
  have ex := toNat_eq x; have ey := toNat_eq y
  have hle : y ≤ x := by rw [UInt64.le_iff_toNat_le]; omega
  rw [UInt64.toNat_sub_of_le _ _ hle]
  omega

theorem lane_splat {m : UInt64} (hm : m.toNat < 256) : ∀ j < 8, lane (m * ones) j = m.toNat := by
  refine lane_of (fun _ => m.toNat) (fun _ _ => hm) ?_
  rw [UInt64.toNat_mul, show ones.toNat = 72340172838076673 from rfl]
  omega

/-- The high bits, moved to the bottom of their bytes. -/
theorem lane_top (s : UInt64) : ∀ j < 8, lane ((s &&& high) >>> 7) j = lane s j / 128 := by
  have hb : ∀ v < 256, v &&& 128 = 128 * (v / 128) := by decide +kernel
  have hd : ∀ j < 8, lane (s &&& high) j = 128 * (lane s j / 128) := fun j hj => by
    rw [lane_and, lane_high j hj, hb _ (lane_lt s j)]
  refine lane_of _ (fun j _ => by have := lane_lt s j; omega) ?_
  have e := toNat_eq (s &&& high)
  rw [hd 0 (by norm_num), hd 1 (by norm_num), hd 2 (by norm_num), hd 3 (by norm_num), hd 4 (by norm_num),
    hd 5 (by norm_num), hd 6 (by norm_num), hd 7 (by norm_num)] at e
  rw [UInt64.toNat_shiftRight, show (7 : UInt64).toNat % 64 = 7 from rfl, Nat.shiftRight_eq_div_pow]
  omega

theorem lane_sat (s : UInt64) : ∀ j < 8, lane (sat s) j = min 127 (lane s j) := by
  have hk : ∀ j < 8, lane (((s &&& high) >>> 7) * 127) j = 127 * (lane s j / 128) := by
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
  have hb : ∀ v < 256, (v ||| 127 * (v / 128)) &&& 127 = min 127 v := by decide +kernel
  intro j hj
  rw [sat, lane_and, lane_or, hk j hj, lane_seven j hj, hb _ (lane_lt s j)]

theorem low_sat (s : UInt64) : Low (sat s) := fun j hj => by rw [lane_sat s j hj]; omega

theorem lane_sat_add {x y : UInt64} (hx : Low x) (hy : Low y) :
    ∀ j < 8, lane (sat (x + y)) j ≤ lane x j + lane y j := fun j hj => by
  rw [lane_sat _ j hj, lane_add (fun i hi => by have := hx i hi; have := hy i hi; omega) j hj]
  exact min_le_right _ _

theorem lane_less {x m : UInt64} (hx : Low x) (hm : m.toNat < 128) :
    ∀ j < 8, lane (less x (m * ones)) j = lane x j + 128 - m.toNat := by
  have hb : ∀ v < 128, v ||| 128 = v + 128 := by decide +kernel
  have ho : ∀ j < 8, lane (x ||| high) j = lane x j + 128 := fun j hj => by
    rw [lane_or, lane_high j hj, hb _ (hx j hj)]
  have hs := lane_splat (m := m) (by omega)
  intro j hj
  rw [less, lane_sub (fun i hi => by rw [ho i hi, hs i hi]; omega) j hj, ho j hj, hs j hj]

theorem eq_of_lane {x y : UInt64} (h : ∀ j < 8, lane x j = lane y j) : x = y := by
  apply UInt64.toNat_inj.mp
  rw [toNat_eq x, toNat_eq y, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num)]

/-- When every high bit survives, the subtraction was exact. -/
theorem lane_less_xor {x m : UInt64} (hx : Low x) (hm : m.toNat < 128) (h : less x (m * ones) &&& high = high) :
    ∀ j < 8, m.toNat ≤ lane x j ∧ lane (less x (m * ones) ^^^ high) j = lane x j - m.toNat := by
  have hb : ∀ v < 256, v &&& 128 = 128 → 128 ≤ v ∧ v ^^^ 128 = v - 128 := by decide +kernel
  intro j hj
  have e := lane_less hx hm j hj
  have h1 : lane (less x (m * ones)) j &&& 128 = 128 := by
    have := congrArg (fun w => lane w j) h
    simpa only [lane_and, lane_high j hj] using this
  obtain ⟨h2, h3⟩ := hb _ (lane_lt _ _) h1
  rw [lane_xor, lane_high j hj, h3, e]
  omega

/-- The number of ones below 256. -/
def bits (v : ℕ) : ℕ := v % 2 + v / 2 % 2 + v / 4 % 2 + v / 8 % 2 + v / 16 % 2 + v / 32 % 2 + v / 64 % 2 + v / 128 % 2

/-- What a shift to the right brings from the next byte. -/
def carry (x : UInt64) (j m : ℕ) : ℕ := if j = 7 then 0 else lane x (j + 1) % m

theorem carry_lt (x : UInt64) (j : ℕ) {m : ℕ} (hm : 0 < m) : carry x j m < m := by
  unfold carry; split_ifs
  · exact hm
  · exact Nat.mod_lt _ hm

theorem lane_shr (x k : UInt64) (m m' : ℕ) (hk : (x >>> k).toNat = x.toNat / m)
    (hm : m = 2 ∧ m' = 128 ∨ m = 4 ∧ m' = 64 ∨ m = 16 ∧ m' = 16) :
    ∀ j < 8, lane (x >>> k) j = lane x j / m + carry x j m * m' := by
  have hx := toNat_eq x
  have h := fun i => lane_lt x i
  refine lane_of _ (fun j _ => ?_) ?_
  · have := carry_lt x j (m := m) (by omega)
    have := h j
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp only [carry, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false]
    rw [hk, hx]
    clear hk hx h
    generalize lane x 0 = a0 at *
    generalize lane x 1 = a1 at *
    generalize lane x 2 = a2 at *
    generalize lane x 3 = a3 at *
    generalize lane x 4 = a4 at *
    generalize lane x 5 = a5 at *
    generalize lane x 6 = a6 at *
    generalize lane x 7 = a7 at *
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

set_option maxRecDepth 8000 in
theorem pop_toNat (x : UInt64) : (pop x).toNat = bits (lane x 0) + bits (lane x 1) + bits (lane x 2) + bits (lane x 3) +
    bits (lane x 4) + bits (lane x 5) + bits (lane x 6) + bits (lane x 7) := by
  have c5 : ∀ j < 8, lane 0x5555555555555555 j = 85 := by decide +kernel
  have c3 : ∀ j < 8, lane 0x3333333333333333 j = 51 := by decide +kernel
  have cf : ∀ j < 8, lane 0x0f0f0f0f0f0f0f0f j = 15 := by decide +kernel
  have b1 : ∀ v < 256, ∀ r < 2, (v / 2 + r * 128) &&& 85 = (v / 2) &&& 85 ∧ (v / 2) &&& 85 ≤ v := by decide +kernel
  have b2 : ∀ v < 256, ∀ r < 4, (v / 4 + r * 64) &&& 51 = (v / 4) &&& 51 ∧ (v &&& 51) + ((v / 4) &&& 51) < 256 := by
    decide +kernel
  have b3 : ∀ v < 256, ∀ r < 5, let w := v - ((v / 2) &&& 85); let u := (w &&& 51) + ((w / 4) &&& 51)
      u % 16 < 5 ∧ u + (u / 16 + r * 16) < 256 ∧ (u + (u / 16 + r * 16)) &&& 15 = bits v := by decide +kernel
  have b4 : ∀ v < 256, bits v ≤ 8 := by decide +kernel
  set y : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64)) with hy
  have ly : ∀ j < 8, lane y j = lane x j - ((lane x j / 2) &&& 85) := by
    have hs : ∀ j < 8, lane ((x >>> 1) &&& (0x5555555555555555 : UInt64)) j = (lane x j / 2) &&& 85 := fun j hj => by
      have e := lane_shr x 1 2 128 (by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _) (by norm_num) j hj
      have hr := carry_lt x j (m := 2) (by norm_num)
      rw [lane_and, c5 j hj, e]; exact (b1 _ (lane_lt x j) _ hr).1
    intro j hj
    rw [hy, lane_sub (fun i hi => by rw [hs i hi]; exact (b1 _ (lane_lt x i) 0 (by norm_num)).2) j hj, hs j hj]
  set z : UInt64 := (y &&& (0x3333333333333333 : UInt64)) + ((y >>> 2) &&& (0x3333333333333333 : UInt64)) with hz
  have lz : ∀ j < 8, lane z j = (lane y j &&& 51) + ((lane y j / 4) &&& 51) := by
    have hs : ∀ j < 8, lane ((y >>> 2) &&& (0x3333333333333333 : UInt64)) j = (lane y j / 4) &&& 51 := fun j hj => by
      have e := lane_shr y 2 4 64 (by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _) (by norm_num) j hj
      have hr := carry_lt y j (m := 4) (by norm_num)
      rw [lane_and, c3 j hj, e]; exact (b2 _ (lane_lt y j) _ hr).1
    have hs' : ∀ j < 8, lane (y &&& (0x3333333333333333 : UInt64)) j = lane y j &&& 51 := fun j hj => by
      rw [lane_and, c3 j hj]
    intro j hj
    rw [hz, lane_add (fun i hi => by rw [hs i hi, hs' i hi]; exact (b2 _ (lane_lt y i) 0 (by norm_num)).2) j hj,
      hs j hj, hs' j hj]
  set t : UInt64 := (z + (z >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64) with ht
  have lt' : ∀ j < 8, lane t j = bits (lane x j) := by
    have hs : ∀ j < 8, lane z j + lane (z >>> 4) j < 256 ∧ (lane z j + lane (z >>> 4) j) &&& 15 = bits (lane x j) := by
      intro j hj
      have e := lane_shr z 4 16 16 (by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _) (by norm_num) j hj
      have hr : carry z j 16 < 5 := by
        unfold carry; split_ifs with h7
        · norm_num
        · have hj' : j + 1 < 8 := by omega
          rw [lz _ hj', ly _ hj']; exact (b3 _ (lane_lt x (j + 1)) 0 (by norm_num)).1
      have := (b3 _ (lane_lt x j) _ hr).2
      rw [e, lz j hj, ly j hj]; exact this
    intro j hj
    rw [ht, lane_and, cf j hj, lane_add (fun i hi => (hs i hi).1) j hj, (hs j hj).2]
  have hp : pop x = (t * ones) >>> 56 := rfl
  have e := toNat_eq t
  have g := fun j => b4 _ (lane_lt x j)
  rw [lt' 0 (by norm_num), lt' 1 (by norm_num), lt' 2 (by norm_num), lt' 3 (by norm_num), lt' 4 (by norm_num),
    lt' 5 (by norm_num), lt' 6 (by norm_num), lt' 7 (by norm_num)] at e
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3
  have g4 := g 4; have g5 := g 5; have g6 := g 6; have g7 := g 7
  clear g b1 b2 b3 b4
  rw [hp, UInt64.toNat_shiftRight, show (56 : UInt64).toNat % 64 = 56 from rfl, Nat.shiftRight_eq_div_pow, UInt64.toNat_mul,
    show ones.toNat = 72340172838076673 from rfl, e]
  clear e
  simp only [Nat.reducePow]
  generalize bits (lane x 0) = a0 at *
  generalize bits (lane x 1) = a1 at *
  generalize bits (lane x 2) = a2 at *
  generalize bits (lane x 3) = a3 at *
  generalize bits (lane x 4) = a4 at *
  generalize bits (lane x 5) = a5 at *
  generalize bits (lane x 6) = a6 at *
  generalize bits (lane x 7) = a7 at *
  have k : (a0 + a1 * 256 + a2 * 65536 + a3 * 16777216 + a4 * 4294967296 + a5 * 1099511627776 + a6 * 281474976710656 +
      a7 * 72057594037927936) * 72340172838076673 =
      (a0 + (a0 + a1) * 256 + (a0 + a1 + a2) * 65536 + (a0 + a1 + a2 + a3) * 16777216 + (a0 + a1 + a2 + a3 + a4) * 4294967296 +
        (a0 + a1 + a2 + a3 + a4 + a5) * 1099511627776 + (a0 + a1 + a2 + a3 + a4 + a5 + a6) * 281474976710656) +
      (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) * 72057594037927936 +
      ((a1 + a2 + a3 + a4 + a5 + a6 + a7) + (a2 + a3 + a4 + a5 + a6 + a7) * 256 + (a3 + a4 + a5 + a6 + a7) * 65536 +
        (a4 + a5 + a6 + a7) * 16777216 + (a5 + a6 + a7) * 4294967296 + (a6 + a7) * 1099511627776 + a7 * 281474976710656) *
        18446744073709551616 := by ring
  rw [k]
  have hl : a0 + (a0 + a1) * 256 + (a0 + a1 + a2) * 65536 + (a0 + a1 + a2 + a3) * 16777216 +
      (a0 + a1 + a2 + a3 + a4) * 4294967296 + (a0 + a1 + a2 + a3 + a4 + a5) * 1099511627776 +
      (a0 + a1 + a2 + a3 + a4 + a5 + a6) * 281474976710656 < 72057594037927936 := by omega
  generalize a0 + (a0 + a1) * 256 + (a0 + a1 + a2) * 65536 + (a0 + a1 + a2 + a3) * 16777216 +
      (a0 + a1 + a2 + a3 + a4) * 4294967296 + (a0 + a1 + a2 + a3 + a4 + a5) * 1099511627776 +
      (a0 + a1 + a2 + a3 + a4 + a5 + a6) * 281474976710656 = low at *
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

end ConvexPentagons
