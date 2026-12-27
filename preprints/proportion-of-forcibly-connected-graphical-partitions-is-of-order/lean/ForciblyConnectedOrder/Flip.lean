import ForciblyConnectedOrder.Configs

/-!
# Swapping rows and columns by blocks

Exchanging `m_k` and `g_k` keeps the size. The indices below `L` are cut into about `√L log L`
blocks of close indices, and the blocks whose sum of `m_k - g_k` is negative are exchanged. After
adding a few parts equal to one, a partition that satisfies `V i ≥ i` only for `i ≥ L` satisfies it
for every `i`.
-/

open Finset

namespace Forcibly

/-- `g` on `F` and `m` elsewhere. -/
noncomputable def sw (F : Finset ℕ) (m g : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  m.filter (· ∉ F) + g.filter (· ∈ F)

theorem sw_apply (F : Finset ℕ) (m g : ℕ →₀ ℕ) (k : ℕ) :
    sw F m g k = if k ∈ F then g k else m k := by
  by_cases h : k ∈ F <;> simp [sw, h]

theorem sw_sw (F : Finset ℕ) (m g : ℕ →₀ ℕ) : sw F (sw F m g) (sw F g m) = m := by
  ext k; by_cases h : k ∈ F <;> simp [sw_apply, h]

noncomputable def flipC (F : Finset ℕ) (t : Cf) : Cf := (t.1, sw F t.2.1 t.2.2, sw F t.2.2 t.2.1)

theorem flipC_flipC (F : Finset ℕ) (t : Cf) : flipC F (flipC F t) = t := by
  simp [flipC, sw_sw]

theorem Fits.flipC {t : Cf} (h : Fits t) (F : Finset ℕ) : Fits (flipC F t) := by
  constructor <;> intro k hk <;> have hk := Finsupp.mem_support_iff.1 hk <;>
    simp only [Forcibly.flipC, sw_apply] at hk ⊢ <;> split_ifs at hk
  exacts [h.2 (Finsupp.mem_support_iff.2 hk), h.1 (Finsupp.mem_support_iff.2 hk),
    h.1 (Finsupp.mem_support_iff.2 hk), h.2 (Finsupp.mem_support_iff.2 hk)]

theorem mom_flipC (F : Finset ℕ) (t : Cf) (j : ℕ) :
    mom j (flipC F t).2.1 + mom j (flipC F t).2.2 = mom j t.2.1 + mom j t.2.2 := by
  simp only [mom, ← sum_add_distrib, flipC, sw_apply]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem size_flipC (F : Finset ℕ) (t : Cf) : size (flipC F t) = size t := by
  have := mom_flipC F t t.1
  unfold size
  change t.1 ^ 2 + mom t.1 _ + mom t.1 _ = _
  omega

theorem V_flipC (F : Finset ℕ) (t : Cf) (i : ℕ) : V (flipC F t) i =
    ∑ k ∈ Icc 1 t.1, ((min i k : ℕ) : ℤ) *
      (if k ∈ F then -((t.2.1 k : ℤ) - t.2.2 k) else (t.2.1 k : ℤ) - t.2.2 k) := by
  refine sum_congr rfl fun k _ => ?_
  simp only [flipC, sw_apply]
  split_ifs <;> ring

/-- Sums over blocks where the total is nonnegative and the weight varies little. -/
theorem block_sum {B : Type*} [DecidableEq B] {K : Finset ℕ} (β : ℕ → B) (H ξ : ℕ → ℤ) {s c : ℤ}
    (hs : 0 ≤ s) (hH : ∀ k ∈ K, 0 ≤ H k) (hb : ∀ b, 0 ≤ ∑ k ∈ K with β k = b, ξ k)
    (hL : ∀ k ∈ K, ∀ k' ∈ K, β k = β k' → s * |H k - H k'| ≤ c * k) :
    -(c * ∑ k ∈ K, (k : ℤ) * |ξ k|) ≤ s * ∑ k ∈ K, H k * ξ k := by
  have hm : ∀ k ∈ K, β k ∈ K.image β := fun k hk => mem_image_of_mem _ hk
  rw [← sum_fiberwise_of_maps_to hm (fun k => (k : ℤ) * |ξ k|),
    ← sum_fiberwise_of_maps_to hm (fun k => H k * ξ k), mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_le_sum fun b hbm => ?_
  obtain ⟨k0, h0, rfl⟩ := mem_image.1 hbm
  have h1 : 0 ≤ s * H k0 * ∑ k ∈ K with β k = β k0, ξ k :=
    mul_nonneg (mul_nonneg hs (hH _ h0)) (hb _)
  suffices h : s * H k0 * ∑ k ∈ K with β k = β k0, ξ k - c * ∑ k ∈ K with β k = β k0, (k : ℤ) * |ξ k|
      ≤ s * ∑ k ∈ K with β k = β k0, H k * ξ k by linarith
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
  have h2 := mul_le_mul_of_nonneg_right (hL k hk1 k0 h0 hk2) (abs_nonneg (ξ k))
  have h3 : -(|H k - H k0| * |ξ k|) ≤ (H k - H k0) * ξ k := by
    rw [← abs_mul]; exact neg_abs_le _
  have h4 := mul_le_mul_of_nonneg_left h3 hs
  nlinarith

/-- The block of an index. -/
def blk (s k : ℕ) : ℕ × ℕ := (Nat.log 2 k, k / (2 ^ Nat.log 2 k / s + 1))

theorem blk_mem {s k L : ℕ} (hs : 1 ≤ s) (h2 : k < L) :
    blk s k ∈ range (Nat.log 2 L + 1) ×ˢ range (2 * s) := by
  refine mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (show Nat.log 2 k ≤ Nat.log 2 L from Nat.log_mono_right h2.le)), mem_range.2 ?_⟩
  change k / (2 ^ Nat.log 2 k / s + 1) < 2 * s
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  have h3 := Nat.lt_pow_succ_log_self (b := 2) one_lt_two k
  have h4 := Nat.lt_mul_div_succ (2 ^ Nat.log 2 k) (show 0 < s by omega)
  rw [pow_succ] at h3
  nlinarith

theorem blk_close {s k k' : ℕ} (h1 : 1 ≤ k) (h : blk s k = blk s k') :
    (s : ℤ) * |(k : ℤ) - k'| ≤ k := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  rw [← e1] at e2
  set w := 2 ^ Nat.log 2 k / s with hw
  have h3 : s * w ≤ k := (Nat.mul_div_le _ _).trans (Nat.pow_log_le_self 2 (by omega))
  have a1 := Nat.div_add_mod k (w + 1)
  have a2 := Nat.div_add_mod k' (w + 1)
  have a3 : k % (w + 1) < w + 1 := Nat.mod_lt k (Nat.succ_pos w)
  have a4 : k' % (w + 1) < w + 1 := Nat.mod_lt k' (Nat.succ_pos w)
  rw [← e2] at a2
  have h4 : |(k : ℤ) - k'| ≤ w := by rw [abs_le]; constructor <;> omega
  calc (s : ℤ) * |(k : ℤ) - k'| ≤ s * w := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ ≤ k := by exact_mod_cast h3

open Classical in
/-- The blocks with negative sum. -/
noncomputable def neg (L s : ℕ) (t : Cf) : Finset (ℕ × ℕ) :=
  (range (Nat.log 2 L + 1) ×ˢ range (2 * s)).filter fun b =>
    ∑ k ∈ (Icc 1 t.1).filter (· < L) with blk s k = b, ((t.2.1 k : ℤ) - t.2.2 k) < 0

def flipSet (L s : ℕ) (S : Finset (ℕ × ℕ)) : Finset ℕ := (range L).filter fun k => blk s k ∈ S

theorem flip_good {L n W s q : ℕ} (hs : 1 ≤ s) (hq : 3 * W ≤ s * (2 * q)) {t : Cf}
    (ht : t ∈ UL L n) (hD : L ≤ t.1) (hW : mom L t.2.1 + mom L t.2.2 ≤ W) {i : ℕ}
    (hi : i ≤ t.1) : (i : ℤ) ≤ V (flipC (flipSet L s (neg L s t)) t) i + 2 * q := by
  classical
  obtain ⟨-, -, hV⟩ := mem_UL.1 ht
  set F := flipSet L s (neg L s t) with hF
  set K := (Icc 1 t.1).filter (· < L) with hK
  let ξ : ℕ → ℤ := fun k => (t.2.1 k : ℤ) - t.2.2 k
  let ζ : ℕ → ℤ := fun k => if k ∈ F then -ξ k else ξ k
  have hV' : ∀ i, V (flipC F t) i = ∑ k ∈ Icc 1 t.1, ((min i k : ℕ) : ℤ) * ζ k :=
    fun i => V_flipC F t i
  have hKm : ∀ k ∈ K, 1 ≤ k ∧ k < L := fun k hk =>
    ⟨(mem_Icc.1 (mem_filter.1 hk).1).1, (mem_filter.1 hk).2⟩
  have hFK : ∀ k ∈ K, (k ∈ F ↔ ∑ l ∈ K with blk s l = blk s k, ξ l < 0) := by
    intro k hk
    obtain ⟨-, k2⟩ := hKm k hk
    rw [hF, flipSet, mem_filter, neg, mem_filter]
    exact ⟨fun h => h.2.2, fun h => ⟨mem_range.2 k2, blk_mem hs k2, h⟩⟩
  have hFn : ∀ k, L ≤ k → k ∉ F := fun k hk h => by
    have := mem_range.1 (mem_filter.1 h).1; omega
  have habs : ∀ k, |ζ k| = |ξ k| := fun k => by
    simp only [ζ]; split_ifs; exacts [abs_neg _, rfl]
  have hWK : ∑ k ∈ K, (k : ℤ) * |ξ k| ≤ W := by
    have h1 : ∑ k ∈ K, (k : ℤ) * |ξ k| ≤ ∑ k ∈ Icc 1 L, (k : ℤ) * ((t.2.1 k : ℤ) + t.2.2 k) := by
      refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)).trans
        (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by positivity)
      · rw [abs_le]; constructor <;> simp only [ξ] <;> omega
      · exact mem_Icc.2 ⟨(hKm k hk).1, (hKm k hk).2.le⟩
    refine h1.trans ?_
    have h2 : ((mom L t.2.1 + mom L t.2.2 : ℕ) : ℤ) ≤ W := by exact_mod_cast hW
    refine le_trans (le_of_eq ?_) h2
    simp only [mom]; push_cast; rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg _
  -- the change beyond `L`
  have big : ∀ i, L ≤ i → (s : ℤ) * V t i - 2 * W ≤ s * V (flipC F t) i := by
    intro i hi
    have e : V (flipC F t) i - V t i = ∑ k ∈ K, (k : ℤ) * (ζ k - ξ k) := by
      rw [hV', V, ← sum_sub_distrib, hK, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k < L
      · rw [if_pos h, min_eq_right (by omega)]; exact (mul_sub _ _ _).symm
      · rw [if_neg h]; simp only [ζ, if_neg (hFn k (not_lt.1 h))]; exact sub_self _
    have h1 := block_sum (K := K) (blk s) (fun k => (k : ℤ)) (fun k => ζ k - ξ k) (s := s) (c := 1)
      hs0 (fun k _ => Nat.cast_nonneg k) (fun b => ?_)
      (fun k hk k' _ h => by rw [one_mul]; exact blk_close (hKm k hk).1 h)
    · have h2 : ∑ k ∈ K, (k : ℤ) * |ζ k - ξ k| ≤ 2 * ∑ k ∈ K, (k : ℤ) * |ξ k| := by
        rw [mul_sum]
        refine sum_le_sum fun k _ => ?_
        have : |ζ k - ξ k| ≤ 2 * |ξ k| := by
          have := abs_sub (ζ k) (ξ k); rw [habs] at this; linarith
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℤ) k)
        linarith
      have h3 : (s : ℤ) * (V (flipC F t) i - V t i) = s * ∑ k ∈ K, (k : ℤ) * (ζ k - ξ k) := by rw [e]
      linarith
    · by_cases hb : ∑ l ∈ K with blk s l = b, ξ l < 0
      · have : ∑ k ∈ K with blk s k = b, (ζ k - ξ k) = -2 * ∑ l ∈ K with blk s l = b, ξ l := by
          rw [mul_sum]
          refine sum_congr rfl fun k hk => ?_
          obtain ⟨k1, rfl⟩ := mem_filter.1 hk
          simp only [ζ, if_pos ((hFK k k1).2 hb)]; ring
        rw [this]; linarith
      · refine le_of_eq (sum_eq_zero fun k hk => ?_).symm
        obtain ⟨k1, rfl⟩ := mem_filter.1 hk
        simp only [ζ, if_neg (fun h => hb ((hFK k k1).1 h))]; exact sub_self _
  have hsp : (0 : ℤ) < s := by exact_mod_cast hs
  have hqZ : 3 * (W : ℤ) ≤ s * (2 * q) := by exact_mod_cast hq
  have hW0 : (0 : ℤ) ≤ W := Nat.cast_nonneg _
  refine le_of_mul_le_mul_left ?_ hsp
  rcases le_or_gt L i with hiL | hiL
  · have h1 := big i hiL
    have h2 := mul_le_mul_of_nonneg_left (hV i hiL hi) hs0
    linarith
  · have h1 := big L le_rfl
    have h2 := mul_le_mul_of_nonneg_left (hV L le_rfl hD) hs0
    have e : (L : ℤ) * V (flipC F t) i - i * V (flipC F t) L =
        ∑ k ∈ K, ((L : ℤ) * (min i k : ℕ) - i * k) * ζ k := by
      rw [hV', hV', mul_sum, mul_sum, ← sum_sub_distrib, hK, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k < L
      · rw [if_pos h, min_eq_right h.le]; ring
      · rw [if_neg h, min_eq_left (show L ≤ k by omega), min_eq_left (show i ≤ k by omega)]; ring
    have hLZ : (i : ℤ) ≤ L := by exact_mod_cast hiL.le
    have hi0 : (0 : ℤ) ≤ i := Nat.cast_nonneg _
    have h3 := block_sum (K := K) (blk s) (fun k => (L : ℤ) * (min i k : ℕ) - i * k) ζ
      (s := s) (c := L) hs0 (fun k hk => ?_) (fun b => ?_) (fun k hk k' _ h => ?_)
    · simp only [habs] at h3
      have h4 := mul_le_mul_of_nonneg_left hWK (Nat.cast_nonneg (α := ℤ) L)
      have h5 : (s : ℤ) * (L * V (flipC F t) i - i * V (flipC F t) L) =
        s * ∑ k ∈ K, ((L : ℤ) * (min i k : ℕ) - i * k) * ζ k := by rw [e]
      have hLp : (0 : ℤ) < L := by exact_mod_cast (show 0 < L by omega)
      have h6 : (i : ℤ) * (s * L - 2 * W) ≤ i * (s * V (flipC F t) L) :=
        mul_le_mul_of_nonneg_left (by linarith) hi0
      have h7 : (i : ℤ) * (2 * W) ≤ L * (2 * W) := mul_le_mul_of_nonneg_right hLZ (by linarith)
      have h8 : (L : ℤ) * (3 * W) ≤ L * (s * (2 * q)) := mul_le_mul_of_nonneg_left hqZ hLp.le
      refine le_of_mul_le_mul_left ?_ hLp
      linarith
    · have hkL : (k : ℤ) ≤ L := by exact_mod_cast (hKm k hk).2.le
      have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg _
      rcases le_total i k with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · by_cases hb : ∑ l ∈ K with blk s l = b, ξ l < 0
      · have : ∑ k ∈ K with blk s k = b, ζ k = - ∑ l ∈ K with blk s l = b, ξ l := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun k hk => ?_
          obtain ⟨k1, rfl⟩ := mem_filter.1 hk
          simp only [ζ, if_pos ((hFK k k1).2 hb)]
        rw [this]; linarith
      · have : ∑ k ∈ K with blk s k = b, ζ k = ∑ l ∈ K with blk s l = b, ξ l := by
          refine sum_congr rfl fun k hk => ?_
          obtain ⟨k1, rfl⟩ := mem_filter.1 hk
          simp only [ζ, if_neg (fun h => hb ((hFK k k1).1 h))]
        rw [this]; exact not_lt.1 hb
    · have h4 := blk_close (hKm k hk).1 h
      have h5 : |((L : ℤ) * (min i k : ℕ) - i * k) - ((L : ℤ) * (min i k' : ℕ) - i * k')| ≤
          L * |(k : ℤ) - k'| := by
        have key : ∀ a b : ℕ, a ≤ b →
            |((L : ℤ) * (min i a : ℕ) - i * a) - ((L : ℤ) * (min i b : ℕ) - i * b)| ≤
              L * |(a : ℤ) - b| := by
          intro a b hab
          obtain ⟨e, he⟩ : ∃ e : ℤ, ((min i b : ℕ) : ℤ) = (min i a : ℕ) + e :=
            ⟨((min i b : ℕ) : ℤ) - (min i a : ℕ), by ring⟩
          obtain ⟨d, hd⟩ : ∃ d : ℤ, (b : ℤ) = a + d := ⟨(b : ℤ) - a, by ring⟩
          have e0 : 0 ≤ e := by omega
          have e1 : e ≤ d := by omega
          have hL0 : (0 : ℤ) ≤ L := Nat.cast_nonneg _
          have x1 := mul_le_mul_of_nonneg_left e1 hL0
          have x2 := mul_nonneg hL0 e0
          have x3 := mul_nonneg hi0 (e0.trans e1)
          have x4 := mul_le_mul_of_nonneg_right hLZ (e0.trans e1)
          rw [he, hd, show (a : ℤ) - (a + d) = -d by ring, abs_neg, abs_of_nonneg (e0.trans e1),
            abs_le]
          constructor <;> linarith
        rcases le_total k k' with hkk | hkk
        · exact key k k' hkk
        · rw [abs_sub_comm, abs_sub_comm (k : ℤ)]; exact key k' k hkk
      have := mul_le_mul_of_nonneg_left h5 hs0
      have h6 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℤ) L)
      linarith

theorem block_count {L n W s q : ℕ} (hL : 1 ≤ L) (hs : 1 ≤ s) (hq : 3 * W ≤ s * (2 * q)) :
    ((UL L n).filter fun t => L ≤ t.1 ∧ mom L t.2.1 + mom L t.2.2 ≤ W).card ≤
      2 ^ ((Nat.log 2 L + 1) * (2 * s)) * A (n + q) := by
  classical
  have e : ((range (Nat.log 2 L + 1) ×ˢ range (2 * s)).powerset ×ˢ U (n + q)).card =
      2 ^ ((Nat.log 2 L + 1) * (2 * s)) * A (n + q) := by
    rw [card_product, card_powerset, card_product, card_range, card_range, card_U]
  rw [← e]
  let Φ : Cf → Finset (ℕ × ℕ) × Cf := fun t =>
    let f := flipC (flipSet L s (neg L s t)) t
    (neg L s t, (f.1, f.2.1 + Finsupp.single 1 (2 * q), f.2.2 + Finsupp.single 1 0))
  refine card_le_card_of_injOn Φ ?_ ?_
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
    obtain ⟨a1, a2, -⟩ := mem_UL.1 h1
    refine mem_product.2 ⟨mem_powerset.2 (filter_subset _ _), mem_UL.2 ⟨?_, ?_, ?_⟩⟩
    · exact (a1.flipC _).add le_rfl (hL.trans h2) _ _
    · refine (size_add _ _ le_rfl (hL.trans h2) _ _).trans ?_
      change size (flipC _ t) + _ = _
      rw [size_flipC, a2]; ring
    · intro i i1 i2
      refine le_trans (flip_good hs hq h1 h2 h3 i2) (le_of_eq ?_)
      refine Eq.trans ?_ (V_add _ _ le_rfl (hL.trans h2) _ _ i).symm
      rw [min_eq_right i1]
      change _ = V (flipC _ t) i + _
      push_cast; ring
  · intro t _ t' _ h
    simp only [Φ, Prod.mk.injEq, add_left_inj] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [← h1] at h2 h3 h4
    rw [← flipC_flipC (flipSet L s (neg L s t)) t, ← flipC_flipC (flipSet L s (neg L s t)) t']
    exact congrArg _ (Prod.ext h2 (Prod.ext h3 h4))

end Forcibly
