import ForciblyConnected.Boltzmann
import ForciblyConnected.Estimates

/-!
# Almost no graphical partition is forcibly connected

The theorem of the note. The four results taken from the literature are the hypotheses
`NashWilliams`, `HardyRamanujan`, `PartitionDifference` and `ErdosRichmond`.
-/

open Finset Real Filter Topology

namespace Forcibly

/-- The number of partitions of `N`. -/
noncomputable def p (N : ℕ) : ℕ := (Parts N).card

/-- `exp (π √(2N/3))`. -/
noncomputable def E (N : ℕ) : ℝ := exp (π * √(2 * N / 3))

/-- Hardy and Ramanujan: `p(N) ~ exp(π √(2N/3)) / (4 √3 N)`. -/
def HardyRamanujan : Prop :=
  Tendsto (fun N : ℕ => (p N : ℝ) / (E N / (4 * √3 * N))) atTop (𝓝 1)

/-- `p(N) - p(N-1) ~ π / √(6N) * p(N)` (Erdos and Richmond 1993, p. 59). -/
def PartitionDifference : Prop :=
  Tendsto (fun N : ℕ => ((p N : ℝ) - p (N - 1)) / (π / √(6 * N) * p N)) atTop (𝓝 1)

/-- Erdos and Richmond 1993: `A(n) ≥ p(2n) - p(2n-1)`. -/
def ErdosRichmond : Prop := ∀ n : ℕ, 1 ≤ n → p (2 * n) ≤ A n + p (2 * n - 1)

theorem A_lower (HR : HardyRamanujan) (PD : PartitionDifference) (ER : ErdosRichmond) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (E (2 * n) / ((2 * n : ℕ) * √(2 * n : ℕ))) ≤ A n := by
  refine ⟨1 / (8 * √3) * (π / (2 * √6)), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have h1 := ht.eventually (HR.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  have h2 := ht.eventually (PD.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n h1 h2 hn
  have h3 : (p (2 * n) : ℝ) ≤ A n + p (2 * n - 1) := by exact_mod_cast ER n hn
  set N := 2 * n with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hE : 0 < E N := exp_pos _
  have h1' := (lt_div_iff₀ (by positivity)).1 h1
  have hp : (0 : ℝ) < p N := lt_trans (by positivity) h1'
  have h2' := (lt_div_iff₀ (by positivity)).1 h2
  have hs : √(6 * (N : ℝ)) = √6 * √N := sqrt_mul (by norm_num) _
  rw [hs] at h2'
  have hsN : 0 < √(N : ℝ) := sqrt_pos.2 hN0
  calc _ = 1 / 2 * (π / (√6 * √N)) * (1 / 2 * (E N / (4 * √3 * N))) := by field_simp; ring
    _ ≤ 1 / 2 * (π / (√6 * √N)) * p N := mul_le_mul_of_nonneg_left h1'.le (by positivity)
    _ ≤ A n := by linarith

theorem prod_split (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (N J : ℕ) (hJ : J ≤ N) :
    ∏ i ∈ range N, 1 / (1 - x ^ ex J i) = (∏ i ∈ range N, 1 / (1 - x ^ (i + 1)))
      * ∏ i ∈ range J, (1 - x ^ (i + 1)) / (1 - x ^ (i + 1 + J)) := by
  have e : ∏ i ∈ range J, (1 - x ^ (i + 1)) / (1 - x ^ (i + 1 + J))
      = ∏ i ∈ range N, if i < J then (1 - x ^ (i + 1)) / (1 - x ^ (i + 1 + J)) else 1 := by
    rw [← prod_subset (range_subset_range.2 hJ)]
    · exact prod_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi)]
    · intro i _ hi
      rw [if_neg (fun h => hi (mem_range.2 h))]
  rw [e, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h2 : 1 - x ^ (i + 1) ≠ 0 := by
    have := pow_lt_one₀ h0.le h1 (show i + 1 ≠ 0 by omega)
    linarith
  unfold ex
  split_ifs
  · field_simp
  · simp

/-- Lemma 5, first part, with explicit constants. -/
theorem small_gaps (N J g : ℕ) (hN : 1 ≤ N) (hJ1 : 1 ≤ J) (hJN : J ≤ N)
    (hlog : 3 * log N ≤ J) (hsm : π / √(6 * N) * (J : ℝ) ^ 2 ≤ 1 / 2)
    (hg : (g : ℝ) ≤ 1 / (2 * (π / √(6 * N)))) :
    (((Parts N).filter fun l => l.rowLen 0 - l.rowLen J ≤ g).card : ℝ)
      ≤ 4 * J * (E N / (N : ℝ) ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : 0 < √(6 * (N : ℝ)) := sqrt_pos.2 (by positivity)
  set α : ℝ := π / √(6 * N) with hα
  have hα0 : 0 < α := by positivity
  set x := exp (-α) with hx
  have h0 : 0 < x := exp_pos _
  have h1 : x < 1 := exp_neg_lt_one (by linarith)
  have key := gap_count N J g hJN x h0 h1
  rw [prod_split x h0 h1 N J hJN] at key
  have hP := prod_le α hα0 N
  have hR := ratio_le α hα0 J hJ1 hsm
  have nnR : 0 ≤ ∏ i ∈ range J, (1 - x ^ (i + 1)) / (1 - x ^ (i + 1 + J)) :=
    prod_nonneg fun i _ => div_nonneg (sub_nonneg.2 (pow_le_one₀ h0.le h1.le))
      (sub_nonneg.2 (pow_le_one₀ h0.le h1.le))
  have key2 := key.trans (mul_le_mul hP hR nnR (exp_pos _).le)
  have pw : ∀ k : ℕ, x ^ k = exp (-(α * k)) := by
    intro k; rw [hx, ← exp_nat_mul]; congr 1; ring
  have low : exp (-(α * N)) * exp (-((J : ℝ) / 2)) ≤ x ^ N * x ^ (J * g) := by
    rw [pw, pw]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (exp_pos _).le
    push_cast
    have : α * g ≤ 1 / 2 := by
      calc α * g ≤ α * (1 / (2 * α)) := mul_le_mul_of_nonneg_left hg hα0.le
        _ = 1 / 2 := by field_simp
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith
  set G : ℝ := (((Parts N).filter fun l => l.rowLen 0 - l.rowLen J ≤ g).card : ℝ) with hG
  have hG0 : 0 ≤ G := Nat.cast_nonneg _
  have key3 := (mul_le_mul_of_nonneg_left low hG0).trans key2
  -- the exponent
  have hsq : √(6 * (N : ℝ)) ^ 2 = 6 * N := sq_sqrt (by positivity)
  have hexp : α * N + π ^ 2 / 6 / α = π * √(2 * N / 3) := by
    have e1 : √(2 * (N : ℝ) / 3) = √(6 * N) / 3 := by
      rw [show 2 * (N : ℝ) / 3 = 6 * N / 3 ^ 2 by ring, sqrt_div (by positivity),
        sqrt_sq (by norm_num)]
    have e2 : (N : ℝ) = √(6 * N) ^ 2 / 6 := by rw [hsq]; ring
    rw [e1, hα]
    have e3 : π / √(6 * (N : ℝ)) * N = π * √(6 * N) / 6 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hr.ne' (by norm_num)]
      linear_combination (-π) * hsq
    rw [e3]
    field_simp
    ring
  have hfour : exp ((J : ℝ) / 2) / 4 ^ J ≤ 1 / (N : ℝ) ^ 2 := by
    have e4 : (4 : ℝ) ^ J = exp (J * (2 * log 2)) := by
      rw [show J * (2 * log 2) = (J : ℝ) * log (2 ^ 2) by rw [log_pow]; push_cast; ring,
        exp_nat_mul, exp_log (by norm_num)]
      norm_num
    have e5 : 1 / (N : ℝ) ^ 2 = exp (-(2 * log N)) := by
      rw [exp_neg, show 2 * log (N : ℝ) = log ((N : ℝ) ^ 2) by rw [log_pow]; push_cast; ring,
        exp_log (by positivity), one_div]
    rw [e4, e5, ← exp_sub]
    refine exp_le_exp.2 ?_
    have hl2 := log_two_gt_d9
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith
  have hG1 : G = G * (exp (-(α * N)) * exp (-((J : ℝ) / 2))) * (exp (α * N) * exp ((J : ℝ) / 2)) := by
    have a : exp (-(α * N)) * exp (α * N) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have b : exp (-((J : ℝ) / 2)) * exp ((J : ℝ) / 2) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    linear_combination (-G * exp (-((J : ℝ) / 2)) * exp ((J : ℝ) / 2)) * a - G * b
  rw [hG1]
  calc _ ≤ exp (π ^ 2 / 6 / α) * (4 * J / 4 ^ J) * (exp (α * N) * exp ((J : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right key3 (by positivity)
    _ = 4 * J * (E N * (exp ((J : ℝ) / 2) / 4 ^ J)) := by
        rw [E, ← hexp, exp_add]; ring
    _ ≤ 4 * J * (E N * (1 / (N : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfour (exp_pos _).le)
          (by positivity)
    _ = _ := by ring

theorem W_lower (l : YoungDiagram) (J : ℕ) : l.rowLen 0 - l.rowLen J ≤ 2 * W J l + J := by
  have h := gap_sum _ (anti_row l) J
  have h2 : ∑ i ∈ range J, (l.rowLen i - l.rowLen (i + 1))
      ≤ ∑ i ∈ range J, (2 * ((l.rowLen i - l.rowLen (i + 1)) / 2) + 1) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul, mul_one] at h2
  unfold W
  omega

theorem eventually_log : ∀ᶠ N : ℕ in atTop, 64 * log N ^ 2 ≤ √(N : ℝ) ∧ 1 ≤ log N := by
  have ht : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := ht.eventually
    ((isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 / 256 by norm_num))
  have h2 := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)
  filter_upwards [h1, h2] with N h1 h2
  refine ⟨?_, h2⟩
  rw [log_sqrt (Nat.cast_nonneg N)] at h1
  simp only [id, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)] at h1
  rw [abs_of_nonneg (sq_nonneg (log (N : ℝ) / 2))] at h1
  linarith

/-- Lemma 5, second part, with explicit constants. -/
theorem small_durfee (N J : ℕ) (hN4 : 4 ≤ N) (hL1 : 1 ≤ log N) (hL2 : 64 * log N ^ 2 ≤ √(N : ℝ))
    (hJ4 : (J : ℝ) ≤ 4 * log N) :
    (((Parts N).filter fun l => (J, J) ∉ l).card : ℝ) ≤ E N / (N : ℝ) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set L := log (N : ℝ) with hLdef
  set r := √(N : ℝ) with hrdef
  have h1 : (((Parts N).filter fun l => (J, J) ∉ l).card : ℝ) ≤ ((N : ℝ) + 1) ^ (2 * J) := by
    exact_mod_cast durfee_count N J
  refine h1.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have e1 : ((N : ℝ) + 1) ^ (2 * J) = exp (2 * J * log ((N : ℝ) + 1)) := by
    rw [show 2 * (J : ℝ) * log ((N : ℝ) + 1) = ((2 * J : ℕ) : ℝ) * log ((N : ℝ) + 1) by
      push_cast; ring, exp_nat_mul, exp_log (by positivity)]
  have e2 : (N : ℝ) ^ 2 = exp (2 * L) := by
    rw [show 2 * L = ((2 : ℕ) : ℝ) * log (N : ℝ) by push_cast; ring, exp_nat_mul, exp_log hN0]
  rw [e1, e2, ← exp_add, E]
  refine exp_le_exp.2 ?_
  have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have e3 : log ((N : ℝ) + 1) ≤ 2 * L := by
    rw [show 2 * L = log ((N : ℝ) ^ 2) by rw [log_pow]; push_cast; ring]
    exact log_le_log (by positivity) (by nlinarith)
  have e4 : r ≤ π * √(2 * N / 3) := by
    have : r ≤ 3 * √(2 * N / 3) := by
      rw [show (3 : ℝ) = √(3 ^ 2) by rw [sqrt_sq (by norm_num)], ← sqrt_mul (by positivity)]
      exact sqrt_le_sqrt (by rw [sqrt_sq (by norm_num)]; linarith)
    exact this.trans (mul_le_mul_of_nonneg_right pi_gt_three.le (sqrt_nonneg _))
  have e5 : 2 * (J : ℝ) * log ((N : ℝ) + 1) ≤ 2 * (4 * L) * (2 * L) := by
    have : 0 ≤ log ((N : ℝ) + 1) := log_nonneg (by linarith)
    gcongr
  nlinarith

set_option maxHeartbeats 1000000 in
theorem second_eventually (NW : NashWilliams) (HR : HardyRamanujan) (PD : PartitionDifference)
    (ER : ErdosRichmond) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (A n : ℝ) - A (n - 1) ≤ C * (log n / √n) * A n := by
  classical
  obtain ⟨c, hc, hA⟩ := A_lower HR PD ER
  refine ⟨8 * (32 + 5 / c), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  filter_upwards [hA, ht.eventually eventually_log, eventually_ge_atTop 2] with n hA hL hn
  obtain ⟨hL2, hL1⟩ := hL
  have hcrit : ((Crit n).card : ℝ) = (A n : ℝ) - A (n - 1) := by
    rw [← card_Crit n hn]; push_cast; ring
  rw [← hcrit]
  have hlogN : log ((2 * n : ℕ) : ℝ) ≤ 2 * log n := by
    push_cast
    have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (by norm_num) h2n]
  have hsqn : √(n : ℝ) ≤ √((2 * n : ℕ) : ℝ) :=
    sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hsn0 : 0 < √(n : ℝ) := sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  set N := 2 * n with hN
  have hN4 : 4 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set L := log (N : ℝ) with hLdef
  set r := √(N : ℝ) with hrdef
  have hr0 : 0 < r := sqrt_pos.2 hN0
  have hrr : r * r = N := mul_self_sqrt hN0.le
  set J := ⌈3 * L⌉₊ with hJdef
  have hJ3 : 3 * L ≤ J := Nat.le_ceil _
  have hJ4 : (J : ℝ) ≤ 4 * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * L by linarith)
    linarith
  have hJ1' : (1 : ℝ) ≤ J := by linarith
  have hJ1 : 1 ≤ J := by exact_mod_cast hJ1'
  have hr64 : 64 * L ≤ r := by nlinarith
  have hJr : 16 * (J : ℝ) ≤ r := by linarith
  have hJN : J ≤ N := by
    have : (J : ℝ) ≤ N := by rw [← hrr]; nlinarith
    exact_mod_cast this
  -- the parameter
  have hs6 : √(6 * (N : ℝ)) = √6 * r := sqrt_mul (by norm_num) _
  have h6a : 2 ≤ √(6 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  have hpi := pi_le_four
  have hpi3 := pi_gt_three
  have hα2 : π / √(6 * N) ≤ 2 / r := by
    rw [hs6, div_le_div_iff₀ (by positivity) hr0]
    nlinarith
  have hα0 : 0 < π / √(6 * (N : ℝ)) := by rw [hs6]; positivity
  set α := π / √(6 * (N : ℝ)) with hα
  have hsm : α * (J : ℝ) ^ 2 ≤ 1 / 2 := by
    calc α * (J : ℝ) ^ 2 ≤ 2 / r * (4 * L) ^ 2 := by gcongr
      _ = 32 * L ^ 2 / r := by ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hr0 (by norm_num)]; linarith
  set s := 1 / (2 * α) with hs
  have hs4 : r / 4 ≤ s := by
    rw [hs, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := (le_div_iff₀ hr0).1 hα2
    linarith
  set g := ⌊s⌋₊ with hg
  have hgs : (g : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hG := small_gaps N J g (by omega) hJ1 hJN hJ3 hsm hgs
  -- small Durfee square
  have hD : (((Parts N).filter fun l => (J, J) ∉ l).card : ℝ) ≤ E N / (N : ℝ) ^ 2 :=
    small_durfee N J hN4 hL1 hL2 hJ4
  -- large gaps
  set B := (Crit n).filter fun l => (J, J) ∈ l ∧ ¬ l.rowLen 0 - l.rowLen J ≤ g with hB
  have hBc : (B.card : ℝ) * (r / 32) ≤ J * A n := by
    have h1 : ∑ l ∈ B, W J l ≤ 2 * J * A n := by
      refine le_trans (sum_le_sum_of_subset ?_) (weight_le NW n J hn)
      intro l hl
      obtain ⟨a, b, _⟩ := mem_filter.1 hl
      exact mem_filter.2 ⟨a, b⟩
    have h2 : ∀ l ∈ B, r / 16 ≤ (W J l : ℝ) := by
      intro l hl
      obtain ⟨_, _, b⟩ := mem_filter.1 hl
      have h3 := W_lower l J
      have h4 : g + 1 ≤ 2 * W J l + J := by omega
      have h5 : (g : ℝ) + 1 ≤ 2 * W J l + J := by exact_mod_cast h4
      have h6 : s < g + 1 := Nat.lt_floor_add_one s
      linarith
    have h3 : (B.card : ℝ) * (r / 16) ≤ ∑ l ∈ B, (W J l : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum h2
    have h4 : (∑ l ∈ B, (W J l : ℝ)) ≤ 2 * J * A n := by exact_mod_cast h1
    linarith
  have hsub : Crit n ⊆ (((Parts N).filter fun l => (J, J) ∉ l) ∪
      ((Parts N).filter fun l => l.rowLen 0 - l.rowLen J ≤ g)) ∪ B := by
    intro l hl
    have hp : l ∈ Parts N := mem_Parts.2 (mem_GP.1 (mem_sdiff.1 hl).1).1
    by_cases h1 : (J, J) ∈ l
    · by_cases h2 : l.rowLen 0 - l.rowLen J ≤ g
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hp, h2⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hl, h1, h2⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hp, h1⟩))
  have htot : ((Crit n).card : ℝ) ≤ E N / (N : ℝ) ^ 2 + 4 * J * (E N / (N : ℝ) ^ 2) + B.card := by
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have h2 : ((Crit n).card : ℝ) ≤ (((Parts N).filter fun l => (J, J) ∉ l).card : ℝ)
        + (((Parts N).filter fun l => l.rowLen 0 - l.rowLen J ≤ g).card : ℝ) + B.card := by
      exact_mod_cast h1
    linarith
  have hE : E N / (N : ℝ) ^ 2 ≤ A n / (c * r) := by
    rw [le_div_iff₀ (by positivity)]
    calc E N / (N : ℝ) ^ 2 * (c * r) = c * (E N / (N * r)) := by
          rw [← hrr]; field_simp
      _ ≤ A n := hA
  have hBc' : (B.card : ℝ) ≤ 32 * J * A n / r := by
    rw [le_div_iff₀ hr0]; linarith
  have hEnn : 0 ≤ E N / (N : ℝ) ^ 2 := div_nonneg (exp_pos _).le (by positivity)
  have hAn : (0 : ℝ) ≤ A n := Nat.cast_nonneg _
  have hlogn : 0 ≤ log (n : ℝ) := by linarith
  calc ((Crit n).card : ℝ) ≤ 5 * J * (E N / (N : ℝ) ^ 2) + B.card := by nlinarith
    _ ≤ 5 * J * (A n / (c * r)) + 32 * J * A n / r := by gcongr
    _ = (32 + 5 / c) * (J / r) * A n := by field_simp; ring
    _ ≤ (32 + 5 / c) * (8 * log n / √n) * A n := by
        have : (J : ℝ) ≤ 8 * log n := by linarith
        gcongr
    _ = _ := by ring

/-- The theorem of the note. -/
theorem main (NW : NashWilliams) (HR : HardyRamanujan) (PD : PartitionDifference)
    (ER : ErdosRichmond) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (F n : ℝ) ≤ (A n : ℝ) - A (n - 1) ∧
      (A n : ℝ) - A (n - 1) ≤ C * (log n / √n) * A n := by
  obtain ⟨C, hC, hev⟩ := second_eventually NW HR PD ER
  obtain ⟨m, hm⟩ := eventually_atTop.1 hev
  refine ⟨max C (√m / log 2), fun n hn => ⟨?_, ?_⟩⟩
  · have : (F n : ℝ) + A (n - 1) ≤ A n := by exact_mod_cast F_add_le n hn
    linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hln : log 2 ≤ log n := log_le_log (by norm_num) hn2
  have hsn : 0 < √(n : ℝ) := sqrt_pos.2 (by linarith)
  have hAn : (0 : ℝ) ≤ A n := Nat.cast_nonneg _
  have hq : 0 ≤ log n / √(n : ℝ) := div_nonneg (by linarith) hsn.le
  rcases le_total m n with h | h
  · refine (hm n h).trans ?_
    gcongr
    exact le_max_left _ _
  · have hsm : √(n : ℝ) ≤ √(m : ℝ) := sqrt_le_sqrt (by exact_mod_cast h)
    have h1 : 1 ≤ √(m : ℝ) / log 2 * (log n / √n) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
      calc log 2 * √(n : ℝ) ≤ log n * √(m : ℝ) := by gcongr
        _ = _ := mul_comm _ _
    have h2 : 1 ≤ max C (√(m : ℝ) / log 2) * (log n / √n) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
    have h3 : (0 : ℝ) ≤ A (n - 1) := Nat.cast_nonneg _
    nlinarith

theorem log_div_sqrt : Tendsto (fun n : ℕ => log n / √(n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero.comp ht).const_mul 2
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp, id, pow_one]
  rw [log_sqrt (Nat.cast_nonneg n)]
  ring

/-- `A(n-1) / A(n) → 1`. -/
theorem ratio_tendsto (NW : NashWilliams) (HR : HardyRamanujan) (PD : PartitionDifference)
    (ER : ErdosRichmond) : Tendsto (fun n : ℕ => (A (n - 1) : ℝ) / A n) atTop (𝓝 1) := by
  obtain ⟨C, h⟩ := main NW HR PD ER
  obtain ⟨c, hc, hA⟩ := A_lower HR PD ER
  have hl := (log_div_sqrt.const_mul C).const_sub 1
  rw [mul_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [hA, eventually_ge_atTop 2] with n hA hn
    have hN0 : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
    have hE : 0 < E (2 * n) := exp_pos _
    have hs := sqrt_pos.2 hN0
    have hpos : (0 : ℝ) < A n := lt_of_lt_of_le (by positivity) hA
    obtain ⟨h1, h2⟩ := h n hn
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_one hpos]
    have : (0 : ℝ) ≤ F n := Nat.cast_nonneg _
    linarith

/-- Wang's conjecture: `F(n) / A(n) → 0`. -/
theorem wang_conjecture (NW : NashWilliams) (HR : HardyRamanujan) (PD : PartitionDifference)
    (ER : ErdosRichmond) : Tendsto (fun n : ℕ => (F n : ℝ) / A n) atTop (𝓝 0) := by
  have h := (ratio_tendsto NW HR PD ER).const_sub 1
  rw [sub_self] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : (F n : ℝ) + A (n - 1) ≤ A n := by exact_mod_cast F_add_le n hn
    rcases (Nat.cast_nonneg (α := ℝ) (A n)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [div_le_iff₀ h0, sub_mul, div_mul_cancel₀ _ h0.ne']; linarith

end Forcibly
