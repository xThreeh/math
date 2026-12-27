import GraphicalPartitionsFormula.Connected
import GraphicalPartitionsFormula.Recurrence
import GraphicalPartitionsFormula.Total
import GraphicalPartitionsFormula.Upper

/-!
# The proportion of the exceptions

The graphical partitions of `2n` that are not connected graphical are `p(0) + ... + p(n-2)`. This is at most
`2 √α exp (π √(2n/3))`, with `α = π / √(6n)`. The number of graphical partitions of `2n` is at least that of the partitions
of `2n` without parts equal to 1, by Erdős and Richmond, and this is at least `c exp (π √(4n/3)) / (2n) ^ (7/4)`.
-/

open Finset Real Asymptotics Filter

namespace GraphicalPartitionsFormula

/-- The parts of a diagram. -/
def rows (μ : YoungDiagram) : Multiset ℕ := (range (μ.colLen 0)).val.map μ.rowLen

theorem rows_eq (μ : YoungDiagram) : rows μ = (μ.rowLens : Multiset ℕ) := rfl

theorem rows_sum (μ : YoungDiagram) : (rows μ).sum = μ.card :=
  (Diagram.card_eq_sum μ (μ.colLen 0) le_rfl).symm

theorem rows_pos (μ : YoungDiagram) {i : ℕ} (h : i ∈ rows μ) : 0 < i := by
  rw [rows_eq, Multiset.mem_coe] at h
  exact μ.pos_of_mem_rowLens i h

theorem rows_card (μ : YoungDiagram) : (rows μ).card = μ.colLen 0 := by simp [rows]

theorem rows_inj : Function.Injective rows := by
  intro μ ν h
  rw [rows_eq, rows_eq, Multiset.coe_eq_coe] at h
  have h1 : μ.rowLens = ν.rowLens := h.eq_of_sortedGE μ.rowLens_sorted ν.rowLens_sorted
  exact YoungDiagram.equivListRowLens.injective (Subtype.ext h1)

theorem rows_surj {N : ℕ} (p : Nat.Partition N) : ∃ μ ∈ Diagram.Parts N, rows μ = p.parts := by
  let w : List ℕ := p.parts.sort (· ≥ ·)
  have hs : w.SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
  have hpos : ∀ x ∈ w, 0 < x := fun x hx => p.parts_pos ((Multiset.mem_sort _).1 hx)
  have e : rows (YoungDiagram.ofRowLens w hs) = p.parts := by
    rw [rows_eq, YoungDiagram.rowLens_ofRowLens_eq_self hpos]
    exact Multiset.sort_eq _ _
  exact ⟨_, Diagram.mem_Parts.2 (by rw [← rows_sum, e, p.parts_sum]), e⟩

theorem card_partition_le (N : ℕ) : Fintype.card (Nat.Partition N) ≤ (Diagram.Parts N).card := by
  classical
  have h : (univ.image fun p : Nat.Partition N => p.parts) ⊆ (Diagram.Parts N).image rows := by
    intro s hs
    obtain ⟨p, -, rfl⟩ := mem_image.1 hs
    obtain ⟨μ, h1, h2⟩ := rows_surj p
    exact mem_image.2 ⟨μ, h1, h2⟩
  calc _ = (univ.image fun p : Nat.Partition N => p.parts).card :=
        (card_image_of_injective _ fun _ _ => Nat.Partition.ext).symm
    _ ≤ _ := (card_le_card h).trans card_image_le

open Classical in
/-- The number of graphical partitions of `2n`. -/
noncomputable def g (n : ℕ) : ℕ := (univ.filter fun p : Nat.Partition (2 * n) => Graphical p).card

open Classical in
/-- The number of connected graphical partitions of `2n`. -/
noncomputable def a (n : ℕ) : ℕ := (univ.filter fun p : Nat.Partition (2 * n) => ConnGraphical p).card

theorem A_le_g (n : ℕ) : Diagram.A n ≤ g n := by
  classical
  let φ : YoungDiagram → Nat.Partition (2 * n) := fun μ =>
    if h : μ.card = 2 * n then ⟨rows μ, fun hi => rows_pos μ hi, by rw [rows_sum, h]⟩ else default
  have hφ : ∀ μ, μ.card = 2 * n → (φ μ).parts = rows μ := fun μ h => by simp only [φ, dif_pos h]
  refine card_le_card_of_injOn φ (fun μ hμ => ?_) fun μ hμ ν hν h => ?_
  · obtain ⟨h1, G, hG⟩ := Diagram.mem_GP.1 (mem_coe.1 hμ)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have e : (φ μ).parts.card = μ.colLen 0 := by rw [hφ μ h1, rows_card]
    unfold Graphical
    rw [e]
    refine ⟨G, ?_⟩
    rw [hφ μ h1, degs, rows, Multiset.map_congr rfl fun v _ => hG v]
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, map_val, Multiset.map_map]
    rfl
  · have h1 := (Diagram.mem_GP.1 (mem_coe.1 hμ)).1
    have h2 := (Diagram.mem_GP.1 (mem_coe.1 hν)).1
    exact rows_inj (by rw [← hφ μ h1, ← hφ ν h2, h])

/-- The lower bound for the number of graphical partitions. -/
theorem g_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * f (2 * n) ≤ g n := by
  obtain ⟨c, hc, h⟩ := growth (fun N => (Diagram.q N : ℝ)) (fun N hN => by exact_mod_cast Diagram.one_le_q N hN)
    (fun N Q => by exact_mod_cast Diagram.recurrence N Q)
  refine ⟨c, hc, fun n hn => (h (2 * n) (by omega)).trans ?_⟩
  have h1 := Diagram.p_add_q (2 * n) (by omega)
  have h2 : Diagram.p (2 * n) ≤ Diagram.A n + Diagram.p (2 * n - 1) := Diagram.erdosRichmond_card n
  have h3 := A_le_g n
  exact_mod_cast (show Diagram.q (2 * n) ≤ g n by omega)

/-- The upper bound for the number of exceptions. -/
theorem exceptions_le {n : ℕ} (hn : 2 ≤ n) : (g n : ℝ) - a n ≤ 2 * √(sad n) * E n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hα := sad_pos (show 1 ≤ n by omega)
  have hsq := sad_sq (show 1 ≤ n by omega)
  have h1 : sad n ≤ 1 := by
    by_contra hc
    have := pi_lt_d2
    have := pi_gt_three
    nlinarith
  have h2 : g n = a n + ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) := card_graphical n (by omega)
  have h3 : ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) ≤ ∑ m ∈ range (n + 1), (Diagram.Parts m).card :=
    (sum_le_sum fun j _ => card_partition_le j).trans
      (sum_le_sum_of_subset (range_subset_range.2 (by omega)))
  have h4 := (Diagram.count_le n (exp (-sad n)) (exp_pos _) (exp_neg_lt_one hα)).trans (prod_le hα n)
  set S := ∑ m ∈ range (n + 1), (Diagram.Parts m).card
  have h5 : (g n : ℝ) - a n ≤ S := by rw [h2]; push_cast; have : ((∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) ≤ S := by exact_mod_cast h3
                                      push_cast at this; linarith
  refine h5.trans ?_
  have e1 : exp (-sad n) ^ n = exp (-(sad n * n)) := by rw [← exp_nat_mul]; congr 1; ring
  have e2 : π ^ 2 / 6 / sad n = sad n * n := by rw [← hsq]; field_simp
  have e3 : E n = exp (sad n * n) * exp (sad n * n) := by
    rw [E, exponent (show 1 ≤ n by omega), ← exp_add]; congr 1; ring
  have e4 : exp (-(sad n * n)) * exp (sad n * n) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [e1, e2] at h4
  have h6 := mul_le_mul_of_nonneg_right h4 (exp_pos (sad n * n)).le
  rw [mul_assoc, e4, mul_one] at h6
  rw [e3]; linarith

theorem E_div (n : ℕ) : E n = exp (-((2 - √2) * π * √(n / 3))) * E (2 * n) := by
  rw [E, E, ← exp_add]
  congr 1
  have h1 : √(2 * (n : ℝ) / 3) = √2 * √(n / 3) := by rw [mul_div_assoc, sqrt_mul (by norm_num)]
  have h2 : √(2 * ((2 * n : ℕ) : ℝ) / 3) = 2 * √(n / 3) := by
    rw [show 2 * ((2 * n : ℕ) : ℝ) / 3 = 2 ^ 2 * (n / 3) by push_cast; ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]
  rw [h1, h2]; ring

/-- The proportion of the graphical partitions of `2n` that are not connected graphical is
`O(n ^ (3/2) exp (-(2 - √2) π √(n/3)))`. -/
theorem proportion : (fun n : ℕ => ((g n : ℝ) - a n) / g n) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * exp (-((2 - √2) * π * √(n / 3))) := by
  obtain ⟨c, hc, h⟩ := g_lower
  refine IsBigO.of_bound (16 / c) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 := h n (by omega)
  have h2 := exceptions_le hn
  have hf := f_pos (show 1 ≤ 2 * n by omega)
  have hg : 0 < (g n : ℝ) := (mul_pos hc hf).trans_le h1
  have h0 : 0 ≤ (g n : ℝ) - a n := by
    have : g n = a n + ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) := card_graphical n (by omega)
    rw [this]; push_cast; rw [add_sub_cancel_left]; positivity
  rw [norm_of_nonneg (div_nonneg h0 hg.le), norm_of_nonneg (by positivity), div_le_iff₀ hg]
  have r1 : √(sad n) ≤ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e0 : ((n : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 = 1 / √n := by
      have x : (-(1 / 4) : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 2) := by norm_num
      rw [← rpow_natCast, ← rpow_mul hn0.le, x, rpow_neg hn0.le, sqrt_eq_rpow, one_div ((n : ℝ) ^ (1 / 2 : ℝ))]
    have e : (2 * (n : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 = 4 / √n := by
      rw [mul_pow, e0]; ring
    rw [e, sad]
    have h3 : √(n : ℝ) ≤ √(6 * n) := sqrt_le_sqrt (by linarith)
    exact div_le_div₀ (by norm_num) (by linarith [pi_lt_d2]) (sqrt_pos.2 hn0) h3
  have r2 : (((2 * n : ℕ) : ℝ)) ^ (7 / 4 : ℝ) ≤ 4 * (n : ℝ) ^ (7 / 4 : ℝ) := by
    push_cast
    rw [mul_rpow (by norm_num) hn0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ (7 / 4 : ℝ) ≤ 2 ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have r3 : (n : ℝ) ^ (-(1 / 4) : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← rpow_add hn0]; norm_num
  set X := exp (-((2 - √2) * π * √((n : ℝ) / 3))) with hX
  have hX0 : 0 < X := exp_pos _
  have hE : E (2 * n) = f (2 * n) * (((2 * n : ℕ) : ℝ)) ^ (7 / 4 : ℝ) := by
    unfold f; field_simp
  calc (g n : ℝ) - a n ≤ 2 * √(sad n) * E n := h2
    _ = 2 * √(sad n) * (X * (f (2 * n) * (((2 * n : ℕ) : ℝ)) ^ (7 / 4 : ℝ))) := by rw [E_div, hE]
    _ ≤ 2 * (2 * (n : ℝ) ^ (-(1 / 4) : ℝ)) * (X * (f (2 * n) * (4 * (n : ℝ) ^ (7 / 4 : ℝ)))) := by gcongr
    _ = 16 / c * ((n : ℝ) ^ (3 / 2 : ℝ) * X) * (c * f (2 * n)) := by rw [← r3]; field_simp; ring
    _ ≤ _ := by gcongr

end GraphicalPartitionsFormula
