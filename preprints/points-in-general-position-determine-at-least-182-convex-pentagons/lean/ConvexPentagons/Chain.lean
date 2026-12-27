import ConvexPentagons.Geometry
import ConvexPentagons.Program

/-!
Every set of points is built up from three of them by adding, each time, a point of largest degree.
-/
open Finset
namespace ConvexPentagons
variable {ι : Type*} [DecidableEq ι] (s : ι → ι → ι → Bool)

/-- Five labels that are the corners of a convex pentagon. -/
def Pent (T : Finset ι) : Prop := T.card = 5 ∧ ∃ a b c d e, T = {a, b, c, d, e} ∧ Corner s a b c d e

open Classical in
/-- The number of convex pentagons. -/
noncomputable def total (F : Finset ι) : ℕ := ((F.powersetCard 5).filter (Pent s)).card

open Classical in
/-- The number of convex pentagons with the corner `p`. -/
noncomputable def degree (F : Finset ι) (p : ι) : ℕ := ((F.powersetCard 5).filter fun T => Pent s T ∧ p ∈ T).card

variable {s}

theorem total_insert {F : Finset ι} {p : ι} (hp : p ∉ F) :
    total s (insert p F) = total s F + degree s (insert p F) p := by
  classical
  unfold total degree
  rw [← card_union_of_disjoint]
  · congr 1
    ext T
    simp only [mem_filter, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h : p ∈ T
      · exact Or.inr ⟨⟨h1, h2⟩, h3, h⟩
      · exact Or.inl ⟨⟨(subset_insert_iff_of_notMem h).mp h1, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3, _⟩)
      · exact ⟨⟨h1.trans (subset_insert _ _), h2⟩, h3⟩
      · exact ⟨⟨h1, h2⟩, h3⟩
  · rw [disjoint_left]
    intro T h1 h2
    simp only [mem_filter, mem_powersetCard] at h1 h2
    exact hp (h1.1.1 h2.2.2)

theorem sum_degree (F : Finset ι) : ∑ p ∈ F, degree s F p = 5 * total s F := by
  classical
  unfold total degree
  have h : ∀ p, ((F.powersetCard 5).filter fun T => Pent s T ∧ p ∈ T).card =
      ∑ T ∈ (F.powersetCard 5).filter (Pent s), if p ∈ T then 1 else 0 := by
    intro p
    rw [← filter_filter, card_filter]
  simp only [h]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T hT => ?_
  simp only [mem_filter, mem_powersetCard] at hT
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hT.1.1, hT.1.2]

theorem degree_mono {F G : Finset ι} (h : F ⊆ G) (p : ι) : degree s F p ≤ degree s G p := by
  classical
  exact card_le_card (filter_subset_filter _ (powersetCard_mono h))

theorem exists_max_degree {F : Finset ι} (h : F.Nonempty) : ∃ p ∈ F, ∀ q ∈ F, degree s F q ≤ degree s F p :=
  F.exists_max_image _ h

variable (s)

/-- How many points of `F` are to the left of the line from `p` to `q`. -/
def left (F : Finset ι) (p q : ι) : ℕ := (F.filter fun x => x ≠ p ∧ x ≠ q ∧ s p q x = true).card

/-- A number that chooses among the points of largest degree. -/
noncomputable def tie (F : Finset ι) (p : ι) : ℕ :=
  ∑ q ∈ F, if q = p then 0 else (degree s F q * 67 + left s F p q * (F.card - 2 - left s F p q)) ^ 2

/-- The point `p` is the one to remove from `G`, or tied with it. -/
def Top (G : Finset ι) (p : ι) : Prop :=
  ∀ q ∈ G, degree s G q < degree s G p ∨ (degree s G q = degree s G p ∧ tie s G q ≤ tie s G p)

variable {s}

theorem Top.le {G : Finset ι} {p : ι} (h : Top s G p) : ∀ q ∈ G, degree s G q ≤ degree s G p := fun q hq => by
  rcases h q hq with h | h
  · exact h.le
  · exact h.1.le

theorem exists_top {F : Finset ι} (h : F.Nonempty) : ∃ p ∈ F, Top s F p := by
  classical
  obtain ⟨p, hp, hm⟩ := exists_max_degree (s := s) h
  obtain ⟨r, hr, hr'⟩ := (F.filter fun q => degree s F q = degree s F p).exists_max_image (tie s F) ⟨p, by simp [hp]⟩
  rw [mem_filter] at hr
  refine ⟨r, hr.1, fun q hq => ?_⟩
  rcases (hm q hq).lt_or_eq with g | g
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, hr' q (by simp [hq, g])⟩

variable (s)

/-- The sets that lead to a set of `N` points with at most `T` convex pentagons by adding points of largest degree. -/
inductive Reach (N T : ℕ) : Finset ι → Prop
  | top {F} : F.card = N → total s F ≤ T → Reach N T F
  | step {F p} : p ∉ F → Top s (insert p F) p →
      Reach N T (insert p F) → Reach N T F

variable {s}

theorem exists_reach {N T : ℕ} {F : Finset ι} (hF : F.card = N) (hT : total s F ≤ T) :
    ∀ k ≤ N, ∃ G ⊆ F, G.card = N - k ∧ Reach s N T G := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨F, subset_rfl, by simpa using hF, .top hF hT⟩
  | succ k ih =>
    intro hk
    obtain ⟨G, hG, hc, hR⟩ := ih (by omega)
    obtain ⟨p, hp, hm⟩ := exists_top (s := s) (F := G) (card_pos.mp (by omega))
    have e : insert p (G.erase p) = G := insert_erase hp
    refine ⟨G.erase p, (erase_subset _ _).trans hG, by rw [card_erase_of_mem hp]; omega, ?_⟩
    exact .step (p := p) (notMem_erase _ _) (by rw [e]; exact hm) (by rw [e]; exact hR)

theorem feasible_mono {T : ℕ} : ∀ {k n t t' d d' : ℕ}, t ≤ t' → d ≤ d' → feasible T k n t' d' = true →
    feasible T k n t d = true
  | 0, _, _, _, _, _, h, _, H => by simp only [feasible, decide_eq_true_eq] at *; omega
  | k + 1, n, t, t', d, d', h, h', H => by
    have : (5 * t + (n - 5)) / (n - 4) ≤ (5 * t' + (n - 5)) / (n - 4) := Nat.div_le_div_right (by omega)
    have hd : max d ((5 * t + (n - 5)) / (n - 4)) ≤ max d' ((5 * t' + (n - 5)) / (n - 4)) := max_le_max h' this
    change feasible T k (n + 1) (t + max d ((5 * t + (n - 5)) / (n - 4))) (max d ((5 * t + (n - 5)) / (n - 4))) = true
    exact feasible_mono (Nat.add_le_add h hd) hd H

theorem total_eq_zero {F : Finset ι} (h : F.card < 5) : total s F = 0 := by
  classical
  unfold total
  rw [powersetCard_eq_empty.mpr h]; rfl

/-- The next point has at least the mean degree. -/
theorem mean_le {F : Finset ι} {p : ι} (hp : p ∉ F)
    (hm : ∀ q ∈ insert p F, degree s (insert p F) q ≤ degree s (insert p F) p) :
    (5 * total s F + (F.card - 5)) / (F.card - 4) ≤ degree s (insert p F) p := by
  rcases Nat.lt_or_ge F.card 5 with h | h
  · rw [total_eq_zero h, show F.card - 5 = 0 by omega]; simp
  have h1 := sum_degree (s := s) (insert p F)
  have h2 := sum_le_card_nsmul _ _ _ hm
  rw [card_insert_of_notMem hp, smul_eq_mul] at h2
  rw [total_insert hp] at h1
  set d := degree s (insert p F) p
  obtain ⟨m, hm'⟩ : ∃ m, F.card = m + 5 := ⟨F.card - 5, by omega⟩
  rw [hm'] at h2 ⊢
  rw [show m + 5 - 5 = m by omega, show m + 5 - 4 = m + 1 by omega]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  nlinarith

theorem Reach.feasible {N T : ℕ} {F : Finset ι} (h : Reach s N T F) :
    ∀ {d}, (d = 0 ∨ ∃ q ∈ F, d ≤ degree s F q) → F.card ≤ N ∧ ConvexPentagons.feasible T (N - F.card) F.card (total s F) d = true := by
  induction h with
  | top h1 h2 => intro d _; subst h1; simpa [ConvexPentagons.feasible] using h2
  | @step F p hp hm _ ih =>
    intro d hd
    have hle : d ≤ degree s (insert p F) p := by
      rcases hd with rfl | ⟨q, hq, h⟩
      · omega
      · exact h.trans ((degree_mono (subset_insert _ _) q).trans (hm.le q (mem_insert_of_mem hq)))
    obtain ⟨h1, h2⟩ := ih (Or.inr ⟨p, mem_insert_self _ _, le_rfl⟩)
    rw [card_insert_of_notMem hp] at h1 h2
    refine ⟨by omega, ?_⟩
    rw [show N - F.card = (N - (F.card + 1)) + 1 by omega]
    have hmax : max d ((5 * total s F + (F.card - 5)) / (F.card - 4)) ≤ degree s (insert p F) p := max_le hle (mean_le hp hm.le)
    change ConvexPentagons.feasible T (N - (F.card + 1)) (F.card + 1) (total s F + max d ((5 * total s F + (F.card - 5)) / (F.card - 4)))
      (max d ((5 * total s F + (F.card - 5)) / (F.card - 4))) = true
    refine feasible_mono (Nat.add_le_add_left hmax _) hmax ?_
    rw [← total_insert hp]; exact h2

/-- Every reachable set below the top has a next point. -/
theorem Reach.next {N T : ℕ} {F : Finset ι} (h : Reach s N T F) (_ : F.card < N) :
    ∃ p, p ∉ F ∧ Top s (insert p F) p ∧ Reach s N T (insert p F) := by
  cases h with
  | top h1 _ => omega
  | @step _ p h1 h2 h3 => exact ⟨p, h1, h2, h3⟩

/-- One more point: from the minimum for `n` points to a bound for `n + 1`. -/
theorem total_mul (F : Finset ι) (_ : 5 ≤ F.card) : (F.card - 5) * total s F = ∑ p ∈ F, total s (F.erase p) := by
  have h : ∀ p ∈ F, total s (F.erase p) + degree s F p = total s F := fun p hp => by
    have := total_insert (s := s) (notMem_erase p F)
    rw [insert_erase hp] at this; exact this.symm
  have h1 := sum_congr rfl h
  rw [sum_add_distrib, sum_degree, sum_const, smul_eq_mul] at h1
  rw [Nat.sub_mul]; omega

end ConvexPentagons
