import ConvexPentagons.Alive

/-!
If the program finds nothing, 17 points in general position have at least 182 convex pentagons, and 18 points at least 252.
-/
open Finset
namespace ConvexPentagons

variable {ι : Type*} [DecidableEq ι] {s : ι → ι → ι → Bool} {N T : ℕ}

/-! ### The search in parts -/

theorem grown_find (h : Alive ι N T start) : ∀ k, k + 3 ≤ N → Holds ι N T (k + 3) (grown T N k)
  | 0, _ => Or.inr ⟨start, by simp [grown], h, rfl⟩
  | k + 1, hk => by
    have ih := grown_find h k (by omega)
    simp only [grown]
    split_ifs with e
    · rcases ih with g | g
      · rw [e] at g; exact absurd g (by decide)
      · have := level_find (by omega) (by omega) g
        rwa [show k + 1 + 3 = k + 3 + 1 by omega]
    · exact Or.inl (by simpa using e)

/-- If no part finds anything, every set of `N` points has more than `T` convex pentagons. -/
theorem lt_total {k m : ℕ} (hk : k + 3 ≤ N) (hm : 0 < m) (h : ∀ i < m, part T N k m i = true) (O : Orient s) (O' : Orient (Flip s))
    {F : Finset ι} (hF : F.card = N) : T < total s F := by
  by_contra hT
  obtain ⟨G, _, hG, H⟩ := exists_reach hF (by omega : total s F ≤ T) (N - 3) (by omega)
  have A := (start_alive O O' (by omega) H).1
  rcases grown_find A k hk with g | ⟨c, hc, A', hn⟩
  · have := h 0 hm
    simp only [part, Bool.and_eq_true] at this
    rw [this.1] at g; exact absurd g (by decide)
  · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hc
    have := h (j % m) (Nat.mod_lt _ hm)
    simp only [part, Bool.and_eq_true] at this
    refine search_none (ι := ι) _ (k + 3) _ this.2 (by omega) (by omega) ⟨_, ?_, A', hn⟩
    simp only [block, List.mem_toArray, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨j, ⟨hj, rfl⟩, by simp [Array.getD, hj]⟩

/-! ### Points of the plane -/

theorem flip_signs (p : ι → ℝ × ℝ) : Flip (signs p) = signs fun i => (-(p i).1, (p i).2) := by
  funext a b c
  have : area (p b) (p a) (p c) = area (-(p a).1, (p a).2) (-(p b).1, (p b).2) (-(p c).1, (p c).2) := by unfold area; ring
  simp only [Flip, signs, this]

theorem orient_both (p : ι → ℝ × ℝ) (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → area (p a) (p b) (p c) ≠ 0) :
    Orient (signs p) ∧ Orient (Flip (signs p)) := by
  refine ⟨orient_signs p h, ?_⟩
  rw [flip_signs]
  refine orient_signs _ fun a b c h1 h2 h3 => ?_
  have : area (-(p a).1, (p a).2) (-(p b).1, (p b).2) (-(p c).1, (p c).2) = - area (p a) (p b) (p c) := by unfold area; ring
  rw [this]; exact neg_ne_zero.mpr (h a b c h1 h2 h3)

theorem total_le_pentagons (S : Finset (ℝ × ℝ)) : total (signs (Subtype.val : S → ℝ × ℝ)) univ ≤ pentagons S := by
  classical
  unfold total pentagons
  refine card_le_card_of_injOn (fun T => T.map (Function.Embedding.subtype _)) ?_ ?_
  · intro T hT
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hT ⊢
    obtain ⟨⟨_, h5⟩, _, a, b, c, d, e, rfl, h⟩ := hT
    refine ⟨⟨?_, by rw [card_map]; exact h5⟩, ?_⟩
    · intro x hx
      simp only [mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    · have e1 : ((({a, b, c, d, e} : Finset S).map (Function.Embedding.subtype _) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) =
          {a.val, b.val, c.val, d.val, e.val} := by
        simp [Set.image_insert_eq]
      rw [e1]
      exact convexIndependent_of_corner h
  · intro A _ B _ h
    exact map_injective (Function.Embedding.subtype _) h

theorem orient_set {S : Finset (ℝ × ℝ)} (hS : GeneralPosition S) :
    Orient (signs (Subtype.val : S → ℝ × ℝ)) ∧ Orient (Flip (signs (Subtype.val : S → ℝ × ℝ))) :=
  orient_both _ fun a b c h1 h2 h3 => area_ne_zero hS a.2 b.2 c.2 (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))
    fun h => h3 (Subtype.ext h)

/-- If the parts of the search with 17 points and 181 pentagons find nothing, 17 points in general position have at least
182 convex pentagons. -/
theorem seventeen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) (S : Finset (ℝ × ℝ))
    (hS : GeneralPosition S) (hc : S.card = 17) : 182 ≤ pentagons S := by
  obtain ⟨O, O'⟩ := orient_set hS
  exact (lt_total (by omega) hm h O O' (F := univ) (by simpa using hc)).trans_le (total_le_pentagons S)

/-- With the same search, 18 points in general position have at least 252 convex pentagons. -/
theorem eighteen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) (S : Finset (ℝ × ℝ))
    (hS : GeneralPosition S) (hc : S.card = 18) : 252 ≤ pentagons S := by
  obtain ⟨O, O'⟩ := orient_set hS
  refine le_trans ?_ (total_le_pentagons S)
  have hu : (univ : Finset S).card = 18 := by simpa using hc
  have h1 := total_mul (s := signs (Subtype.val : S → ℝ × ℝ)) univ (by omega)
  have h2 : ∑ _p ∈ (univ : Finset S), 182 ≤ ∑ p ∈ (univ : Finset S), total (signs (Subtype.val : S → ℝ × ℝ)) (univ.erase p) :=
    sum_le_sum fun p hp => lt_total (by omega) hm h O O' (by rw [card_erase_of_mem hp, hu])
  rw [sum_const, hu, smul_eq_mul] at h2
  rw [hu] at h1
  omega

end ConvexPentagons
