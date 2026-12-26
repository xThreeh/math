import ConvexPentagons.Final

/-!
The sets that reach the bounds, the exact values with 17 and 18 points, and the bound with 19 points.
-/
open Finset
namespace ConvexPentagons

/-- A point of the upper arc. -/
def up (i : ℕ) : ℝ × ℝ := (i, i ^ 2 + 200)

/-- A point of the lower arc. -/
def dn (i : ℕ) : ℝ × ℝ := (i, -(i ^ 2) - 200)

theorem up_inj : Function.Injective up := fun i j h => by simpa [up] using congrArg Prod.fst h
theorem dn_inj : Function.Injective dn := fun i j h => by simpa [dn] using congrArg Prod.fst h

theorem up_ne_dn (i j : ℕ) : up i ≠ dn j := fun h => by
  have h2 : (i : ℝ) ^ 2 + 200 = -(j : ℝ) ^ 2 - 200 := congrArg Prod.snd h
  nlinarith [sq_nonneg (i : ℝ), sq_nonneg (j : ℝ)]

/-- The arcs, with `m` and `n` points. -/
noncomputable def arcs (m n : ℕ) : Finset (ℝ × ℝ) := (range m).image up ∪ (range n).image dn

theorem disj (m n : ℕ) : Disjoint ((range m).image up) ((range n).image dn) := by
  rw [disjoint_left]
  intro x h h'
  simp only [mem_image] at h h'
  obtain ⟨i, _, rfl⟩ := h
  obtain ⟨j, _, h⟩ := h'
  exact up_ne_dn i j h.symm

theorem card_arcs (m n : ℕ) : (arcs m n).card = m + n := by
  rw [arcs, card_union_of_disjoint (disj m n), card_image_of_injective _ up_inj, card_image_of_injective _ dn_inj,
    card_range, card_range]

theorem mem_hull {a b c p : ℝ × ℝ} (h1 : 0 < area p b c) (h2 : 0 < area p c a) (h3 : 0 < area p a b) :
    p ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  have hs : 0 < area p b c + area p c a + area p a b := by positivity
  rw [mem_convexHull_iff]
  intro t ht hc
  have key := hc.sum_mem (t := (univ : Finset (Fin 3))) (z := ![a, b, c])
    (w := ![area p b c / (area p b c + area p c a + area p a b), area p c a / (area p b c + area p c a + area p a b),
      area p a b / (area p b c + area p c a + area p a b)])
    (by intro i _; fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_three]; field_simp)
    (by intro i _; fin_cases i <;> simp <;> apply ht <;> simp)
  rw [Fin.sum_univ_three] at key
  change (area p b c / (area p b c + area p c a + area p a b)) • a + (area p c a / (area p b c + area p c a + area p a b)) • b +
    (area p a b / (area p b c + area p c a + area p a b)) • c ∈ t at key
  convert key using 1
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    unfold area
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    unfold area
    ring

theorem not_indep {T : Finset (ℝ × ℝ)} {a b c p : ℝ × ℝ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hp : p ∈ T)
    (pa : a ≠ p) (pb : b ≠ p) (pc : c ≠ p) (h : p ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) :
    ¬ ConvexIndependent ℝ (Subtype.val : ↥(T : Set (ℝ × ℝ)) → ℝ × ℝ) := by
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
  intro H
  refine H p hp (convexHull_mono ?_ h)
  rintro x (rfl | rfl | rfl)
  exacts [⟨ha, pa⟩, ⟨hb, pb⟩, ⟨hc, pc⟩]

/-- The middle one of three points of an arc is inside the triangle of the other two and any point of the other arc. -/
theorem up_inside {i j k d : ℕ} (h1 : i < j) (h2 : j < k) (hk : k < 9) (hd : d < 9) :
    up j ∈ convexHull ℝ ({up k, up i, dn d} : Set (ℝ × ℝ)) := by
  have q : ∀ i j k d : Fin 9, i.val < j.val → j.val < k.val →
      0 < ((i.val : ℤ) - (j.val : ℤ)) * ((-(d.val : ℤ) ^ 2 - 200) - ((j.val : ℤ) ^ 2 + 200)) - ((i.val : ℤ) ^ 2 + 200 - ((j.val : ℤ) ^ 2 + 200)) * ((d.val : ℤ) - (j.val : ℤ)) ∧
      0 < ((d.val : ℤ) - (j.val : ℤ)) * ((k.val : ℤ) ^ 2 + 200 - ((j.val : ℤ) ^ 2 + 200)) - ((-(d.val : ℤ) ^ 2 - 200) - ((j.val : ℤ) ^ 2 + 200)) * ((k.val : ℤ) - (j.val : ℤ)) ∧
      0 < ((k.val : ℤ) - (j.val : ℤ)) * ((i.val : ℤ) ^ 2 + 200 - ((j.val : ℤ) ^ 2 + 200)) - ((k.val : ℤ) ^ 2 + 200 - ((j.val : ℤ) ^ 2 + 200)) * ((i.val : ℤ) - (j.val : ℤ)) := by
    decide +kernel
  obtain ⟨x, y, z⟩ := q ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ ⟨d, hd⟩ h1 h2
  dsimp only at x y z
  apply mem_hull <;> simp only [area, up, dn] <;> [exact_mod_cast x; exact_mod_cast y; exact_mod_cast z]

theorem dn_inside {i j k d : ℕ} (h1 : i < j) (h2 : j < k) (hk : k < 9) (hd : d < 9) :
    dn j ∈ convexHull ℝ ({dn i, dn k, up d} : Set (ℝ × ℝ)) := by
  have q : ∀ i j k d : Fin 9, i.val < j.val → j.val < k.val →
      0 < ((k.val : ℤ) - (j.val : ℤ)) * ((d.val : ℤ) ^ 2 + 200 - (-(j.val : ℤ) ^ 2 - 200)) - ((-(k.val : ℤ) ^ 2 - 200) - (-(j.val : ℤ) ^ 2 - 200)) * ((d.val : ℤ) - (j.val : ℤ)) ∧
      0 < ((d.val : ℤ) - (j.val : ℤ)) * ((-(i.val : ℤ) ^ 2 - 200) - (-(j.val : ℤ) ^ 2 - 200)) - ((d.val : ℤ) ^ 2 + 200 - (-(j.val : ℤ) ^ 2 - 200)) * ((i.val : ℤ) - (j.val : ℤ)) ∧
      0 < ((i.val : ℤ) - (j.val : ℤ)) * ((-(k.val : ℤ) ^ 2 - 200) - (-(j.val : ℤ) ^ 2 - 200)) - ((-(i.val : ℤ) ^ 2 - 200) - (-(j.val : ℤ) ^ 2 - 200)) * ((k.val : ℤ) - (j.val : ℤ)) := by
    decide +kernel
  obtain ⟨x, y, z⟩ := q ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ ⟨d, hd⟩ h1 h2
  dsimp only at x y z
  apply mem_hull <;> simp only [area, up, dn] <;> [exact_mod_cast x; exact_mod_cast y; exact_mod_cast z]

/-- Three increasing elements of a set of naturals with at least three. -/
theorem three {I : Finset ℕ} (h : 3 ≤ I.card) : ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, i < j ∧ j < k := by
  let f := I.orderEmbOfFin rfl
  exact ⟨f ⟨0, by omega⟩, orderEmbOfFin_mem _ _ _, f ⟨1, by omega⟩, orderEmbOfFin_mem _ _ _, f ⟨2, by omega⟩,
    orderEmbOfFin_mem _ _ _, f.strictMono (by simp [Fin.lt_def]), f.strictMono (by simp [Fin.lt_def])⟩

theorem arcs_le {m n : ℕ} (hm : m ≤ 9) (hn : n ≤ 9) : pentagons (arcs m n) ≤ m.choose 5 + n.choose 5 := by
  classical
  have e : m.choose 5 + n.choose 5 =
      (((range m).image up).powersetCard 5).card + (((range n).image dn).powersetCard 5).card := by
    rw [card_powersetCard, card_powersetCard, card_image_of_injective _ up_inj, card_image_of_injective _ dn_inj,
      card_range, card_range]
  rw [e]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro T hT
  simp only [mem_filter, mem_powersetCard] at hT
  obtain ⟨⟨hs, h5⟩, hc⟩ := hT
  let I := (range m).filter fun i => up i ∈ T
  let J := (range n).filter fun i => dn i ∈ T
  have hT : T = I.image up ∪ J.image dn := by
    ext x
    constructor
    · intro hx
      have := hs hx
      simp only [arcs, mem_union, mem_image] at this ⊢
      rcases this with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact .inl ⟨i, mem_filter.2 ⟨hi, hx⟩, rfl⟩
      · exact .inr ⟨i, mem_filter.2 ⟨hi, hx⟩, rfl⟩
    · intro hx
      simp only [mem_union, mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact (mem_filter.1 hi).2
  have hn5 : 5 ≤ I.card + J.card := by
    have := card_union_le (I.image up) (J.image dn)
    rw [← hT, h5, card_image_of_injective _ up_inj, card_image_of_injective _ dn_inj] at this
    exact this
  have mI : ∀ i ∈ I, i < 9 ∧ up i ∈ T := fun i hi => ⟨by have := mem_range.1 (mem_filter.1 hi).1; omega, (mem_filter.1 hi).2⟩
  have mJ : ∀ i ∈ J, i < 9 ∧ dn i ∈ T := fun i hi => ⟨by have := mem_range.1 (mem_filter.1 hi).1; omega, (mem_filter.1 hi).2⟩
  rw [mem_union, mem_powersetCard, mem_powersetCard]
  rcases I.eq_empty_or_nonempty with h0 | ⟨u, hu⟩
  · refine .inr ⟨?_, h5⟩
    rw [hT, h0, image_empty, empty_union]
    exact image_subset_image (filter_subset _ _)
  rcases J.eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · refine .inl ⟨?_, h5⟩
    rw [hT, h0, image_empty, union_empty]
    exact image_subset_image (filter_subset _ _)
  exfalso
  rcases (by omega : 3 ≤ I.card ∨ 3 ≤ J.card) with h | h
  · obtain ⟨i, hi, j, hj, k, hk, h1, h2⟩ := three h
    exact not_indep (mI k hk).2 (mI i hi).2 (mJ v hv).2 (mI j hj).2 (up_inj.ne h2.ne') (up_inj.ne h1.ne)
      (up_ne_dn j v).symm (up_inside h1 h2 (mI k hk).1 (mJ v hv).1) hc
  · obtain ⟨i, hi, j, hj, k, hk, h1, h2⟩ := three h
    exact not_indep (mJ i hi).2 (mJ k hk).2 (mI u hu).2 (mJ j hj).2 (dn_inj.ne h1.ne) (dn_inj.ne h2.ne')
      (up_ne_dn u j) (dn_inside h1 h2 (mJ k hk).1 (mI u hu).1) hc

/-- The points as pairs of integers, with the arc in the first place. -/
def pt (x : Bool × ℕ) : ℤ × ℤ := if x.1 then (x.2, x.2 ^ 2 + 200) else (x.2, -(x.2 : ℤ) ^ 2 - 200)

def areaZ (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem areaZ_ne : ∀ s t u : Bool, ∀ i j k : Fin 9, (s, i.val) ≠ (t, j.val) → (s, i.val) ≠ (u, k.val) →
    (t, j.val) ≠ (u, k.val) → areaZ (pt (s, i.val)) (pt (t, j.val)) (pt (u, k.val)) ≠ 0 := by
  decide +kernel

theorem area_of_collinear {a b c : ℝ × ℝ} (h : Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))) : area a b c = 0 := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨v, h⟩ := h
  obtain ⟨r, hr⟩ := h b (by simp)
  obtain ⟨q, hq⟩ := h c (by simp)
  subst hr hq
  simp only [area, vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  ring

theorem arcs_general {m n : ℕ} (hm : m ≤ 9) (hn : n ≤ 9) : GeneralPosition (arcs m n) := by
  intro T hT h3 hc
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
  have key : ∀ x ∈ arcs m n, ∃ s : Bool, ∃ i < 9, x = (((pt (s, i)).1 : ℝ), ((pt (s, i)).2 : ℝ)) := by
    intro x hx
    simp only [arcs, mem_union, mem_image, mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨true, i, by omega, by simp [up, pt]⟩
    · exact ⟨false, i, by omega, by simp [dn, pt]⟩
  obtain ⟨s, i, hi, ea⟩ := key a (hT (by simp))
  obtain ⟨t, j, hj, eb⟩ := key b (hT (by simp))
  obtain ⟨u, k, hk, ec⟩ := key c (hT (by simp))
  have h0 := area_of_collinear (a := a) (b := b) (c := c) (by simpa using hc)
  refine areaZ_ne s t u ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ (fun h => hab ?_) (fun h => hac ?_) (fun h => hbc ?_) ?_
  · rw [ea, eb, h]
  · rw [ea, ec, h]
  · rw [eb, ec, h]
  · rw [ea, eb, ec] at h0
    simp only [area] at h0
    unfold areaZ
    exact_mod_cast h0

/-- The least number of convex pentagons of `n` points in general position is `v`. -/
def Least (n v : ℕ) : Prop :=
  IsLeast {t | ∃ S : Finset (ℝ × ℝ), GeneralPosition S ∧ S.card = n ∧ pentagons S = t} v

/-- If the parts of the search find nothing, the minimum with 17 points is 182. -/
theorem value_seventeen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) : Least 17 182 := by
  have low := seventeen hk hm h
  refine ⟨⟨arcs 9 8, arcs_general (by omega) (by omega), card_arcs 9 8, le_antisymm ?_ ?_⟩, ?_⟩
  · exact arcs_le (by omega) (by omega)
  · exact low _ (arcs_general (by omega) (by omega)) (card_arcs 9 8)
  · rintro t ⟨S, hS, hc, rfl⟩
    exact low S hS hc

/-- With the same search, the minimum with 18 points is 252. -/
theorem value_eighteen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) : Least 18 252 := by
  have low := eighteen hk hm h
  refine ⟨⟨arcs 9 9, arcs_general (by omega) (by omega), card_arcs 9 9, le_antisymm ?_ ?_⟩, ?_⟩
  · exact arcs_le (by omega) (by omega)
  · exact low _ (arcs_general (by omega) (by omega)) (card_arcs 9 9)
  · rintro t ⟨S, hS, hc, rfl⟩
    exact low S hS hc

/-- With the same search, 19 points in general position have at least 342 convex pentagons. -/
theorem nineteen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) (S : Finset (ℝ × ℝ))
    (hS : GeneralPosition S) (hc : S.card = 19) : 342 ≤ pentagons S := by
  obtain ⟨O, O'⟩ := orient_set hS
  refine le_trans ?_ (total_le_pentagons S)
  have hu : (univ : Finset S).card = 19 := by simpa using hc
  have low : ∀ F : Finset S, F.card = 18 → 252 ≤ total (signs (Subtype.val : S → ℝ × ℝ)) F := by
    intro F hF
    have h1 := total_mul (s := signs (Subtype.val : S → ℝ × ℝ)) F (by omega)
    have h2 : ∑ _p ∈ F, 182 ≤ ∑ p ∈ F, total (signs (Subtype.val : S → ℝ × ℝ)) (F.erase p) :=
      sum_le_sum fun p hp => lt_total (by omega) hm h O O' (by rw [card_erase_of_mem hp, hF])
    rw [sum_const, hF, smul_eq_mul] at h2
    rw [hF] at h1
    omega
  have h1 := total_mul (s := signs (Subtype.val : S → ℝ × ℝ)) univ (by omega)
  have h2 : ∑ _p ∈ (univ : Finset S), 252 ≤ ∑ p ∈ (univ : Finset S), total (signs (Subtype.val : S → ℝ × ℝ)) (univ.erase p) :=
    sum_le_sum fun p hp => low _ (by rw [card_erase_of_mem hp, hu])
  rw [sum_const, hu, smul_eq_mul] at h2
  rw [hu] at h1
  omega

end ConvexPentagons
