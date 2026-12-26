import ConvexPentagons.Five

/-!
Every convex pentagon with the new point is counted by exactly two of the segments of the other four corners, so the
counts of all the segments add up to at most twice the degree.
-/
open Finset
namespace ConvexPentagons
variable {ι : Type*} {s : ι → ι → ι → Bool} [DecidableEq ι]

theorem diag_code : ∀ m < 16, (look m 0 2 1 && look m 2 0 3 && look m 2 1 3 && !look m 0 1 3) = true →
    ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ t < 4, i ≠ j → i ≠ k → i ≠ t → j ≠ k → j ≠ t → k ≠ t →
      (look m i j k && look m j i t && look m j k t && !look m i k t) = true →
        (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
  have key : ((List.range 16).all fun m => (List.range 4).all fun i => (List.range 4).all fun j => (List.range 4).all fun k =>
      (List.range 4).all fun t => !(look m 0 2 1 && look m 2 0 3 && look m 2 1 3 && !look m 0 1 3) ||
        !(look m i j k && look m j i t && look m j k t && !look m i k t) ||
        decide (i = j ∨ i = k ∨ i = t ∨ j = k ∨ j = t ∨ k = t ∨
          (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) = true := by decide +kernel
  intro m hm h0 i hi j hj k hk t ht n1 n2 n3 n4 n5 n6 h1
  simp only [List.all_eq_true, List.mem_range] at key
  have h := key m hm i hi j hj k hk t ht
  rw [h0, h1] at h
  have h' := of_decide_eq_true (by simpa only [Bool.not_true, Bool.false_or] using h)
  omega

theorem look_mod {m i j k : ℕ} (hi : i < 4) (hj : j < 4) (hk : k < 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : look (m % 16) i j k = look m i j k := by
  have h : ∀ t < 4, (m % 16).testBit t = m.testBit t := fun t ht => by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]; simp [ht]
  have hp : ∀ i < 4, ∀ j < 4, ∀ k < 4, i < j → j < k → place i j k < 4 := by decide +kernel
  unfold look
  split_ifs with a b c b c
  · rw [h _ (hp _ hi _ hj _ hk a b)]
  · rcases Nat.lt_or_ge k j with g | g
    · rw [h _ (hp _ hi _ hk _ hj c g)]
    · omega
  · rcases Nat.lt_or_ge k i with g | g
    · rw [h _ (hp _ hk _ hi _ hj g a)]
    · omega
  · rcases Nat.lt_or_ge j i with g | g
    · rw [h _ (hp _ hj _ hi _ hk g b)]
    · omega
  · rcases Nat.lt_or_ge k i with g | g
    · rw [h _ (hp _ hj _ hk _ hi c g)]
    · omega
  · interval_cases i <;> interval_cases j <;> interval_cases k <;> first | omega | (rw [h _ (by decide)])

/-- The convex pentagons with the corner `p` in which `l` and `r` are opposite corners of the other four. -/
noncomputable def across (s : ι → ι → ι → Bool) (F : Finset ι) (p l r : ι) : Finset (Finset ι) := by
  classical
  exact ((insert p F).powersetCard 5).filter fun T => Pent s T ∧ ∃ x y, T = {l, x, r, y, p} ∧ Diag s l r x y

theorem mem_across {F : Finset ι} {p l r : ι} {T : Finset ι} : T ∈ across s F p l r ↔
    (T ⊆ insert p F ∧ T.card = 5) ∧ Pent s T ∧ ∃ x y, T = {l, x, r, y, p} ∧ Diag s l r x y := by
  simp only [across, mem_filter, mem_powersetCard]

theorem Diag.symm (O : Orient s) {l r x y : ι} (h1 : l ≠ x) (h2 : l ≠ y) (h3 : r ≠ x) (h4 : r ≠ y) (h5 : x ≠ y) (h : Diag s l r x y) :
    Diag s r l y x := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨b, a, ?_, ?_⟩
  · have := O.swap y x l h5.symm h2.symm h1.symm
    have e' : s x y l = s l x y := by rw [O.rot l x y]
    have e2 : s y x l = s l y x := by rw [O.rot l y x]
    rw [e', e2, d] at this
    cases g : s l y x
    · rw [g] at this; simp at this
    · rfl
  · have := O.swap y x r h5.symm h4.symm h3.symm
    have e' : s x y r = s r x y := by rw [O.rot r x y]
    have e2 : s y x r = s r y x := by rw [O.rot r y x]
    rw [e', e2, c] at this
    cases g : s r y x
    · rfl
    · rw [g] at this; simp at this

theorem across_symm (O : Orient s) {F : Finset ι} {p l r : ι} : across s F p l r = across s F p r l := by
  have key : ∀ {l r : ι}, across s F p l r ⊆ across s F p r l := by
    intro l r T h
    rw [mem_across] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, x, y, hT, hd⟩ := h
    refine ⟨⟨h1, h2⟩, h3, y, x, ?_, ?_⟩
    · rw [hT]; ext; simp only [mem_insert, mem_singleton]; tauto
    · rw [hT] at h2
      obtain ⟨z, rfl, rfl, rfl, rfl, rfl, hz⟩ := five_inj h2
      have n : ∀ i < 5, ∀ j < 5, i ≠ j → z i ≠ z j := fun i hi j hj h e => h (hz i hi j hj e)
      exact hd.symm O (n 0 (by decide) 1 (by decide) (by decide)) (n 0 (by decide) 3 (by decide) (by decide))
        (n 2 (by decide) 1 (by decide) (by decide)) (n 2 (by decide) 3 (by decide) (by decide)) (n 1 (by decide) 3 (by decide) (by decide))
  exact Subset.antisymm key key

theorem diag_unique (O : Orient s) {l r x y l' r' x' y' p : ι} (hc : ({l, x, r, y, p} : Finset ι).card = 5) (hd : Diag s l r x y)
    (hd' : Diag s l' r' x' y') (he : ({l', x', r', y', p} : Finset ι) = {l, x, r, y, p}) :
    (l' = l ∧ r' = r) ∨ (l' = r ∧ r' = l) ∨ (l' = x ∧ r' = y) ∨ (l' = y ∧ r' = x) := by
  have hc' : ({l', x', r', y', p} : Finset ι).card = 5 := by rw [he]; exact hc
  obtain ⟨w, rfl, rfl, rfl, rfl, w4, hw⟩ := five_inj hc'
  obtain ⟨z, rfl, rfl, rfl, rfl, rfl, hz⟩ := five_inj hc
  have hm : ∀ i < 4, ∃ j < 4, z j = w i := by
    intro i hi
    have : w i ∈ ({z 0, z 1, z 2, z 3, z 4} : Finset ι) := by
      rw [← he]; interval_cases i <;> simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h | h | h
    exacts [⟨0, by decide, h.symm⟩, ⟨1, by decide, h.symm⟩, ⟨2, by decide, h.symm⟩, ⟨3, by decide, h.symm⟩,
      absurd (hw i (by omega) 4 (by decide) (h.trans w4.symm)) (by omega)]
  obtain ⟨i, hi, ei⟩ := hm 0 (by decide)
  obtain ⟨k, hk, ek⟩ := hm 1 (by decide)
  obtain ⟨j, hj, ej⟩ := hm 2 (by decide)
  obtain ⟨t, ht, et⟩ := hm 3 (by decide)
  have nn : ∀ {a b u v : ℕ}, z a = w u → z b = w v → u < 5 → v < 5 → u ≠ v → a ≠ b := by
    intro a b u v h1 h2 hu hv h e; subst e; exact h (hw u hu v hv (h1.symm.trans h2))
  have n1 := nn ei ej (by decide) (by decide) (by decide)
  have n2 := nn ei ek (by decide) (by decide) (by decide)
  have n3 := nn ei et (by decide) (by decide) (by decide)
  have n4 := nn ej ek (by decide) (by decide) (by decide)
  have n5 := nn ej et (by decide) (by decide) (by decide)
  have n6 := nn ek et (by decide) (by decide) (by decide)
  have L : ∀ {a b c : ℕ}, a < 4 → b < 4 → c < 4 → a ≠ b → a ≠ c → b ≠ c → look (code s z % 16) a b c = s (z a) (z b) (z c) :=
    fun h1 h2 h3 h4 h5 h6 => by rw [look_mod h1 h2 h3 h4 h5 h6]; exact code_look O hz (by omega) (by omega) (by omega) h4 h5 h6
  rw [← ei, ← ek, ← ej, ← et] at hd'
  have := diag_code (code s z % 16) (Nat.mod_lt _ (by norm_num))
    (by rw [L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; rfl)
    i hi j hj k hk t ht n1 n2 n3 n4 n5 n6
    (by rw [L hi hj hk n1 n2 n4, L hj hi ht n1.symm n5 n3, L hj hk ht n4 n5 n6, L hi hk ht n2 n3 n6, hd'.1, hd'.2.1, hd'.2.2.1, hd'.2.2.2]; rfl)
  rw [← ei, ← ej]
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The segments of the points `f 0, …, f (n - 1)`. -/
def segments (n : ℕ) : Finset (ℕ × ℕ) := (range n ×ˢ range n).filter fun e => e.1 < e.2

theorem sum_across (O : Orient s) {F : Finset ι} {p : ι} {n : ℕ} {f : ℕ → ι} (hf : ∀ i < n, ∀ j < n, f i = f j → i = j) :
    ∑ e ∈ segments n, (across s F p (f e.1) (f e.2)).card ≤ 2 * degree s (insert p F) p := by
  classical
  set S := ((insert p F).powersetCard 5).filter fun T => Pent s T ∧ p ∈ T with hS
  have hsub : ∀ l r, across s F p l r ⊆ S := by
    intro l r T h
    rw [mem_across] at h
    obtain ⟨h1, h2, x, y, hT, _⟩ := h
    rw [hS, mem_filter, mem_powersetCard]
    exact ⟨h1, h2, by rw [hT]; simp⟩
  have e1 : ∀ e ∈ segments n, (across s F p (f e.1) (f e.2)).card = ∑ T ∈ S, if T ∈ across s F p (f e.1) (f e.2) then 1 else 0 := by
    intro e _
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub _ _)]
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ T ∈ S, (∑ e ∈ segments n, if T ∈ across s F p (f e.1) (f e.2) then 1 else 0) ≤ 2 := by
    intro T _
    rw [← card_filter]
    rcases (filter (fun e => T ∈ across s F p (f e.1) (f e.2)) (segments n)).eq_empty_or_nonempty with h | ⟨⟨a, b⟩, h⟩
    · rw [h]; simp
    rw [mem_filter, segments, mem_filter, mem_product, mem_range, mem_range, mem_across] at h
    obtain ⟨⟨⟨ha, hb⟩, hab⟩, ⟨_, hc⟩, _, x, y, hT, hd⟩ := h
    simp only at ha hb hab hT hd
    by_cases hij : ∃ i j, i < n ∧ j < n ∧ i < j ∧ ((f i = x ∧ f j = y) ∨ (f i = y ∧ f j = x))
    · obtain ⟨i, j, hi, hj, hij, hxy⟩ := hij
      refine le_trans (card_le_card (t := {(a, b), (i, j)}) ?_) card_le_two
      rintro ⟨a', b'⟩ h
      rw [mem_filter, segments, mem_filter, mem_product, mem_range, mem_range, mem_across] at h
      obtain ⟨⟨⟨ha', hb'⟩, hab'⟩, _, _, x', y', hT', hd'⟩ := h
      simp only at ha' hb' hab' hT' hd'
      rw [hT] at hc
      have := diag_unique O hc hd hd' (hT'.symm.trans hT)
      simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hf _ ha' _ ha h1, hf _ hb' _ hb h2⟩
      · have := hf _ ha' _ hb h1; have := hf _ hb' _ ha h2; omega
      · rcases hxy with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · exact Or.inr ⟨hf _ ha' _ hi (h1.trans g1.symm), hf _ hb' _ hj (h2.trans g2.symm)⟩
        · have := hf _ ha' _ hj (h1.trans g2.symm); have := hf _ hb' _ hi (h2.trans g1.symm); omega
      · rcases hxy with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · have := hf _ ha' _ hj (h1.trans g2.symm); have := hf _ hb' _ hi (h2.trans g1.symm); omega
        · exact Or.inr ⟨hf _ ha' _ hi (h1.trans g1.symm), hf _ hb' _ hj (h2.trans g2.symm)⟩
    · refine le_trans (card_le_card (t := {(a, b)}) ?_) (by simp)
      rintro ⟨a', b'⟩ h
      rw [mem_filter, segments, mem_filter, mem_product, mem_range, mem_range, mem_across] at h
      obtain ⟨⟨⟨ha', hb'⟩, hab'⟩, _, _, x', y', hT', hd'⟩ := h
      simp only at ha' hb' hab' hT' hd'
      rw [hT] at hc
      have := diag_unique O hc hd hd' (hT'.symm.trans hT)
      simp only [mem_singleton, Prod.mk.injEq]
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hf _ ha' _ ha h1, hf _ hb' _ hb h2⟩
      · have := hf _ ha' _ hb h1; have := hf _ hb' _ ha h2; omega
      · exact absurd ⟨a', b', ha', hb', hab', Or.inl ⟨h1, h2⟩⟩ hij
      · exact absurd ⟨a', b', ha', hb', hab', Or.inr ⟨h1, h2⟩⟩ hij
  refine le_trans (sum_le_sum e2) ?_
  rw [sum_const, smul_eq_mul, mul_comm]
  exact le_of_eq (by unfold degree; rw [hS])

end ConvexPentagons
