import HamiltonSquares.Family

open Equiv Finset

namespace HamiltonSquares

/-! # Families `m q` with six levels

The same construction as in `Family.lean`, with the column distances 1, 2, 4, 8, 16 and 32 for the
thread, and walks of the straight squares that may need up to `N` columns. It is used for `m = 21`,
where four levels do not suffice. -/

/-! ### Straight squares with a longer walk -/

section Straight
variable {q m : ℕ} [Fact q.Prime] [NeZero m]

/-- As `Cyc.Ok`, but the walk may take `a, b < B` steps back and forth, within `N` columns. -/
def Cyc.OkB (B N : ℕ) (c : Cyc m) : Prop :=
  (c.1 = 0 ∧ (c.2 0).val.Coprime m) ∨ ((c.1 % 2 = 0 ∧ c.1 < N) ∧ ∀ h : ZMod m,
    (2 * h + ((c.1 + 1 : ℕ) : ZMod m)).val.Coprime m → ∃ a b : Fin B,
      2 * (a.val + b.val) + (c.1 + 1) ≤ N ∧ ∀ i,
        (∑ x, c.2 x + (a.val : ZMod m) * (c.2 (i - 1) + c.2 i) +
          (b.val : ZMod m) * (c.2 i + c.2 (i + 1)) +
          (h - (a.val : ZMod m) - (b.val : ZMod m)) * (c.2 (i + 1) + c.2 (i + 2))).val.Coprime m)

instance (B N : ℕ) (c : Cyc m) : Decidable (c.OkB B N) := by unfold Cyc.OkB; infer_instance

theorem Cyc.OkB.cov {B N : ℕ} {c : Cyc m} (hc : c.OkB B N) (h3 : 3 ≤ q) (hN : N ≤ q)
    (hq : q.Coprime m) {s : ZMod q} (hs : s ≠ 0) : Cov (ZMod q × ZMod m) (c.1 + 1) (c.On s) := by
  obtain ⟨k, t⟩ := c
  have hodd : q % 2 = 1 := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  have hqu : IsUnit (q : ZMod m) := (ZMod.isUnit_iff_coprime _ _).2 hq
  rcases hc with ⟨h0, h1⟩ | ⟨⟨h0, hk⟩, h1⟩
  · simp only at h0 h1
    subst h0
    have sub : ∀ a b : ZMod (0 + 1), a = b := by decide
    have hw : Walks t q (fun i => q * t i) :=
      ⟨fun _ => 0, rfl, rfl, fun _ _ => Or.inl (sub _ _), fun i => by simp⟩
    refine hw.cov (fun i => hqu.mul ?_) hs
    rw [sub i 0]
    exact (unit_iff _).2 h1
  · simp only at h0 hk h1
    obtain ⟨h, hh⟩ : ∃ h, q = k + 1 + 2 * h := ⟨(q - (k + 1)) / 2, by omega⟩
    obtain ⟨a, b, hab, hi⟩ := h1 h (by
      rw [← unit_iff]
      convert hqu using 1
      rw [hh]; push_cast; ring)
    have hw := walks_exist t a.val b.val (h - a.val - b.val)
    rw [show k + 1 + 2 * (a.val + b.val + (h - a.val - b.val)) = q from by omega] at hw
    refine hw.cov (fun i => (unit_iff _).2 ?_) hs
    have := hi i
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]

theorem list_covB (B N : ℕ) (L : List (Cyc m)) (hL : ∀ c ∈ L, c.OkB B N) (h3 : 3 ≤ q) (hN : N ≤ q)
    (hq : q.Coprime m) {s : ZMod q} (hs : s ≠ 0) :
    Cov (ZMod q × ZMod m) (len L) (fun u v => ∃ c ∈ L, c.On s u v) := by
  induction L with
  | nil => exact Cov.zero (by simp)
  | cons c L ih =>
    refine (((hL c (by simp)).cov h3 hN hq hs).add (ih fun c hc => hL c (by simp [hc]))).mono ?_
    rintro u v ⟨d, hd, h⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Or.inl h
    · exact Or.inr ⟨d, hd, h⟩
end Straight

/-! ### Pairing the column distances, six levels -/

section Half
variable {q : ℕ} [Fact q.Prime]

/-- The steps of the straight squares outside the distances 1, 2, 4, 8, 16, 32: there are
`(q - 13) / 4`. -/
theorem steps6 (h23 : 23 ≤ q) (h4 : 4 ∣ orderOf (2 : ZMod q)) :
    ∃ P : Finset (ZMod q), 4 * P.card + 13 = q ∧ (∀ s ∈ P, s ≠ 0) ∧
      ∀ d : ZMod q, d ≠ 0 → (∃ e : ℤ, (e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8 ∨ e = 16 ∨ e = 32) ∧
        (d = e ∨ d = -e)) ∨ ∃ s ∈ P, d = s ∨ d = -s ∨ d = 2 * s ∨ d = -(2 * s) := by
  classical
  have hodd : q % 2 = 1 := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  have v1 : (1 : ZMod q).val = 1 := by
    have := ZMod.val_cast_of_lt (n := q) (a := 1) (by omega); simpa using this
  have v2 : (2 : ZMod q).val = 2 := by
    have := ZMod.val_cast_of_lt (n := q) (a := 2) (by omega); simpa using this
  have v4 : (4 : ZMod q).val = 4 := by
    have := ZMod.val_cast_of_lt (n := q) (a := 4) (by omega); simpa using this
  have v8 : (8 : ZMod q).val = 8 := by
    have := ZMod.val_cast_of_lt (n := q) (a := 8) (by omega); simpa using this
  have v16 : (16 : ZMod q).val = 16 := by
    have := ZMod.val_cast_of_lt (n := q) (a := 16) (by omega); simpa using this
  have h2 : (2 : ZMod q) ≠ 0 := by intro h; rw [h] at v2; simp at v2
  have h4' : (4 : ZMod q) ≠ 0 := by intro h; rw [h] at v4; simp at v4
  have h8 : (8 : ZMod q) ≠ 0 := by intro h; rw [h] at v8; simp at v8
  have h16 : (16 : ZMod q) ≠ 0 := by intro h; rw [h] at v16; simp at v16
  obtain ⟨A, hA1, hA0, hAn, hA2⟩ := half h4 h2
  have hA4 : A 4 := by
    have h := hA2 (2 * 1) (by simpa using h2)
    rw [hA2 1 one_ne_zero] at h
    have : (2 * (2 * 1) : ZMod q) = 4 := by norm_num
    rw [this] at h; tauto
  have hA16 : A 16 := by
    have h := hA2 (2 * 4) (by norm_num; exact h8)
    rw [hA2 4 h4'] at h
    have : (2 * (2 * 4) : ZMod q) = 16 := by norm_num
    rw [this] at h; tauto
  have vneg : ∀ x : ZMod q, x ≠ 0 → (-x).val = q - x.val := by
    intro x hx
    have : NeZero x := ⟨hx⟩
    exact ZMod.val_neg_of_ne_zero x
  -- the representative of `± 16` below `q / 2`
  obtain ⟨r, hr, vr⟩ : ∃ r : ZMod q, (r = 16 ∨ r = -16) ∧ 2 * r.val < q ∧
      (r.val = 16 ∨ r.val = q - 16) := by
    by_cases h : 32 < q
    · exact ⟨16, Or.inl rfl, by rw [v16]; omega, Or.inl v16⟩
    · exact ⟨-16, Or.inr rfl, by rw [vneg 16 h16, v16]; omega, Or.inr (by rw [vneg 16 h16, v16])⟩
  have hAr : A r := by
    rcases hr with h | h
    · rw [h]; exact hA16
    · rw [h, hAn]; exact hA16
  let T := univ.filter A
  let T' := univ.filter (fun x => x ≠ 0 ∧ ¬ A x)
  let T1 := univ.filter (fun x : ZMod q => A x ∧ 2 * x.val < q)
  let T2 := univ.filter (fun x : ZMod q => A x ∧ ¬ 2 * x.val < q)
  let P := univ.filter (fun x : ZMod q => (A x ∧ 2 * x.val < q) ∧ x ≠ 1 ∧ x ≠ 4 ∧ x ≠ r)
  have ne0 : ∀ x, A x → x ≠ 0 := fun x h h0 => hA0 (h0 ▸ h)
  have c1 : T.card + T'.card + 1 = q := by
    have e1 : (univ : Finset (ZMod q)) = insert 0 (T ∪ T') := by
      ext x; simp only [T, T', mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff]; tauto
    have e2 : Disjoint T T' := by
      rw [Finset.disjoint_left]; intro x hx hx'
      simp only [T, T', mem_filter, mem_univ, true_and] at hx hx'; exact hx'.2 hx
    have e3 := congrArg Finset.card e1
    rw [card_insert_of_notMem (by simp [T, T', hA0]), card_union_of_disjoint e2, card_univ,
      ZMod.card] at e3
    exact e3.symm
  have inj2 : ∀ S : Set (ZMod q), Set.InjOn (fun x => 2 * x) S := fun S x _ y _ h =>
    mul_left_cancel₀ h2 h
  have c2 : T.card = T'.card := by
    apply le_antisymm
    · refine card_le_card_of_injOn (fun x => 2 * x) ?_ (inj2 _)
      intro x hx
      simp only [T, T', coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨mul_ne_zero h2 (ne0 x hx), fun h => (hA2 x (ne0 x hx)).1 h hx⟩
    · refine card_le_card_of_injOn (fun x => 2 * x) ?_ (inj2 _)
      intro x hx
      simp only [T, T', coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact (hA2 x hx.1).2 hx.2
  have c3 : T1.card + T2.card = T.card := by
    have e2 : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]; intro x hx hx'
      simp only [T1, T2, mem_filter, mem_univ, true_and] at hx hx'; exact hx'.2 hx.2
    rw [← card_union_of_disjoint e2]
    congr 1
    ext x; simp only [T, T1, T2, mem_univ, mem_union, mem_filter, true_and]; tauto
  have c4 : T1.card = T2.card := by
    apply le_antisymm
    · refine card_le_card_of_injOn (fun x => -x) ?_ (fun x _ y _ h => neg_injective h)
      intro x hx
      simp only [T1, T2, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [hAn, vneg x (ne0 x hx.1)]
      exact ⟨hx.1, by omega⟩
    · refine card_le_card_of_injOn (fun x => -x) ?_ (fun x _ y _ h => neg_injective h)
      intro x hx
      simp only [T1, T2, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [hAn, vneg x (ne0 x hx.1)]
      have := ZMod.val_lt x
      exact ⟨hx.1, by omega⟩
  have h14 : (1 : ZMod q) ≠ 4 := by intro h; rw [h, v4] at v1; omega
  have h1r : (1 : ZMod q) ≠ r := by intro h; rw [← h, v1] at vr; omega
  have h4r : (4 : ZMod q) ≠ r := by intro h; rw [← h, v4] at vr; omega
  have c5 : T1.card = P.card + 3 := by
    have e1 : T1 = insert 1 (insert 4 (insert r P)) := by
      ext x
      simp only [T1, P, mem_univ, mem_insert, mem_filter, true_and]
      constructor
      · intro h; tauto
      · rintro (rfl | rfl | rfl | h)
        · exact ⟨hA1, by rw [v1]; omega⟩
        · exact ⟨hA4, by rw [v4]; omega⟩
        · exact ⟨hAr, vr.1⟩
        · exact h.1
    rw [e1, card_insert_of_notMem (by simp [P, h14, h1r]),
      card_insert_of_notMem (by simp [P, h4r]), card_insert_of_notMem (by simp [P])]
  refine ⟨P, by omega, fun s hs => ne0 s (by simp only [P, mem_filter] at hs; exact hs.2.1.1), ?_⟩
  -- every element of `A`, up to sign, is 1, 4, 16 or a step
  have key : ∀ x, A x → (x = 1 ∨ x = -1 ∨ x = 4 ∨ x = -4 ∨ x = 16 ∨ x = -16) ∨
      ∃ s ∈ P, x = s ∨ x = -s := by
    intro x hx
    by_cases hv : 2 * x.val < q
    · by_cases h : x = 1 ∨ x = 4 ∨ x = r
      · left
        rcases h with h | h | h
        · tauto
        · tauto
        · rcases hr with h' | h' <;> rw [h'] at h <;> tauto
      · right; refine ⟨x, ?_, Or.inl rfl⟩
        simp only [P, mem_filter, mem_univ, true_and]
        push Not at h; exact ⟨⟨hx, hv⟩, h⟩
    · by_cases h : -x = 1 ∨ -x = 4 ∨ -x = r
      · left
        have e : x = -(-x) := by ring
        rcases h with h | h | h
        · right; left; rw [e, h]
        · right; right; right; left; rw [e, h]
        · rcases hr with h' | h'
          · right; right; right; right; right; rw [e, h, h']
          · right; right; right; right; left; rw [e, h, h']; ring
      · right; refine ⟨-x, ?_, Or.inr (by ring)⟩
        simp only [P, mem_filter, mem_univ, true_and]
        rw [hAn, vneg x (ne0 x hx)]
        have := ZMod.val_lt x
        push Not at h
        exact ⟨⟨hx, by omega⟩, h⟩
  intro d hd
  by_cases hAd : A d
  · rcases key d hAd with (h | h | h | h | h | h) | ⟨s, hs, h⟩
    · exact Or.inl ⟨1, by simp, by simp [h]⟩
    · exact Or.inl ⟨1, by simp, by simp [h]⟩
    · exact Or.inl ⟨4, by simp, by simp [h]⟩
    · exact Or.inl ⟨4, by simp, by simp [h]⟩
    · exact Or.inl ⟨16, by simp, by simp [h]⟩
    · exact Or.inl ⟨16, by simp, by simp [h]⟩
    · exact Or.inr ⟨s, hs, by rcases h with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]⟩
  · have e : 2 * (2⁻¹ * d) = d := mul_inv_cancel_left₀ h2 d
    have hd' : 2⁻¹ * d ≠ 0 := mul_ne_zero (inv_ne_zero h2) hd
    have h5 : A (2⁻¹ * d) := by
      have := hA2 _ hd'; rw [e] at this
      exact not_not.1 fun hn => hAd (this.2 hn)
    rcases key _ h5 with (h | h | h | h | h | h) | ⟨s, hs, h⟩
    · refine Or.inl ⟨2, by simp, Or.inl ?_⟩; rw [← e, h]; norm_num
    · refine Or.inl ⟨2, by simp, Or.inr ?_⟩; rw [← e, h]; norm_num
    · refine Or.inl ⟨8, by simp, Or.inl ?_⟩; rw [← e, h]; norm_num
    · refine Or.inl ⟨8, by simp, Or.inr ?_⟩; rw [← e, h]; norm_num
    · refine Or.inl ⟨32, by simp, Or.inl ?_⟩; rw [← e, h]; norm_num
    · refine Or.inl ⟨32, by simp, Or.inr ?_⟩; rw [← e, h]; norm_num
    · refine Or.inr ⟨s, hs, ?_⟩
      rcases h with h | h
      · right; right; left; rw [← e, h]
      · right; right; right; rw [← e, h]; ring
end Half

/-! ### Certificates with six levels -/

section Cert
variable {m : ℕ}

/-- `T` is the thread; `L1`, ..., `L16` are the straight squares of steps 1, 2, 4, 8 and 16; `F`
those of any other step. Their walks need at most `N` columns. None of the conditions mentions
`q`. -/
structure Cert6 (T : Thread m) (w : ℤ) (B N : ℕ) (L1 L2 L4 L8 L16 F : List (Cyc m)) : Prop where
  thread : T.Ok w
  adv : ∃ j : Fin 8, w = 2 ^ j.val ∨ w = -2 ^ j.val
  cyc : (∀ c ∈ L1, c.OkB B N) ∧ (∀ c ∈ L2, c.OkB B N) ∧ (∀ c ∈ L4, c.OkB B N) ∧
    (∀ c ∈ L8, c.OkB B N) ∧ (∀ c ∈ L16, c.OkB B N) ∧ ∀ c ∈ F, c.OkB B N
  count : 4 * (m + (len L1 + len L2 + len L4 + len L8 + len L16)) + 1 = 13 * m ∧ len F = m
  d0 : ∀ b, b ≠ 0 → T.Joins 0 b
  d1 : ∀ b, T.Joins 1 b ∨ Sl L1 b
  d2 : ∀ b, T.Joins 2 b ∨ Sl2 L1 b ∨ Sl L2 b
  d4 : ∀ b, T.Joins 4 b ∨ Sl2 L2 b ∨ Sl L4 b
  d8 : ∀ b, T.Joins 8 b ∨ Sl2 L4 b ∨ Sl L8 b
  d16 : ∀ b, T.Joins 16 b ∨ Sl2 L8 b ∨ Sl L16 b
  d32 : ∀ b, T.Joins 32 b ∨ Sl2 L16 b
  full : ∀ b, Sl F b ∧ Sl2 F b

/-- **Theorem.** One six-level certificate for `m` splits `K_{mq}` into squares of Hamilton cycles
for every prime `q ≥ max 23 N` that does not divide `m` and such that 4 divides the order of 2
modulo `q`. -/
theorem Cert6.sqDec [NeZero m] {T : Thread m} {w : ℤ} {B N : ℕ} {L1 L2 L4 L8 L16 F : List (Cyc m)}
    (h : Cert6 T w B N L1 L2 L4 L8 L16 F) {q : ℕ} (hp : q.Prime) (h23 : 23 ≤ q) (hN : N ≤ q)
    (hq : q.Coprime m) (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (m * q) := by
  have : Fact q.Prime := ⟨hp⟩
  have hm : 0 < m := NeZero.pos m
  have hge : q ≤ m * q := Nat.le_mul_of_pos_left _ hm
  have : NeZero (m * q) := ⟨by omega⟩
  have h3 : 3 ≤ q := by omega
  have v2 : (2 : ZMod q).val = 2 := by
    have := ZMod.val_cast_of_lt (n := q) (a := 2) (by omega); simpa using this
  have h2 : (2 : ZMod q) ≠ 0 := by intro h; rw [h] at v2; simp at v2
  have hw : (w : ZMod q) ≠ 0 := by
    obtain ⟨j, h | h⟩ := h.adv <;> rw [h] <;> push_cast
    · exact pow_ne_zero _ h2
    · exact neg_ne_zero.2 (pow_ne_zero _ h2)
  have hpow : ∀ j : ℕ, ((2 : ZMod q) ^ j) ≠ 0 := fun j => pow_ne_zero _ h2
  have h40 : (4 : ZMod q) ≠ 0 := by have := hpow 2; norm_num at this; exact this
  have h80 : (8 : ZMod q) ≠ 0 := by have := hpow 3; norm_num at this; exact this
  have h160 : (16 : ZMod q) ≠ 0 := by have := hpow 4; norm_num at this; exact this
  obtain ⟨c1, c2, c4, c8, c16, cF⟩ := h.cyc
  obtain ⟨P, hP, hP0, hd⟩ := steps6 h23 h4
  obtain ⟨S, tr, cv⟩ := (((h.thread.cov hw).add
    ((list_covB B N L1 c1 h3 hN hq one_ne_zero).add
      ((list_covB B N L2 c2 h3 hN hq h2).add
        ((list_covB B N L4 c4 h3 hN hq h40).add
          ((list_covB B N L8 c8 h3 hN hq h80).add (list_covB B N L16 c16 h3 hN hq h160)))))).add
    (Cov.biUnion P _ fun s hs => list_covB B N F cF h3 hN hq (hP0 s hs)))
  -- one orientation of every pair is covered
  have fwd : ∀ (c : ZMod q) (y b : ZMod m) (d : ZMod q),
      (d = 0 ∧ b ≠ 0) ∨
        (∃ e : ℤ, (e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8 ∨ e = 16 ∨ e = 32) ∧ d = e) ∨
        (∃ s ∈ P, d = s ∨ d = 2 * s) → ∃ i, Near (S i) (c, y) (c + d, y + b) := by
    intro c y b d hyp
    apply cv
    rcases hyp with ⟨rfl, hb⟩ | ⟨e, he, rfl⟩ | ⟨s, hs, hyp⟩
    · exact Or.inl (Or.inl ⟨0, b, h.d0 b hb, by simp⟩)
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases h.d1 b with h1 | ⟨t, ht, i, rfl⟩
        · exact Or.inl (Or.inl ⟨1, b, h1, rfl⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨t, ht, i, Or.inl (by simp)⟩))
      · rcases h.d2 b with h1 | ⟨t, ht, i, rfl⟩ | ⟨t, ht, i, rfl⟩
        · exact Or.inl (Or.inl ⟨2, b, h1, rfl⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨t, ht, i, Or.inr (by simp)⟩))
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, i, Or.inl (by simp)⟩)))
      · rcases h.d4 b with h1 | ⟨t, ht, i, rfl⟩ | ⟨t, ht, i, rfl⟩
        · exact Or.inl (Or.inl ⟨4, b, h1, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, i, Or.inr (by norm_num)⟩)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, i, Or.inl (by simp)⟩))))
      · rcases h.d8 b with h1 | ⟨t, ht, i, rfl⟩ | ⟨t, ht, i, rfl⟩
        · exact Or.inl (Or.inl ⟨8, b, h1, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, i, Or.inr (by norm_num)⟩))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, i, Or.inl (by simp)⟩)))))
      · rcases h.d16 b with h1 | ⟨t, ht, i, rfl⟩ | ⟨t, ht, i, rfl⟩
        · exact Or.inl (Or.inl ⟨16, b, h1, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨t, ht, i, Or.inr (by norm_num)⟩)))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨t, ht, i, Or.inl (by simp)⟩)))))
      · rcases h.d32 b with h1 | ⟨t, ht, i, rfl⟩
        · exact Or.inl (Or.inl ⟨32, b, h1, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨t, ht, i, Or.inr (by norm_num)⟩)))))
    · obtain ⟨⟨t, ht, i, hi⟩, ⟨t', ht', i', hi'⟩⟩ := h.full b
      rcases hyp with rfl | rfl
      · exact Or.inr ⟨_, hs, t, ht, i, Or.inl (by rw [hi])⟩
      · exact Or.inr ⟨s, hs, t', ht', i', Or.inr (by rw [hi'])⟩
  refine Dec.sqDec (V := ZMod q × ZMod m) (by omega) (by simp [ZMod.card, mul_comm])
    ⟨_, S, ?_, tr, ?_⟩
  · obtain ⟨k1, k2⟩ := h.count
    rw [k2, Fintype.card_prod, ZMod.card, ZMod.card]
    calc _ = (4 * (m + (len L1 + len L2 + len L4 + len L8 + len L16)) + 1) + 4 * P.card * m := by
          ring
      _ = (4 * P.card + 13) * m := by rw [k1]; ring
      _ = q * m := by rw [hP]
  · rintro ⟨c, y⟩ ⟨c', y'⟩ huv
    have e1 : (c', y') = (c + (c' - c), y + (y' - y)) := by simp
    have e2 : (c, y) = (c' + -(c' - c), y' + (y - y')) := by simp
    have sw : (∃ i, Near (S i) (c', y') (c, y)) → ∃ i, Near (S i) (c, y) (c', y') :=
      fun ⟨i, hi⟩ => ⟨i, hi.symm⟩
    by_cases hc : c' - c = 0
    · rw [e1]; refine fwd _ _ _ _ (Or.inl ⟨hc, fun hy => huv ?_⟩)
      rw [Prod.mk.injEq]; exact ⟨(sub_eq_zero.1 hc).symm, (sub_eq_zero.1 hy).symm⟩
    · rcases hd _ hc with ⟨e, he, h1 | h1⟩ | ⟨s, hs, h1 | h1 | h1 | h1⟩
      · rw [e1]; exact fwd _ _ _ _ (Or.inr (Or.inl ⟨e, he, h1⟩))
      · apply sw; rw [e2]; exact fwd _ _ _ _ (Or.inr (Or.inl ⟨e, he, by rw [h1]; ring⟩))
      · rw [e1]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨s, hs, Or.inl h1⟩))
      · apply sw; rw [e2]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨s, hs, Or.inl (by rw [h1]; ring)⟩))
      · rw [e1]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨s, hs, Or.inr h1⟩))
      · apply sw; rw [e2]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨s, hs, Or.inr (by rw [h1]; ring)⟩))
end Cert

end HamiltonSquares

open HamiltonSquares in
#print axioms Cert6.sqDec
