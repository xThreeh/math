import HamiltonSquares.Family

open Equiv Finset

namespace HamiltonSquares

/-! # Products

The columns of a family certificate need not be a prime: any odd `n ≥ 11` prime to `m` works, once
the column distances 1, 2, 4 and 8 are those of one cycle `C` and its fourth power. The lemmas of
`Family.lean` are repeated here for a column set `ZMod n` with `n` not necessarily prime, and with
the columns visited in the order of any cyclic order of `ZMod n`. -/

/-! ### Covers for any number of columns -/

section General
variable {n m : ℕ}

/-- The same as `Walks.cov`, with the columns visited in the order of `g`. -/
theorem Walks.covE {k : ℕ} [NeZero k] [NeZero n] [NeZero m] (hn2 : 2 ≤ n) {t : ZMod k → ZMod m} {σ}
    (h : Walks t n σ) (hσ : ∀ i, IsUnit (σ i)) (g : ZMod n ≃ ZMod n) :
    Cov (ZMod n × ZMod m) k (fun u v => ∃ i, v = (g (g.symm u.1 + 1), u.2 + t i) ∨
      v = (g (g.symm u.1 + 2), u.2 + (t i + t (i + 1)))) := by
  obtain ⟨w, h0, hn, ha, hsum⟩ := h
  let f : ZMod k → ZMod n → ZMod m := fun i c => t (w c.val + i)
  let e : ZMod n × ZMod m ≃ ZMod n × ZMod m := g.prodCongr (Equiv.refl _)
  have hf : ∀ i, ∑ x, f i x = σ i := by
    intro i
    rw [← hsum i, ← sum_zmodG (f i)]
    refine sum_congr rfl fun x hx => ?_
    simp only [f]; rw [ZMod.val_cast_of_lt (by simpa using hx)]
  have hw : ∀ c : ZMod n, w (c + 1).val = w c.val + 1 ∨ w c.val = w (c + 1).val + 1 := by
    intro c
    have h1 := ha c.val (ZMod.val_lt c)
    have h2 : w (c + 1).val = w (c.val + 1) := by
      rw [val_succ hn2]
      split_ifs with h
      · rw [h, h0, hn]
      · rfl
    rwa [h2]
  have hS : ∀ i c y, e.permCongr (skewG (f i)) (c, y) = (g (g.symm c + 1), y + f i (g.symm c)) := by
    intro i c y
    simp [e, skewG]
  refine Cov.of (ZMod.card k) (fun i => e.permCongr (skewG (f i)))
    (fun i => (skewG_trans _ (by rw [hf]; exact hσ i)).conj _) ?_
  rintro ⟨c, y⟩ v ⟨i, rfl | rfl⟩
  · refine ⟨i - w (g.symm c).val, Or.inl ?_⟩
    rw [hS]; simp [f]
  · have h1 : g.symm (g (g.symm c + 1)) = g.symm c + 1 := by simp
    have h2 : g.symm c + 1 + 1 = g.symm c + 2 := by ring
    rcases hw (g.symm c) with h | h
    · refine ⟨i - w (g.symm c).val, Or.inr (Or.inl ?_)⟩
      rw [hS, hS, h1, h2]
      simp only [f, h, Prod.mk.injEq, true_and]
      rw [show w (g.symm c).val + (i - w (g.symm c).val) = i from by ring,
        show w (g.symm c).val + 1 + (i - w (g.symm c).val) = i + 1 from by ring]; ring
    · refine ⟨i - w (g.symm c + 1).val, Or.inr (Or.inl ?_)⟩
      rw [hS, hS, h1, h2]
      simp only [f, h, Prod.mk.injEq, true_and]
      rw [show w (g.symm c + 1).val + (i - w (g.symm c + 1).val) = i from by ring,
        show w (g.symm c + 1).val + 1 + (i - w (g.symm c + 1).val) = i + 1 from by ring]; ring

/-- The cover of one cycle of slopes, columns in the order of `g`. -/
def Cyc.OnE (c : Cyc m) (g : ZMod n ≃ ZMod n) (u v : ZMod n × ZMod m) : Prop :=
  ∃ i, v = (g (g.symm u.1 + 1), u.2 + c.2 i) ∨ v = (g (g.symm u.1 + 2), u.2 + (c.2 i + c.2 (i + 1)))

theorem Cyc.Ok.covE [NeZero m] [NeZero n] {c : Cyc m} (hc : c.Ok) (hodd : n % 2 = 1) (h11 : 11 ≤ n)
    (hq : n.Coprime m) (g : ZMod n ≃ ZMod n) : Cov (ZMod n × ZMod m) (c.1 + 1) (c.OnE g) := by
  obtain ⟨k, t⟩ := c
  have hqu : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime _ _).2 hq
  rcases hc with ⟨h0, h1⟩ | ⟨⟨h0, hk⟩, h1⟩
  · simp only at h0 h1
    subst h0
    have sub : ∀ a b : ZMod (0 + 1), a = b := by decide
    have hw : Walks t n (fun i => n * t i) :=
      ⟨fun _ => 0, rfl, rfl, fun _ _ => Or.inl (sub _ _), fun i => by simp⟩
    exact Walks.covE (by omega) hw (fun i => hqu.mul (by rw [sub i 0]; exact (unit_iff _).2 h1)) g
  · simp only at h0 hk h1
    obtain ⟨h, hh⟩ : ∃ h, n = k + 1 + 2 * h := ⟨(n - (k + 1)) / 2, by omega⟩
    obtain ⟨a, b, hab, hi⟩ := h1 h (by
      rw [← unit_iff]
      convert hqu using 1
      rw [hh]; push_cast; ring)
    have hw := walks_exist t a.val b.val (h - a.val - b.val)
    rw [show k + 1 + 2 * (a.val + b.val + (h - a.val - b.val)) = n from by omega] at hw
    refine hw.covE (by omega) (fun i => (unit_iff _).2 ?_) g
    have := hi i
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]

theorem list_covE [NeZero m] [NeZero n] (L : List (Cyc m)) (hL : ∀ c ∈ L, c.Ok) (hodd : n % 2 = 1)
    (h11 : 11 ≤ n) (hq : n.Coprime m) (g : ZMod n ≃ ZMod n) :
    Cov (ZMod n × ZMod m) (len L) (fun u v => ∃ c ∈ L, c.OnE g u v) := by
  induction L with
  | nil => exact Cov.zero (by simp)
  | cons c L ih =>
    refine (((hL c (by simp)).covE hodd h11 hq g).add (ih fun c hc => hL c (by simp [hc]))).mono ?_
    rintro u v ⟨d, hd, h⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Or.inl h
    · exact Or.inr ⟨d, hd, h⟩

/-- Straight squares of step `s`, a unit. -/
theorem list_covU [NeZero m] [NeZero n] (L : List (Cyc m)) (hL : ∀ c ∈ L, c.Ok) (hodd : n % 2 = 1)
    (h11 : 11 ≤ n) (hq : n.Coprime m) {s : ZMod n} (hs : IsUnit s) :
    Cov (ZMod n × ZMod m) (len L) (fun u v => ∃ c ∈ L, ∃ i, v = (u.1 + s, u.2 + c.2 i) ∨
      v = (u.1 + 2 * s, u.2 + (c.2 i + c.2 (i + 1)))) := by
  obtain ⟨s, rfl⟩ := hs
  refine (list_covE L hL hodd h11 hq (Units.mulLeft s)).mono ?_
  rintro ⟨x, y⟩ v ⟨c, hc, i, h⟩
  refine ⟨c, hc, i, ?_⟩
  have e1 : (s : ZMod n) * ((↑s⁻¹ : ZMod n) * x + 1) = x + s := by
    rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul, mul_one]
  have e2 : (s : ZMod n) * ((↑s⁻¹ : ZMod n) * x + 2) = x + 2 * s := by
    rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul]; ring
  rcases h with rfl | rfl
  · exact Or.inl (Prod.ext e1.symm rfl)
  · exact Or.inr (Prod.ext e2.symm rfl)

theorem Thread.Ok.covU [NeZero m] [NeZero n] {T : Thread m} {w : ℤ} (hT : T.Ok w)
    (hw : IsUnit (w : ZMod n)) :
    Cov (ZMod n × ZMod m) m (fun u v => ∃ (e : ℤ) (b : ZMod m), T.Joins e b ∧
      v = (u.1 + e, u.2 + b)) := by
  obtain ⟨h1, h2, hp, hr⟩ := hT
  obtain ⟨wi, hwi⟩ := hw.exists_left_inv
  refine Cov.of (ZMod.card m) (T.perm h1 h2) ?_ ?_
  · intro a
    have hm : ∀ (c : ZMod n) y, ((T.perm h1 h2 a) ^ m) (c, y) = (c + w, y) := by
      intro c y; rw [T.pow, hp]; simp
    have hq : ∀ (r : ℕ) (c : ZMod n) y, ((T.perm h1 h2 a) ^ (m * r)) (c, y) = (c + r * w, y) := by
      intro r
      induction r with
      | zero => intros; simp
      | succ r ih =>
        intro c y
        rw [Nat.mul_succ, pow_add, Perm.mul_apply, hm, ih]
        simp only [Prod.mk.injEq, and_true]; push_cast; ring
    rintro ⟨c, y⟩ ⟨c', y'⟩
    obtain ⟨j, hj⟩ := hr (y - a) (y' - a)
    let c1 : ZMod n := c + (T.far j (y - a)).1
    have h0 : ((T.perm h1 h2 a) ^ (j : ℕ)) (c, y) = (c1, y') := by
      rw [T.pow, hj]; simp [c1]
    refine ⟨m * ((c' - c1) * wi).val + j, ?_⟩
    rw [pow_add, Perm.mul_apply, h0, hq]
    simp only [Prod.mk.injEq, and_true]
    rw [ZMod.natCast_zmod_val, mul_assoc, hwi]; ring
  · rintro ⟨c, y⟩ v ⟨e, b, ⟨z, hz⟩, rfl⟩
    have p1 : ∀ a (u : ZMod n × ZMod m), T.perm h1 h2 a u = ((T.perm h1 h2 a) ^ 1) u := by simp
    have p2 : ∀ a (u : ZMod n × ZMod m), T.perm h1 h2 a (T.perm h1 h2 a u) =
        ((T.perm h1 h2 a) ^ 2) u := by simp [pow_two]
    have q1 : y - (y - z) = z := by ring
    have q2 : y + b - (y + b - z) = z := by ring
    rcases hz with h | h | h | h
    · refine ⟨y - z, Or.inl ?_⟩
      rw [p1, T.pow, q1, h]; simp only [Prod.mk.injEq, true_and]; ring
    · refine ⟨y - z, Or.inr (Or.inl ?_)⟩
      rw [p2, T.pow, q1, h]; simp only [Prod.mk.injEq, true_and]; ring
    · refine ⟨y + b - z, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [p1, T.pow, q2, h]; simp only [Prod.mk.injEq]; constructor
      · push_cast; ring
      · ring
    · refine ⟨y + b - z, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [p2, T.pow, q2, h]; simp only [Prod.mk.injEq]; constructor
      · push_cast; ring
      · ring
end General

/-! ### Good orders and the product -/

/-- `K_n` splits into squares of Hamilton cycles, two of which are the squares of `x ↦ x + 1` and of
`x ↦ x + 4`: they join the points at distance ±1, ±2, ±4 and ±8, and `S` covers the other pairs.
Up to renaming the points, this says that the squares of some cycle `C` and of `C⁴` are in the
partition. -/
def Good (n : ℕ) : Prop :=
  ∃ (k : ℕ) (S : Fin k → Perm (ZMod n)), 4 * (k + 2) + 1 = n ∧ (∀ i, Trans (S i)) ∧
    ∀ u v : ZMod n, u ≠ v → (∃ e : ℤ, (e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8) ∧ (v - u = e ∨ u - v = e)) ∨
      ∃ i, Near (S i) u v

theorem two_unit {n : ℕ} (hodd : n % 2 = 1) : IsUnit (2 : ZMod n) := by
  have : Nat.Coprime 2 n := by
    rw [Nat.coprime_comm, Nat.coprime_two_right]; exact Nat.odd_iff.2 hodd
  have h := (ZMod.unitOfCoprime 2 this).isUnit
  simpa using h

section Prod
variable {m : ℕ}

/-- **Theorem.** If `n ≥ 11` is good and prime to `m`, one certificate for `m` splits `K_{mn}` into
squares of Hamilton cycles. -/
theorem Cert.prod [NeZero m] {T : Thread m} {w : ℤ} {A B C F : List (Cyc m)}
    (h : Cert T w A B C F) {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime m) :
    SqDec (m * n) := by
  obtain ⟨k, R, hk, htr, hR⟩ := hg
  have hodd : n % 2 = 1 := by omega
  have : NeZero n := ⟨by omega⟩
  have hm : 0 < m := NeZero.pos m
  have hge : n ≤ m * n := Nat.le_mul_of_pos_left _ hm
  have : NeZero (m * n) := ⟨by omega⟩
  have h2 := two_unit hodd
  have hw : IsUnit (w : ZMod n) := by
    obtain ⟨j, h | h⟩ := h.adv <;> rw [h] <;> push_cast
    · exact h2.pow _
    · exact (h2.pow _).neg
  have h4 : IsUnit (4 : ZMod n) := by have := h2.mul h2; norm_num at this; exact this
  choose ψ hψ using fun i => (htr i).coord (n := n) (by omega) (ZMod.card n)
  obtain ⟨S, tr, cv⟩ := (((h.thread.covU hw).add
    ((list_covU A h.cyc.1 hodd h11 hq isUnit_one).add
      ((list_covU B h.cyc.2.1 hodd h11 hq h2).add (list_covU C h.cyc.2.2.1 hodd h11 hq h4)))).add
    (Cov.biUnion (univ : Finset (Fin k)) _ fun i _ => list_covE F h.cyc.2.2.2 hodd h11 hq (ψ i)))
  have s1 : ∀ i x, ψ i ((ψ i).symm x + 1) = R i x := by
    intro i x; rw [hψ, Equiv.apply_symm_apply]
  have s2 : ∀ i x, ψ i ((ψ i).symm x + 2) = R i (R i x) := by
    intro i x; rw [show (ψ i).symm x + 2 = (ψ i).symm x + 1 + 1 from by ring, hψ, hψ,
      Equiv.apply_symm_apply]
  -- one orientation of every pair is covered
  have fwd : ∀ (c : ZMod n) (y b : ZMod m) (c' : ZMod n),
      (c' = c ∧ b ≠ 0) ∨ (∃ e : ℤ, (e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8) ∧ c' = c + e) ∨
        (∃ i, R i c = c' ∨ R i (R i c) = c') → ∃ i, Near (S i) (c, y) (c', y + b) := by
    intro c y b c' hyp
    apply cv
    rcases hyp with ⟨rfl, hb⟩ | ⟨e, he, rfl⟩ | ⟨i, hi⟩
    · exact Or.inl (Or.inl ⟨0, b, h.d0 b hb, by simp⟩)
    · rcases he with rfl | rfl | rfl | rfl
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
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨t, ht, i, Or.inl (by simp)⟩)))
      · rcases h.d8 b with h1 | ⟨t, ht, i, rfl⟩
        · exact Or.inl (Or.inl ⟨8, b, h1, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨t, ht, i, Or.inr (by norm_num)⟩)))
    · obtain ⟨⟨t, ht, j, hj⟩, ⟨t', ht', j', hj'⟩⟩ := h.full b
      rcases hi with rfl | rfl
      · exact Or.inr ⟨i, mem_univ _, t, ht, j, Or.inl (by rw [s1, hj])⟩
      · exact Or.inr ⟨i, mem_univ _, t', ht', j', Or.inr (by rw [s2, hj'])⟩
  refine Dec.sqDec (V := ZMod n × ZMod m) (by omega) (by simp [ZMod.card, mul_comm])
    ⟨_, S, ?_, tr, ?_⟩
  · obtain ⟨c1, c2⟩ := h.count
    rw [c2, Fintype.card_prod, ZMod.card, ZMod.card, card_univ, Fintype.card_fin]
    calc _ = (4 * (m + (len A + len B + len C)) + 1) + 4 * k * m := by ring
      _ = (4 * (k + 2) + 1) * m := by rw [c1]; ring
      _ = n * m := by rw [hk]
  · rintro ⟨c, y⟩ ⟨c', y'⟩ huv
    have e1 : y' = y + (y' - y) := by ring
    have e2 : y = y' + (y - y') := by ring
    have sw : (∃ i, Near (S i) (c', y') (c, y)) → ∃ i, Near (S i) (c, y) (c', y') :=
      fun ⟨i, hi⟩ => ⟨i, hi.symm⟩
    by_cases hc : c = c'
    · subst hc
      rw [e1]; refine fwd _ _ _ _ (Or.inl ⟨rfl, fun hy => huv ?_⟩)
      rw [Prod.mk.injEq]; exact ⟨rfl, (sub_eq_zero.1 hy).symm⟩
    · rcases hR c c' hc with ⟨e, he, h1 | h1⟩ | ⟨i, h1 | h1 | h1 | h1⟩
      · rw [e1]; exact fwd _ _ _ _ (Or.inr (Or.inl ⟨e, he, by rw [← h1]; ring⟩))
      · apply sw; rw [e2]; exact fwd _ _ _ _ (Or.inr (Or.inl ⟨e, he, by rw [← h1]; ring⟩))
      · rw [e1]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨i, Or.inl h1⟩))
      · rw [e1]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨i, Or.inr h1⟩))
      · apply sw; rw [e2]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨i, Or.inl h1⟩))
      · apply sw; rw [e2]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨i, Or.inr h1⟩))
end Prod

/-! ### Good orders that come back -/

/-- `GoodOn V`: the same as `Good`, before the points are numbered along `σ`. -/
def GoodOn (V : Type*) [Fintype V] : Prop :=
  ∃ σ : Perm V, Trans σ ∧ ∃ (k : ℕ) (S : Fin k → Perm V), 4 * (k + 2) + 1 = Fintype.card V ∧
    (∀ i, Trans (S i)) ∧ ∀ u v, u ≠ v → Near σ u v ∨ Near (σ ^ 4) u v ∨ ∃ i, Near (S i) u v

theorem GoodOn.good {V : Type*} [Fintype V] (h : GoodOn V) (h11 : 11 ≤ Fintype.card V) :
    Good (Fintype.card V) := by
  obtain ⟨σ, hσ, k, S, hk, hS, hc⟩ := h
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨e, he⟩ := hσ.coord (n := Fintype.card V) (by omega) rfl
  have hp : ∀ (j : ℕ) x, (σ ^ j) (e x) = e (x + j) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih => intro x; rw [pow_succ', Perm.mul_apply, ih, ← he]; congr 1; push_cast; ring
  have h1 : ∀ x, σ (e x) = e (x + 1) := fun x => (he x).symm
  have h4 : ∀ x, (σ ^ 4) (e x) = e (x + 4) := fun x => by rw [hp]; norm_num
  refine ⟨k, fun i => e.symm.permCongr (S i), hk, fun i => (hS i).conj _, fun u v huv => ?_⟩
  have key : ∀ d : ℤ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) → (u + d = v ∨ v + d = u) →
      ∃ d : ℤ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧ (v - u = d ∨ u - v = d) := by
    rintro d hd (h | h)
    · exact ⟨d, hd, Or.inl (by rw [← h]; ring)⟩
    · exact ⟨d, hd, Or.inr (by rw [← h]; ring)⟩
  rcases hc _ _ (e.injective.ne huv) with hn | hn | ⟨i, hn⟩
  · unfold Near at hn
    simp only [h1, e.apply_eq_iff_eq] at hn
    left
    rcases hn with h | h | h | h
    · exact key 1 (by norm_num) (Or.inl (by push_cast; exact h))
    · exact key 2 (by norm_num) (Or.inl (by rw [← h]; push_cast; ring))
    · exact key 1 (by norm_num) (Or.inr (by push_cast; exact h))
    · exact key 2 (by norm_num) (Or.inr (by rw [← h]; push_cast; ring))
  · unfold Near at hn
    simp only [h4, e.apply_eq_iff_eq] at hn
    left
    rcases hn with h | h | h | h
    · exact key 4 (by norm_num) (Or.inl (by push_cast; exact h))
    · exact key 8 (by norm_num) (Or.inl (by rw [← h]; push_cast; ring))
    · exact key 4 (by norm_num) (Or.inr (by push_cast; exact h))
    · exact key 8 (by norm_num) (Or.inr (by rw [← h]; push_cast; ring))
  · exact Or.inr ⟨i, Near.conj e.symm (by simpa using hn)⟩

theorem addRight_pow_apply {N : ℕ} (s : ZMod N) (j : ℕ) (x : ZMod N) :
    (Equiv.addRight s ^ j) x = x + j * s := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Perm.mul_apply, ih, Equiv.coe_addRight]; push_cast; ring

/-- **Theorem.** The primes of Theorem 1.3 are good. -/
theorem good_prime {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (h4 : 4 ∣ orderOf (2 : ZMod q)) :
    Good q := by
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨P, hP, hP0, hd⟩ := steps h11 h4
  let f := P.equivFin
  refine ⟨P.card, fun i => Equiv.addRight (f.symm i).1, by omega, fun i => ?_, fun u v huv => ?_⟩
  · intro x y
    refine ⟨((y - x) * (f.symm i).1⁻¹).val, ?_⟩
    rw [addRight_pow_apply, ZMod.natCast_zmod_val, mul_assoc,
      inv_mul_cancel₀ (hP0 _ (f.symm i).2)]
    ring
  · rcases hd (v - u) (sub_ne_zero.2 huv.symm) with ⟨e, he, h | h⟩ | ⟨s, hs, h | h | h | h⟩
    · exact Or.inl ⟨e, he, Or.inl h⟩
    · exact Or.inl ⟨e, he, Or.inr (by linear_combination -h)⟩
    all_goals refine Or.inr ⟨f ⟨s, hs⟩, ?_⟩
    all_goals simp only [Equiv.symm_apply_apply, Near, Equiv.coe_addRight]
    · exact Or.inl (by linear_combination -h)
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))

theorem len_erase {m : ℕ} [DecidableEq (Cyc m)] {L : List (Cyc m)} {c : Cyc m} (h : c ∈ L) :
    len (L.erase c) + (c.1 + 1) = len L := by
  unfold len
  rw [((List.perm_cons_erase h).map _).sum_eq]
  simp [add_comm]

section Again
variable {m : ℕ}

/-- **Theorem.** If the certificate has the straight square of slope `a` at step 1 and that of
slope `4a` at step 4, the product order `mn` is good again. -/
theorem Cert.good [NeZero m] {T : Thread m} {w : ℤ} {A B C F : List (Cyc m)}
    (h : Cert T w A B C F) {a : ZMod m} (ha : a.val.Coprime m)
    {f1 f4 : ZMod 1 → ZMod m} (hA : (⟨0, f1⟩ : Cyc m) ∈ A) (h1 : ∀ i, f1 i = a)
    (hC : (⟨0, f4⟩ : Cyc m) ∈ C) (h4a : ∀ i, f4 i = 4 * a)
    {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime m) : Good (m * n) := by
  classical
  obtain ⟨k, R, hk, htr, hR⟩ := hg
  have hodd : n % 2 = 1 := by omega
  have : NeZero n := ⟨by omega⟩
  have hm : 0 < m := NeZero.pos m
  have h2 := two_unit hodd
  have hw : IsUnit (w : ZMod n) := by
    obtain ⟨j, h | h⟩ := h.adv <;> rw [h] <;> push_cast
    · exact h2.pow _
    · exact (h2.pow _).neg
  have h4 : IsUnit (4 : ZMod n) := by have := h2.mul h2; norm_num at this; exact this
  choose ψ hψ using fun i => (htr i).coord (n := n) (by omega) (ZMod.card n)
  let σ : Perm (ZMod n × ZMod m) := skewG (fun _ => a)
  have hσ1 : ∀ x y, σ (x, y) = (x + 1, y + a) := fun _ _ => rfl
  have hσp : ∀ (j : ℕ) x y, (σ ^ j) (x, y) = (x + j, y + j * a) := by
    intro j
    induction j with
    | zero => intro x y; simp
    | succ j ih => intro x y; rw [pow_succ', Perm.mul_apply, ih, hσ1]; ext <;> push_cast <;> ring
  have hσt : Trans σ := by
    refine skewG_trans _ ?_
    rw [Finset.sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    refine ((ZMod.isUnit_iff_coprime n m).2 hq).mul ?_
    rw [← ZMod.natCast_zmod_val a]; exact (ZMod.isUnit_iff_coprime _ m).2 ha
  have n1 : ∀ c y, Near σ (c, y) (c + ((1 : ℤ) : ZMod n), y + a) :=
    fun c y => Or.inl (by rw [hσ1]; simp)
  have n2 : ∀ c y, Near σ (c, y) (c + ((2 : ℤ) : ZMod n), y + (a + a)) :=
    fun c y => Or.inr (Or.inl (by rw [hσ1, hσ1]; ext <;> push_cast <;> ring))
  have n4 : ∀ c y, Near (σ ^ 4) (c, y) (c + ((4 : ℤ) : ZMod n), y + 4 * a) :=
    fun c y => Or.inl (by rw [hσp]; ext <;> push_cast <;> ring)
  have n8 : ∀ c y, Near (σ ^ 4) (c, y) (c + ((8 : ℤ) : ZMod n), y + (4 * a + 4 * a)) :=
    fun c y => Or.inr (Or.inl (by rw [hσp, hσp]; ext <;> push_cast <;> ring))
  obtain ⟨S, tr, cv⟩ := (((h.thread.covU hw).add
    ((list_covU (A.erase ⟨0, f1⟩) (fun c hc => h.cyc.1 c (List.mem_of_mem_erase hc))
        hodd h11 hq isUnit_one).add
      ((list_covU B h.cyc.2.1 hodd h11 hq h2).add
        (list_covU (C.erase ⟨0, f4⟩)
          (fun c hc => h.cyc.2.2.1 c (List.mem_of_mem_erase hc)) hodd h11 hq h4)))).add
    (Cov.biUnion (univ : Finset (Fin k)) _ fun i _ => list_covE F h.cyc.2.2.2 hodd h11 hq (ψ i)))
  have s1 : ∀ i x, ψ i ((ψ i).symm x + 1) = R i x := by
    intro i x; rw [hψ, Equiv.apply_symm_apply]
  have s2 : ∀ i x, ψ i ((ψ i).symm x + 2) = R i (R i x) := by
    intro i x; rw [show (ψ i).symm x + 2 = (ψ i).symm x + 1 + 1 from by ring, hψ, hψ,
      Equiv.apply_symm_apply]
  have fwd : ∀ (c : ZMod n) (y b : ZMod m) (c' : ZMod n),
      (c' = c ∧ b ≠ 0) ∨ (∃ e : ℤ, (e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8) ∧ c' = c + e) ∨
        (∃ i, R i c = c' ∨ R i (R i c) = c') →
      Near σ (c, y) (c', y + b) ∨ Near (σ ^ 4) (c, y) (c', y + b) ∨
        ∃ i, Near (S i) (c, y) (c', y + b) := by
    intro c y b c' hyp
    rcases hyp with ⟨rfl, hb⟩ | ⟨e, he, rfl⟩ | ⟨i, hi⟩
    · refine Or.inr (Or.inr (cv _ _ ?_))
      exact Or.inl (Or.inl ⟨0, b, h.d0 b hb, by simp⟩)
    · rcases he with rfl | rfl | rfl | rfl
      · rcases h.d1 b with h1 | ⟨t, ht, i, rfl⟩
        · exact Or.inr (Or.inr (cv _ _ (Or.inl (Or.inl ⟨1, b, h1, rfl⟩))))
        · by_cases et : t = ⟨0, f1⟩
          · subst et; have := n1 c y; rw [← h1 i] at this; exact Or.inl this
          · refine Or.inr (Or.inr (cv _ _ ?_))
            exact Or.inl (Or.inr (Or.inl ⟨t, (List.mem_erase_of_ne et).2 ht, i, Or.inl (by simp)⟩))
      · rcases h.d2 b with h1 | ⟨t, ht, i, rfl⟩ | ⟨t, ht, i, rfl⟩
        · exact Or.inr (Or.inr (cv _ _ (Or.inl (Or.inl ⟨2, b, h1, rfl⟩))))
        · by_cases et : t = ⟨0, f1⟩
          · subst et; have := n2 c y
            rw [show a + a = f1 i + f1 (i + 1) by rw [h1, h1]] at this; exact Or.inl this
          · refine Or.inr (Or.inr (cv _ _ ?_))
            exact Or.inl (Or.inr (Or.inl ⟨t, (List.mem_erase_of_ne et).2 ht, i, Or.inr (by simp)⟩))
        · refine Or.inr (Or.inr (cv _ _ ?_))
          exact Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, i, Or.inl (by simp)⟩)))
      · rcases h.d4 b with h1 | ⟨t, ht, i, rfl⟩ | ⟨t, ht, i, rfl⟩
        · exact Or.inr (Or.inr (cv _ _ (Or.inl (Or.inl ⟨4, b, h1, rfl⟩))))
        · refine Or.inr (Or.inr (cv _ _ ?_))
          exact Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, i, Or.inr (by norm_num)⟩)))
        · by_cases et : t = ⟨0, f4⟩
          · subst et; have := n4 c y; rw [← h4a i] at this; exact Or.inr (Or.inl this)
          · refine Or.inr (Or.inr (cv _ _ ?_))
            exact Or.inl (Or.inr (Or.inr (Or.inr
              ⟨t, (List.mem_erase_of_ne et).2 ht, i, Or.inl (by simp)⟩)))
      · rcases h.d8 b with h1 | ⟨t, ht, i, rfl⟩
        · exact Or.inr (Or.inr (cv _ _ (Or.inl (Or.inl ⟨8, b, h1, rfl⟩))))
        · by_cases et : t = ⟨0, f4⟩
          · subst et; have := n8 c y
            rw [show 4 * a + 4 * a = f4 i + f4 (i + 1) by rw [h4a, h4a]] at this
            exact Or.inr (Or.inl this)
          · refine Or.inr (Or.inr (cv _ _ ?_))
            exact Or.inl (Or.inr (Or.inr (Or.inr
              ⟨t, (List.mem_erase_of_ne et).2 ht, i, Or.inr (by norm_num)⟩)))
    · refine Or.inr (Or.inr (cv _ _ ?_))
      obtain ⟨⟨t, ht, j, hj⟩, ⟨t', ht', j', hj'⟩⟩ := h.full b
      rcases hi with rfl | rfl
      · exact Or.inr ⟨i, mem_univ _, t, ht, j, Or.inl (by rw [s1, hj])⟩
      · exact Or.inr ⟨i, mem_univ _, t', ht', j', Or.inr (by rw [s2, hj'])⟩
  have hG : GoodOn (ZMod n × ZMod m) := by
    refine ⟨σ, hσt, _, S, ?_, tr, ?_⟩
    · obtain ⟨c1, c2⟩ := h.count
      have eA : len (A.erase ⟨0, f1⟩) + 1 = len A := len_erase hA
      have eC : len (C.erase ⟨0, f4⟩) + 1 = len C := len_erase hC
      rw [c2, Fintype.card_prod, ZMod.card, ZMod.card, card_univ, Fintype.card_fin, ← hk]
      nlinarith
    · rintro ⟨c, y⟩ ⟨c', y'⟩ huv
      have e1 : y' = y + (y' - y) := by ring
      have e2 : y = y' + (y - y') := by ring
      have sw : (Near σ (c', y') (c, y) ∨ Near (σ ^ 4) (c', y') (c, y) ∨
          ∃ i, Near (S i) (c', y') (c, y)) → Near σ (c, y) (c', y') ∨
          Near (σ ^ 4) (c, y) (c', y') ∨ ∃ i, Near (S i) (c, y) (c', y') := by
        rintro (h | h | ⟨i, h⟩)
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr ⟨i, h.symm⟩)
      by_cases hc : c = c'
      · subst hc
        rw [e1]; refine fwd _ _ _ _ (Or.inl ⟨rfl, fun hy => huv ?_⟩)
        rw [Prod.mk.injEq]; exact ⟨rfl, (sub_eq_zero.1 hy).symm⟩
      · rcases hR c c' hc with ⟨e, he, h1 | h1⟩ | ⟨i, h1 | h1 | h1 | h1⟩
        · rw [e1]; exact fwd _ _ _ _ (Or.inr (Or.inl ⟨e, he, by rw [← h1]; ring⟩))
        · apply sw; rw [e2]; exact fwd _ _ _ _ (Or.inr (Or.inl ⟨e, he, by rw [← h1]; ring⟩))
        · rw [e1]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨i, Or.inl h1⟩))
        · rw [e1]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨i, Or.inr h1⟩))
        · apply sw; rw [e2]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨i, Or.inl h1⟩))
        · apply sw; rw [e2]; exact fwd _ _ _ _ (Or.inr (Or.inr ⟨i, Or.inr h1⟩))
  have := hG.good (by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; exact le_trans h11 (Nat.le_mul_of_pos_right n hm))
  rwa [Fintype.card_prod, ZMod.card, ZMod.card, mul_comm] at this
end Again

end HamiltonSquares

open HamiltonSquares in
#print axioms Cert.prod
open HamiltonSquares in
#print axioms Cert.good
open HamiltonSquares in
#print axioms good_prime
