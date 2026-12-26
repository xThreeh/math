import HamiltonSquares.Main

open Equiv Finset

namespace HamiltonSquares

/-! # From `K_n` to `K_{29 n}` when 29 does not divide `n`

Same plan as the step by 13: every point becomes a column of 29 points. One square of the small
decomposition becomes 36 squares (29 translates of one thread that advances two columns every 29 steps,
four straight squares of slopes 4, 10, 17, 27 and three straight squares whose slope runs on the triangle 0, 1, 28);
every other square becomes 29 squares on independent sets. -/

instance primeTwentyNine : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-! ### Skew products with fibre `ZMod 29` -/

def skew29 {n : ℕ} (f : ZMod n → ZMod 29) : Perm (ZMod n × ZMod 29) where
  toFun p := (p.1 + 1, p.2 + f p.1)
  invFun p := (p.1 - 1, p.2 - f (p.1 - 1))
  left_inv p := by simp
  right_inv p := by simp

theorem skew29_pow {n : ℕ} (f : ZMod n → ZMod 29) (j : ℕ) (c : ZMod n) (y : ZMod 29) :
    ((skew29 f) ^ j) (c, y) = (c + j, y + ∑ i ∈ range j, f (c + i)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, sum_range_succ]
    simp only [skew29, Equiv.coe_fn_mk, Prod.mk.injEq]
    constructor
    · push_cast; ring
    · ring

theorem sum_zmod29 {n : ℕ} [NeZero n] (g : ZMod n → ZMod 29) :
    ∑ i ∈ range n, g (i : ZMod n) = ∑ x, g x := by
  refine sum_nbij' (fun i => (i : ZMod n)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro x _; simpa using ZMod.val_lt x
  · intro i hi; exact ZMod.val_cast_of_lt (by simpa using hi)
  · intro x _; simp
  · intros; rfl

theorem skew29_trans {n : ℕ} [NeZero n] (f : ZMod n → ZMod 29) (hf : ∑ x, f x ≠ 0) :
    Trans (skew29 f) := by
  have hn : ∀ c y, ((skew29 f) ^ n) (c, y) = (c, y + ∑ x, f x) := by
    intro c y
    have h := Equiv.sum_comp (Equiv.addLeft c) f
    simp only [Equiv.coe_addLeft] at h
    rw [skew29_pow, sum_zmod29 (fun i => f (c + i)), h]; simp
  have hq : ∀ q c y, ((skew29 f) ^ (n * q)) (c, y) = (c, y + q * ∑ x, f x) := by
    intro q
    induction q with
    | zero => intros; simp
    | succ q ih =>
      intro c y
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, hn, ih]
      simp only [Prod.mk.injEq, true_and]; push_cast; ring
  rintro ⟨c, y⟩ ⟨c', y'⟩
  let j0 := (c' - c).val
  let y1 := y + ∑ i ∈ range j0, f (c + i)
  refine ⟨n * ((y' - y1) / ∑ x, f x).val + j0, ?_⟩
  have h0 : ((skew29 f) ^ j0) (c, y) = (c', y1) := by
    rw [skew29_pow]; simp [j0, y1]
  rw [pow_add, Perm.mul_apply, h0, hq]
  simp only [Prod.mk.injEq, true_and]
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hf]; ring

/-! ### The thread: 29 translates of one periodic path -/

def nxt29 : ZMod 29 → ZMod 29 :=
  (![23, 21, 16, 8, 22, 27, 0, 24, 18, 19, 3, 13, 20, 26, 15, 25, 11, 10, 5, 1, 2, 14, 7, 17, 12, 28, 6, 9, 4] : Fin 29 → Fin 29)
def prv29 : ZMod 29 → ZMod 29 :=
  (![6, 19, 20, 10, 28, 18, 26, 22, 3, 27, 17, 16, 24, 11, 21, 14, 2, 23, 8, 9, 12, 1, 4, 0, 7, 15, 13, 5, 25] : Fin 29 → Fin 29)
def stp29 : ZMod 29 → ℤ := (![-2, 1, 1, -2, 2, 0, 2, -1, 0, -2, 2, 1, -2, 1, 0, -1, 0, -2, 2, 1, 0, -1, -1, 0, 2, 0, 0, 2, -1] : Fin 29 → ℤ)

theorem prv_nxt29 : ∀ y, prv29 (nxt29 y) = y := by decide
theorem nxt_prv29 : ∀ y, nxt29 (prv29 y) = y := by decide

def thread29 {n : ℕ} (a : ZMod 29) : Perm (ZMod n × ZMod 29) where
  toFun p := (p.1 + stp29 (p.2 - a), nxt29 (p.2 - a) + a)
  invFun p := (p.1 - stp29 (prv29 (p.2 - a)), prv29 (p.2 - a) + a)
  left_inv p := by simp [prv_nxt29]
  right_inv p := by simp [nxt_prv29]

def far29 : ℕ → ZMod 29 → ℤ × ZMod 29
  | 0, y => (0, y)
  | j + 1, y => ((far29 j y).1 + stp29 (far29 j y).2, nxt29 (far29 j y).2)

theorem thread29_pow {n : ℕ} (a : ZMod 29) (j : ℕ) (c : ZMod n) (y : ZMod 29) :
    ((thread29 a) ^ j) (c, y) = (c + (far29 j (y - a)).1, (far29 j (y - a)).2 + a) := by
  induction j with
  | zero => simp [far29]
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp only [thread29, Equiv.coe_fn_mk, far29, add_sub_cancel_right, Prod.mk.injEq, and_true]
    push_cast; ring

theorem far29_period : ∀ y, far29 29 y = (2, y) := by decide
set_option maxRecDepth 100000 in
theorem far29_reach : ∀ y y' : ZMod 29, ∃ j : Fin 29, (far29 j y).2 = y' := by decide +kernel

theorem thread29_trans {n : ℕ} [NeZero n] (hn : Odd n) (a : ZMod 29) : Trans (thread29 (n := n) a) := by
  have h29 : ∀ c y, ((thread29 (n := n) a) ^ 29) (c, y) = (c + 2, y) := by
    intro c y; rw [thread29_pow, far29_period]; simp
  have hq : ∀ (q : ℕ) c y, ((thread29 (n := n) a) ^ (29 * q)) (c, y) = (c + 2 * q, y) := by
    intro q
    induction q with
    | zero => intros; simp
    | succ q ih =>
      intro c y
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, h29, ih]
      simp only [Prod.mk.injEq, and_true]; push_cast; ring
  rintro ⟨c, y⟩ ⟨c', y'⟩
  obtain ⟨j, hj⟩ := far29_reach (y - a) (y' - a)
  let c1 : ZMod n := c + (far29 j (y - a)).1
  have h0 : ((thread29 (n := n) a) ^ (j : ℕ)) (c, y) = (c1, y') := by
    rw [thread29_pow, hj]; simp [c1]
  obtain ⟨m, hm⟩ := hn
  have hm0 : (2 : ZMod n) * m + 1 = 0 := by
    have : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by rw [← hm]; exact ZMod.natCast_self n
    push_cast at this; exact this
  refine ⟨29 * ((m + 1) * (c' - c1).val) + j, ?_⟩
  rw [pow_add, Perm.mul_apply, h0, hq]
  simp only [Prod.mk.injEq, and_true]
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination (c' - c1) * hm0

/-- The slopes of the four straight squares that never change slope. -/
def fix29 : Fin 4 → ZMod 29 := (![4, 10, 17, 27] : Fin 4 → Fin 29)

theorem fix29_ne : ∀ k, fix29 k ≠ 0 := by decide

def Joins29 (a : ZMod 29) (e : ℤ) (y y' : ZMod 29) : Prop :=
  far29 1 (y - a) = (e, y' - a) ∨ far29 2 (y - a) = (e, y' - a) ∨
  far29 1 (y' - a) = (-e, y - a) ∨ far29 2 (y' - a) = (-e, y - a)

instance (a e y y') : Decidable (Joins29 a e y y') := by unfold Joins29; infer_instance

theorem Joins29.near {n : ℕ} {a e y y'} (h : Joins29 a e y y') (c : ZMod n) :
    Near (thread29 a) (c, y) (c + e, y') := by
  have p1 : ∀ u, (thread29 (n := n) a) u = ((thread29 a) ^ 1) u := by simp
  have p2 : ∀ u, (thread29 (n := n) a) ((thread29 a) u) = ((thread29 a) ^ 2) u := by
    simp [pow_two]
  unfold Near
  simp only [p2]
  rw [p1 (c, y), p1 (c + e, y')]
  simp only [thread29_pow]
  rcases h with h | h | h | h <;> simp [h]

set_option maxRecDepth 100000 in
theorem joins29_zero : ∀ y y' : ZMod 29, y ≠ y' → ∃ a, Joins29 a 0 y y' := by decide +kernel
set_option maxRecDepth 100000 in
theorem joins29_one : ∀ y y' : ZMod 29, (y' - y = 0 ∨ y' - y = 1 ∨ y' - y = 28) ∨
    (∃ k, fix29 k = y' - y) ∨ ∃ a, Joins29 a 1 y y' := by decide +kernel
set_option maxRecDepth 100000 in
theorem joins29_two : ∀ y y' : ZMod 29, (y' - y = 0 ∨ y' - y = 1 ∨ y' - y = 28) ∨
    (∃ k, fix29 k + fix29 k = y' - y) ∨ ∃ a, Joins29 a 2 y y' := by decide +kernel

/-! ### Seven straight squares -/

def slope29 : ZMod 3 → ZMod 29 := (![0, 1, 28] : Fin 3 → Fin 29)

theorem sum_walk29 (h j : ℕ) (G : ZMod 3 → ZMod 29) (q : ℕ) (hq : q ≤ h) :
    ∑ x ∈ range (2 * q), G (walk h j x) =
      q * G 0 + (min q j : ℕ) * G 2 + (q - j : ℕ) * G 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 from by ring, sum_range_succ, sum_range_succ,
      ih (by omega)]
    have w0 : walk h j (2 * q) = 0 := by
      unfold walk; rw [if_neg (by omega), if_pos (by omega)]
    rw [w0]
    by_cases hj : q < j
    · have w1 : walk h j (2 * q + 1) = 2 := by
        unfold walk; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [w1, show min (q + 1) j = min q j + 1 from by omega,
        show q + 1 - j = 0 from by omega, show q - j = 0 from by omega]
      push_cast; ring
    · have w1 : walk h j (2 * q + 1) = 1 := by
        unfold walk; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [w1, show min (q + 1) j = min q j from by omega,
        show q + 1 - j = (q - j) + 1 from by omega]
      push_cast; ring

theorem choose_j29 : ∀ h : ZMod 29, 2 * h + 1 ≠ 0 → ∃ j : Fin 4, 1 ≤ j.val ∧
    ∀ i : ZMod 3, h * slope29 (0 + i) + (j.val : ZMod 29) * slope29 (2 + i) +
      (h - (j.val : ZMod 29)) * slope29 (1 + i) + slope29 (2 + i) ≠ 0 := by decide +kernel

theorem slope29_one : ∀ (a : ZMod 3) (s : ZMod 29), s = 0 ∨ s = 1 ∨ s = 28 →
    ∃ i, slope29 (a + i) = s := by decide
theorem slope29_two : ∀ (a b : ZMod 3) (s : ZMod 29), a ≠ b → s = 0 ∨ s = 1 ∨ s = 28 →
    ∃ i, slope29 (a + i) + slope29 (b + i) = s := by decide

/-- `C_n²` with every vertex replaced by `K_29`: 36 squares of Hamilton cycles cover it. -/
theorem full29 {n : ℕ} [NeZero n] (hn : Odd n) (h9 : 9 ≤ n) (h29 : ¬ 29 ∣ n) :
    ∃ S : ZMod 29 ⊕ (ZMod 3 ⊕ Fin 4) → Perm (ZMod n × ZMod 29), (∀ i, Trans (S i)) ∧
      ∀ (c : ZMod n) (y y' : ZMod 29), (y ≠ y' → ∃ i, Near (S i) (c, y) (c, y')) ∧
        (∃ i, Near (S i) (c, y) (c + 1, y')) ∧ ∃ i, Near (S i) (c, y) (c + 2, y') := by
  obtain ⟨h, rfl⟩ := hn
  have hh : 2 * (h : ZMod 29) + 1 ≠ 0 := by
    intro e
    apply h29
    have : (((2 * h + 1 : ℕ)) : ZMod 29) = 0 := by push_cast; exact e
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  obtain ⟨⟨j, hj4⟩, hj1, hj⟩ := choose_j29 h hh
  simp only at hj1 hj
  let f : ZMod 3 → ZMod (2 * h + 1) → ZMod 29 := fun i c => slope29 (walk h j c.val + i)
  let one : Fin 4 → ZMod (2 * h + 1) → ZMod 29 := fun k _ => fix29 k
  have hstep : ∀ c : ZMod (2 * h + 1), walk h j c.val ≠ walk h j (c + 1).val := by
    intro c
    have h1 := ZMod.val_lt c
    rw [val_succ (by omega)]
    unfold walk
    split_ifs <;> first | decide | (exfalso; omega)
  have hsum : ∀ i, ∑ x, f i x ≠ 0 := by
    intro i
    rw [← sum_zmod29 (f i)]
    have e1 : ∑ x ∈ range (2 * h + 1), f i (x : ZMod (2 * h + 1)) =
        ∑ x ∈ range (2 * h + 1), slope29 (walk h j x + i) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [f]; rw [ZMod.val_cast_of_lt (by simpa using hx)]
    have w : walk h j (2 * h) = 2 := by simp [walk]
    rw [e1, sum_range_succ, sum_walk29 h j (fun a => slope29 (a + i)) h le_rfl, w,
      show min h j = j from by omega, Nat.cast_sub (by omega)]
    exact hj i
  have hone : ∀ k, ∑ x, one k x ≠ 0 := by
    intro k
    simp only [one, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; exact mul_ne_zero hh (fix29_ne k)
  refine ⟨Sum.elim (fun a => thread29 a) (Sum.elim (fun i => skew29 (f i)) fun k => skew29 (one k)),
    ?_, ?_⟩
  · rintro (a | i | k)
    · exact thread29_trans ⟨h, rfl⟩ a
    · exact skew29_trans _ (hsum i)
    · exact skew29_trans _ (hone k)
  · intro c y y'
    refine ⟨fun hy => ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := joins29_zero y y' hy
      exact ⟨Sum.inl a, by simpa using ha.near c⟩
    · rcases joins29_one y y' with hs | ⟨k, hk⟩ | ⟨a, ha⟩
      · obtain ⟨i, hi⟩ := slope29_one (walk h j c.val) _ hs
        refine ⟨Sum.inr (Sum.inl i), Or.inl ?_⟩
        simp only [skew29, Sum.elim_inr, Sum.elim_inl, Equiv.coe_fn_mk, Prod.mk.injEq, f, true_and]
        rw [hi]; ring
      · refine ⟨Sum.inr (Sum.inr k), Or.inl ?_⟩
        simp only [skew29, Sum.elim_inr, Equiv.coe_fn_mk, Prod.mk.injEq, one, true_and]
        rw [hk]; ring
      · exact ⟨Sum.inl a, by simpa using ha.near c⟩
    · rcases joins29_two y y' with hs | ⟨k, hk⟩ | ⟨a, ha⟩
      · obtain ⟨i, hi⟩ := slope29_two _ _ _ (hstep c) hs
        refine ⟨Sum.inr (Sum.inl i), Or.inr (Or.inl ?_)⟩
        simp only [skew29, Sum.elim_inr, Sum.elim_inl, Equiv.coe_fn_mk, f, Prod.mk.injEq]
        constructor
        · ring
        · rw [add_assoc, hi]; ring
      · refine ⟨Sum.inr (Sum.inr k), Or.inr (Or.inl ?_)⟩
        simp only [skew29, Sum.elim_inr, Equiv.coe_fn_mk, Prod.mk.injEq, one]
        constructor
        · ring
        · rw [add_assoc, hk]; ring
      · exact ⟨Sum.inl a, by simpa using ha.near c⟩

/-! ### Independent sets instead of `K_29` -/

def lab29 (s j : ZMod 29) : Perm (ZMod 29) where
  toFun k := if s = 0 then k else j + s * k
  invFun y := if s = 0 then y else (y - j) / s
  left_inv k := by by_cases h : s = 0 <;> simp [h]
  right_inv y := by
    by_cases h : s = 0
    · simp [h]
    · simp only [h, if_false]; field_simp; ring

theorem lab29_solve {s s' : ZMod 29} (h : s ≠ s') (u y y' : ZMod 29) :
    ∃ j k, lab29 s j k = y ∧ lab29 s' j (k + u) = y' := by
  by_cases h0 : s = 0
  · subst h0
    have h1 : s' ≠ 0 := fun e => h e.symm
    exact ⟨y' - s' * (y + u), y, by simp [lab29], by simp [lab29, h1]⟩
  · by_cases h1 : s' = 0
    · subst h1
      exact ⟨y - s * (y' - u), y' - u, by simp [lab29, h0], by simp [lab29]⟩
    · have h2 : s - s' ≠ 0 := sub_ne_zero.2 h
      refine ⟨y - s * ((y - y' + s' * u) / (s - s')), (y - y' + s' * u) / (s - s'), ?_, ?_⟩
      · simp [lab29, h0]
      · simp only [lab29, h1, Equiv.coe_fn_mk, if_false]; field_simp; ring

/-- `C_n²` with every vertex replaced by 29 independent ones: 29 squares of Hamilton cycles. -/
theorem hollow29 {n : ℕ} [NeZero n] (h5 : 5 ≤ n) :
    ∃ S : ZMod 29 → Perm (ZMod n × ZMod 29), (∀ i, Trans (S i)) ∧
      ∀ (c : ZMod n) (y y' : ZMod 29),
        (∃ i, Near (S i) (c, y) (c + 1, y')) ∧ ∃ i, Near (S i) (c, y) (c + 2, y') := by
  let s : ZMod n → ZMod 29 := fun c => (col n c.val : ZMod 29)
  let g : ZMod n → ZMod 29 := fun c => if c + 1 = 0 then 1 else 0
  have cast5 : ∀ a b : Fin 5, a ≠ b → ((a.val : ℕ) : ZMod 29) ≠ ((b.val : ℕ) : ZMod 29) := by decide
  have cne : ∀ a b, col n a ≠ col n b → (col n a : ZMod 29) ≠ (col n b : ZMod 29) := by
    intro a b hab
    exact cast5 ⟨_, col_lt n a⟩ ⟨_, col_lt n b⟩ (by simpa [Fin.ext_iff] using hab)
  have h1 : ∀ c, s c ≠ s (c + 1) := by
    intro c
    refine cne _ _ ?_
    have := ZMod.val_lt c
    rw [val_succ (by omega)]
    unfold col
    split_ifs <;> omega
  have h2 : ∀ c, s c ≠ s (c + 1 + 1) := by
    intro c
    refine cne _ _ ?_
    have := ZMod.val_lt c
    rw [val_succ (by omega), val_succ (by omega)]
    unfold col
    split_ifs <;> omega
  have hg : ∑ x, g x ≠ 0 := by
    have : ∑ x, g x = 1 := by
      simp only [g, add_eq_zero_iff_eq_neg]
      rw [Finset.sum_ite_eq']; simp
    rw [this]; decide
  let E : ZMod 29 → ZMod n × ZMod 29 ≃ ZMod n × ZMod 29 := fun j =>
    { toFun := fun p => (p.1, lab29 (s p.1) j p.2)
      invFun := fun p => (p.1, (lab29 (s p.1) j).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun j => (E j).permCongr (skew29 g), fun j => (skew29_trans g hg).conj _, ?_⟩
  intro c y y'
  constructor
  · obtain ⟨j, k, hk, hk'⟩ := lab29_solve (h1 c) (g c) y y'
    refine ⟨j, Near.conj _ (Or.inl ?_)⟩
    have e1 : (E j).symm (c, y) = (c, k) := by rw [Equiv.symm_apply_eq]; simp [E, hk]
    have e2 : (E j).symm (c + 1, y') = (c + 1, k + g c) := by
      rw [Equiv.symm_apply_eq]; simp [E, hk']
    rw [e1, e2]; simp [skew29]
  · obtain ⟨j, k, hk, hk'⟩ := lab29_solve (h2 c) (g c + g (c + 1)) y y'
    refine ⟨j, Near.conj _ (Or.inr (Or.inl ?_))⟩
    have e1 : (E j).symm (c, y) = (c, k) := by rw [Equiv.symm_apply_eq]; simp [E, hk]
    have e2 : (E j).symm (c + 2, y') = (c + 1 + 1, k + (g c + g (c + 1))) := by
      rw [Equiv.symm_apply_eq, show c + 2 = c + 1 + 1 from by ring]; simp [E, hk']
    rw [e1, e2]; simp [skew29, add_assoc]

/-! ### The step -/

theorem Dec.mul29 {V : Type*} [Fintype V] (h : Dec V) (h9 : 9 ≤ Fintype.card V)
    (h29 : ¬ 29 ∣ Fintype.card V) : Dec (V × ZMod 29) := by
  obtain ⟨k, S, hk, ht, hc⟩ := h
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  rw [hn] at hk h9 h29
  have : NeZero n := ⟨by omega⟩
  choose e he using fun i => (ht i).coord (n := n) (by omega) hn
  obtain ⟨F, hF, cF⟩ := full29 (n := n) ⟨2 * (k + 1), by omega⟩ h9 h29
  obtain ⟨H, hH, cH⟩ := hollow29 (n := n) (by omega)
  let E : Fin (k + 1) → ZMod n × ZMod 29 ≃ V × ZMod 29 := fun i => (e i).prodCongr (Equiv.refl _)
  let I := (ZMod 29 ⊕ (ZMod 3 ⊕ Fin 4)) ⊕ (Fin k × ZMod 29)
  let T : I → Perm (V × ZMod 29) := Sum.elim (fun a => (E 0).permCongr (F a))
    (fun p => (E p.1.succ).permCongr (H p.2))
  have hI : Fintype.card I = 36 + k * 29 := by simp [I]
  have key : ∀ i (u v : V) (y y' : ZMod 29), (S i u = v ∨ S i (S i u) = v) →
      ∃ a, Near (T a) (u, y) (v, y') := by
    intro i u v y y' h
    have hv : v = e i ((e i).symm u + 1) ∨ v = e i ((e i).symm u + 2) := by
      rcases h with h | h
      · left; rw [he, Equiv.apply_symm_apply, h]
      · right
        rw [show (e i).symm u + 2 = (e i).symm u + 1 + 1 from by ring, he, he,
          Equiv.apply_symm_apply, h]
    induction i using Fin.cases with
    | zero =>
      obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := cF ((e 0).symm u) y y'
      rcases hv with hv | hv
      · exact ⟨Sum.inl a, Near.conj (E 0) (by simpa [E, hv] using ha)⟩
      · exact ⟨Sum.inl b, Near.conj (E 0) (by simpa [E, hv] using hb)⟩
    | succ i =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := cH ((e i.succ).symm u) y y'
      rcases hv with hv | hv
      · exact ⟨Sum.inr (i, a), Near.conj (E i.succ) (by simpa [E, hv] using ha)⟩
      · exact ⟨Sum.inr (i, b), Near.conj (E i.succ) (by simpa [E, hv] using hb)⟩
  have cov : ∀ u v : V × ZMod 29, u ≠ v → ∃ a, Near (T a) u v := by
    rintro ⟨u, y⟩ ⟨v, y'⟩ huv
    by_cases h : u = v
    · subst h
      obtain ⟨a, ha⟩ := (cF ((e 0).symm u) y y').1 (fun hy => huv (by rw [hy]))
      exact ⟨Sum.inl a, Near.conj (E 0) (by simpa [E] using ha)⟩
    · obtain ⟨i, hi⟩ := hc u v h
      rcases hi with hi | hi | hi | hi
      · exact key i u v y y' (Or.inl hi)
      · exact key i u v y y' (Or.inr hi)
      · obtain ⟨a, ha⟩ := key i v u y' y (Or.inl hi); exact ⟨a, ha.symm⟩
      · obtain ⟨a, ha⟩ := key i v u y' y (Or.inr hi); exact ⟨a, ha.symm⟩
  have tr : ∀ a, Trans (T a) := by
    rintro (a | p)
    · exact (hF a).conj _
    · exact (hH p.2).conj _
  let q := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => T (q i), ?_, fun i => tr _, fun u v huv => ?_⟩
  · rw [hI, Fintype.card_prod, hn, ZMod.card]; omega
  · obtain ⟨a, ha⟩ := cov u v huv
    exact ⟨q.symm a, by simpa using ha⟩

/-- **Theorem.** If `K_n` splits into squares of Hamilton cycles, `n ≥ 9` and 29 does not divide `n`,
so does `K_{29n}`. -/
theorem sqDec_mul29 {n : ℕ} (h9 : 9 ≤ n) (h29 : ¬ 29 ∣ n) (h : SqDec n) : SqDec (29 * n) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (29 * n) := ⟨by omega⟩
  refine Dec.sqDec (V := ZMod n × ZMod 29) (by omega) (by simp [ZMod.card, mul_comm]) ?_
  exact (h.dec (by omega)).mul29 (by rw [ZMod.card]; exact h9) (by rw [ZMod.card]; exact h29)

/-- With the step by 13: `29 · 13^r · n` for every `r`. -/
theorem sqDec_mul29_mul13_pow {n : ℕ} (h9 : 9 ≤ n) (h29 : ¬ 29 ∣ n) (h : SqDec n) (r : ℕ) :
    SqDec (29 * (13 ^ r * n)) := by
  refine sqDec_mul29 (h9.trans (Nat.le_mul_of_pos_left _ (by positivity))) ?_
    (sqDec_mul13_pow h9 h r)
  intro hd
  exact h29 ((Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_right r (by norm_num))).1 hd)

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_mul29
open HamiltonSquares in
#print axioms sqDec_mul29_mul13_pow
