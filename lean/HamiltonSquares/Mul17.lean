import HamiltonSquares.Main

open Equiv Finset

namespace HamiltonSquares

/-! # From `K_n` to `K_{17 n}` when 17 does not divide `n`

Same plan as the step by 13: every point becomes a column of 17 points. One square of the small
decomposition becomes 21 squares (17 translates of one thread that advances one column every 17 steps,
one straight square of slope 1 and three straight squares whose slope runs on the triangle 0, 4, 13);
every other square becomes 17 squares on independent sets. -/

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-! ### Skew products with fibre `ZMod 17` -/

def skew17 {n : ℕ} (f : ZMod n → ZMod 17) : Perm (ZMod n × ZMod 17) where
  toFun p := (p.1 + 1, p.2 + f p.1)
  invFun p := (p.1 - 1, p.2 - f (p.1 - 1))
  left_inv p := by simp
  right_inv p := by simp

theorem skew17_pow {n : ℕ} (f : ZMod n → ZMod 17) (j : ℕ) (c : ZMod n) (y : ZMod 17) :
    ((skew17 f) ^ j) (c, y) = (c + j, y + ∑ i ∈ range j, f (c + i)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, sum_range_succ]
    simp only [skew17, Equiv.coe_fn_mk, Prod.mk.injEq]
    constructor
    · push_cast; ring
    · ring

theorem sum_zmod17 {n : ℕ} [NeZero n] (g : ZMod n → ZMod 17) :
    ∑ i ∈ range n, g (i : ZMod n) = ∑ x, g x := by
  refine sum_nbij' (fun i => (i : ZMod n)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro x _; simpa using ZMod.val_lt x
  · intro i hi; exact ZMod.val_cast_of_lt (by simpa using hi)
  · intro x _; simp
  · intros; rfl

theorem skew17_trans {n : ℕ} [NeZero n] (f : ZMod n → ZMod 17) (hf : ∑ x, f x ≠ 0) :
    Trans (skew17 f) := by
  have hn : ∀ c y, ((skew17 f) ^ n) (c, y) = (c, y + ∑ x, f x) := by
    intro c y
    have h := Equiv.sum_comp (Equiv.addLeft c) f
    simp only [Equiv.coe_addLeft] at h
    rw [skew17_pow, sum_zmod17 (fun i => f (c + i)), h]; simp
  have hq : ∀ q c y, ((skew17 f) ^ (n * q)) (c, y) = (c, y + q * ∑ x, f x) := by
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
  have h0 : ((skew17 f) ^ j0) (c, y) = (c', y1) := by
    rw [skew17_pow]; simp [j0, y1]
  rw [pow_add, Perm.mul_apply, h0, hq]
  simp only [Prod.mk.injEq, true_and]
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hf]; ring

/-! ### The thread: 17 translates of one periodic path -/

def nxt17 : ZMod 17 → ZMod 17 :=
  (![6, 9, 14, 13, 16, 10, 15, 8, 2, 11, 3, 12, 0, 4, 5, 7, 1] : Fin 17 → Fin 17)
def prv17 : ZMod 17 → ZMod 17 :=
  (![12, 16, 8, 10, 13, 14, 0, 15, 7, 1, 5, 9, 11, 3, 2, 6, 4] : Fin 17 → Fin 17)
def stp17 : ZMod 17 → ℤ := (![1, 0, -2, 0, 1, -2, 1, -1, 0, -1, 2, 2, 0, -2, 2, -1, 1] : Fin 17 → ℤ)

theorem prv_nxt17 : ∀ y, prv17 (nxt17 y) = y := by decide
theorem nxt_prv17 : ∀ y, nxt17 (prv17 y) = y := by decide

def thread17 {n : ℕ} (a : ZMod 17) : Perm (ZMod n × ZMod 17) where
  toFun p := (p.1 + stp17 (p.2 - a), nxt17 (p.2 - a) + a)
  invFun p := (p.1 - stp17 (prv17 (p.2 - a)), prv17 (p.2 - a) + a)
  left_inv p := by simp [prv_nxt17]
  right_inv p := by simp [nxt_prv17]

def far17 : ℕ → ZMod 17 → ℤ × ZMod 17
  | 0, y => (0, y)
  | j + 1, y => ((far17 j y).1 + stp17 (far17 j y).2, nxt17 (far17 j y).2)

theorem thread17_pow {n : ℕ} (a : ZMod 17) (j : ℕ) (c : ZMod n) (y : ZMod 17) :
    ((thread17 a) ^ j) (c, y) = (c + (far17 j (y - a)).1, (far17 j (y - a)).2 + a) := by
  induction j with
  | zero => simp [far17]
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp only [thread17, Equiv.coe_fn_mk, far17, add_sub_cancel_right, Prod.mk.injEq, and_true]
    push_cast; ring

theorem far17_period : ∀ y, far17 17 y = (1, y) := by decide
theorem far17_reach : ∀ y y' : ZMod 17, ∃ j : Fin 17, (far17 j y).2 = y' := by decide

theorem thread17_trans {n : ℕ} [NeZero n] (a : ZMod 17) : Trans (thread17 (n := n) a) := by
  have h17 : ∀ c y, ((thread17 (n := n) a) ^ 17) (c, y) = (c + 1, y) := by
    intro c y; rw [thread17_pow, far17_period]; simp
  have hq : ∀ (q : ℕ) c y, ((thread17 (n := n) a) ^ (17 * q)) (c, y) = (c + q, y) := by
    intro q
    induction q with
    | zero => intros; simp
    | succ q ih =>
      intro c y
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, h17, ih]
      simp only [Prod.mk.injEq, and_true]; push_cast; ring
  rintro ⟨c, y⟩ ⟨c', y'⟩
  obtain ⟨j, hj⟩ := far17_reach (y - a) (y' - a)
  let c1 : ZMod n := c + (far17 j (y - a)).1
  have h0 : ((thread17 (n := n) a) ^ (j : ℕ)) (c, y) = (c1, y') := by
    rw [thread17_pow, hj]; simp [c1]
  refine ⟨17 * (c' - c1).val + j, ?_⟩
  rw [pow_add, Perm.mul_apply, h0, hq]
  simp only [Prod.mk.injEq, and_true]
  rw [ZMod.natCast_zmod_val]; ring

def Joins17 (a : ZMod 17) (e : ℤ) (y y' : ZMod 17) : Prop :=
  far17 1 (y - a) = (e, y' - a) ∨ far17 2 (y - a) = (e, y' - a) ∨
  far17 1 (y' - a) = (-e, y - a) ∨ far17 2 (y' - a) = (-e, y - a)

instance (a e y y') : Decidable (Joins17 a e y y') := by unfold Joins17; infer_instance

theorem Joins17.near {n : ℕ} {a e y y'} (h : Joins17 a e y y') (c : ZMod n) :
    Near (thread17 a) (c, y) (c + e, y') := by
  have p1 : ∀ u, (thread17 (n := n) a) u = ((thread17 a) ^ 1) u := by simp
  have p2 : ∀ u, (thread17 (n := n) a) ((thread17 a) u) = ((thread17 a) ^ 2) u := by
    simp [pow_two]
  unfold Near
  simp only [p2]
  rw [p1 (c, y), p1 (c + e, y')]
  simp only [thread17_pow]
  rcases h with h | h | h | h <;> simp [h]

set_option maxRecDepth 100000 in
theorem joins17_zero : ∀ y y' : ZMod 17, y ≠ y' → ∃ a, Joins17 a 0 y y' := by decide +kernel
set_option maxRecDepth 100000 in
theorem joins17_one : ∀ y y' : ZMod 17, y' - y = 0 ∨ y' - y = 1 ∨ y' - y = 4 ∨ y' - y = 13 ∨
    ∃ a, Joins17 a 1 y y' := by decide +kernel
set_option maxRecDepth 100000 in
theorem joins17_two : ∀ y y' : ZMod 17, y' - y = 0 ∨ y' - y = 2 ∨ y' - y = 4 ∨ y' - y = 13 ∨
    ∃ a, Joins17 a 2 y y' := by decide +kernel

/-! ### Four straight squares -/

def slope17 : ZMod 3 → ZMod 17 := (![0, 4, 13] : Fin 3 → Fin 17)

theorem sum_walk17 (h j : ℕ) (G : ZMod 3 → ZMod 17) (q : ℕ) (hq : q ≤ h) :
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

theorem choose_j17 : ∀ h : ZMod 17, 2 * h + 1 ≠ 0 → ∃ j : Fin 4, 1 ≤ j.val ∧
    ∀ i : ZMod 3, h * slope17 (0 + i) + (j.val : ZMod 17) * slope17 (2 + i) +
      (h - (j.val : ZMod 17)) * slope17 (1 + i) + slope17 (2 + i) ≠ 0 := by decide +kernel

theorem slope17_one : ∀ (a : ZMod 3) (s : ZMod 17), s = 0 ∨ s = 4 ∨ s = 13 →
    ∃ i, slope17 (a + i) = s := by decide
theorem slope17_two : ∀ (a b : ZMod 3) (s : ZMod 17), a ≠ b → s = 0 ∨ s = 4 ∨ s = 13 →
    ∃ i, slope17 (a + i) + slope17 (b + i) = s := by decide

/-- `C_n²` with every vertex replaced by `K_17`: 21 squares of Hamilton cycles cover it. -/
theorem full17 {n : ℕ} [NeZero n] (hn : Odd n) (h9 : 9 ≤ n) (h17 : ¬ 17 ∣ n) :
    ∃ S : ZMod 17 ⊕ Option (ZMod 3) → Perm (ZMod n × ZMod 17), (∀ i, Trans (S i)) ∧
      ∀ (c : ZMod n) (y y' : ZMod 17), (y ≠ y' → ∃ i, Near (S i) (c, y) (c, y')) ∧
        (∃ i, Near (S i) (c, y) (c + 1, y')) ∧ ∃ i, Near (S i) (c, y) (c + 2, y') := by
  obtain ⟨h, rfl⟩ := hn
  have hh : 2 * (h : ZMod 17) + 1 ≠ 0 := by
    intro e
    apply h17
    have : (((2 * h + 1 : ℕ)) : ZMod 17) = 0 := by push_cast; exact e
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  obtain ⟨⟨j, hj4⟩, hj1, hj⟩ := choose_j17 h hh
  simp only at hj1 hj
  let f : ZMod 3 → ZMod (2 * h + 1) → ZMod 17 := fun i c => slope17 (walk h j c.val + i)
  let one : ZMod (2 * h + 1) → ZMod 17 := fun _ => 1
  have hstep : ∀ c : ZMod (2 * h + 1), walk h j c.val ≠ walk h j (c + 1).val := by
    intro c
    have h1 := ZMod.val_lt c
    rw [val_succ (by omega)]
    unfold walk
    split_ifs <;> first | decide | (exfalso; omega)
  have hsum : ∀ i, ∑ x, f i x ≠ 0 := by
    intro i
    rw [← sum_zmod17 (f i)]
    have e1 : ∑ x ∈ range (2 * h + 1), f i (x : ZMod (2 * h + 1)) =
        ∑ x ∈ range (2 * h + 1), slope17 (walk h j x + i) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [f]; rw [ZMod.val_cast_of_lt (by simpa using hx)]
    have w : walk h j (2 * h) = 2 := by simp [walk]
    rw [e1, sum_range_succ, sum_walk17 h j (fun a => slope17 (a + i)) h le_rfl, w,
      show min h j = j from by omega, Nat.cast_sub (by omega)]
    exact hj i
  have hone : ∑ x, one x ≠ 0 := by
    simp only [one, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    push_cast; exact hh
  refine ⟨Sum.elim (fun a => thread17 a) (fun o => Option.elim o (skew17 one) fun i => skew17 (f i)),
    ?_, ?_⟩
  · rintro (a | _ | i)
    · exact thread17_trans a
    · exact skew17_trans _ hone
    · exact skew17_trans _ (hsum i)
  · intro c y y'
    refine ⟨fun hy => ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := joins17_zero y y' hy
      exact ⟨Sum.inl a, by simpa using ha.near c⟩
    · by_cases h1 : y' - y = 1
      · refine ⟨Sum.inr none, Or.inl ?_⟩
        simp only [skew17, Sum.elim_inr, Option.elim, Equiv.coe_fn_mk, Prod.mk.injEq, one, true_and]
        rw [← h1]; ring
      by_cases hs : y' - y = 0 ∨ y' - y = 4 ∨ y' - y = 13
      · obtain ⟨i, hi⟩ := slope17_one (walk h j c.val) _ hs
        refine ⟨Sum.inr (some i), Or.inl ?_⟩
        simp only [skew17, Sum.elim_inr, Option.elim, Equiv.coe_fn_mk, Prod.mk.injEq, f, true_and]
        rw [hi]; ring
      · obtain ⟨a, ha⟩ : ∃ a, Joins17 a 1 y y' := by have := joins17_one y y'; tauto
        exact ⟨Sum.inl a, by simpa using ha.near c⟩
    · by_cases h2 : y' - y = 2
      · refine ⟨Sum.inr none, Or.inr (Or.inl ?_)⟩
        simp only [skew17, Sum.elim_inr, Option.elim, Equiv.coe_fn_mk, Prod.mk.injEq, one]
        constructor
        · ring
        · rw [← sub_eq_iff_eq_add'.1 h2 |>.symm]; ring
      by_cases hs : y' - y = 0 ∨ y' - y = 4 ∨ y' - y = 13
      · obtain ⟨i, hi⟩ := slope17_two _ _ _ (hstep c) hs
        refine ⟨Sum.inr (some i), Or.inr (Or.inl ?_)⟩
        simp only [skew17, Sum.elim_inr, Option.elim, Equiv.coe_fn_mk, f, Prod.mk.injEq]
        constructor
        · ring
        · rw [add_assoc, hi]; ring
      · obtain ⟨a, ha⟩ : ∃ a, Joins17 a 2 y y' := by have := joins17_two y y'; tauto
        exact ⟨Sum.inl a, by simpa using ha.near c⟩

/-! ### Independent sets instead of `K_17` -/

def lab17 (s j : ZMod 17) : Perm (ZMod 17) where
  toFun k := if s = 0 then k else j + s * k
  invFun y := if s = 0 then y else (y - j) / s
  left_inv k := by by_cases h : s = 0 <;> simp [h]
  right_inv y := by
    by_cases h : s = 0
    · simp [h]
    · simp only [h, if_false]; field_simp; ring

theorem lab17_solve {s s' : ZMod 17} (h : s ≠ s') (u y y' : ZMod 17) :
    ∃ j k, lab17 s j k = y ∧ lab17 s' j (k + u) = y' := by
  by_cases h0 : s = 0
  · subst h0
    have h1 : s' ≠ 0 := fun e => h e.symm
    exact ⟨y' - s' * (y + u), y, by simp [lab17], by simp [lab17, h1]⟩
  · by_cases h1 : s' = 0
    · subst h1
      exact ⟨y - s * (y' - u), y' - u, by simp [lab17, h0], by simp [lab17]⟩
    · have h2 : s - s' ≠ 0 := sub_ne_zero.2 h
      refine ⟨y - s * ((y - y' + s' * u) / (s - s')), (y - y' + s' * u) / (s - s'), ?_, ?_⟩
      · simp [lab17, h0]
      · simp only [lab17, h1, Equiv.coe_fn_mk, if_false]; field_simp; ring

/-- `C_n²` with every vertex replaced by 17 independent ones: 17 squares of Hamilton cycles. -/
theorem hollow17 {n : ℕ} [NeZero n] (h5 : 5 ≤ n) :
    ∃ S : ZMod 17 → Perm (ZMod n × ZMod 17), (∀ i, Trans (S i)) ∧
      ∀ (c : ZMod n) (y y' : ZMod 17),
        (∃ i, Near (S i) (c, y) (c + 1, y')) ∧ ∃ i, Near (S i) (c, y) (c + 2, y') := by
  let s : ZMod n → ZMod 17 := fun c => (col n c.val : ZMod 17)
  let g : ZMod n → ZMod 17 := fun c => if c + 1 = 0 then 1 else 0
  have cast5 : ∀ a b : Fin 5, a ≠ b → ((a.val : ℕ) : ZMod 17) ≠ ((b.val : ℕ) : ZMod 17) := by decide
  have cne : ∀ a b, col n a ≠ col n b → (col n a : ZMod 17) ≠ (col n b : ZMod 17) := by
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
  let E : ZMod 17 → ZMod n × ZMod 17 ≃ ZMod n × ZMod 17 := fun j =>
    { toFun := fun p => (p.1, lab17 (s p.1) j p.2)
      invFun := fun p => (p.1, (lab17 (s p.1) j).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun j => (E j).permCongr (skew17 g), fun j => (skew17_trans g hg).conj _, ?_⟩
  intro c y y'
  constructor
  · obtain ⟨j, k, hk, hk'⟩ := lab17_solve (h1 c) (g c) y y'
    refine ⟨j, Near.conj _ (Or.inl ?_)⟩
    have e1 : (E j).symm (c, y) = (c, k) := by rw [Equiv.symm_apply_eq]; simp [E, hk]
    have e2 : (E j).symm (c + 1, y') = (c + 1, k + g c) := by
      rw [Equiv.symm_apply_eq]; simp [E, hk']
    rw [e1, e2]; simp [skew17]
  · obtain ⟨j, k, hk, hk'⟩ := lab17_solve (h2 c) (g c + g (c + 1)) y y'
    refine ⟨j, Near.conj _ (Or.inr (Or.inl ?_))⟩
    have e1 : (E j).symm (c, y) = (c, k) := by rw [Equiv.symm_apply_eq]; simp [E, hk]
    have e2 : (E j).symm (c + 2, y') = (c + 1 + 1, k + (g c + g (c + 1))) := by
      rw [Equiv.symm_apply_eq, show c + 2 = c + 1 + 1 from by ring]; simp [E, hk']
    rw [e1, e2]; simp [skew17, add_assoc]

/-! ### The step -/

theorem Dec.mul17 {V : Type*} [Fintype V] (h : Dec V) (h9 : 9 ≤ Fintype.card V)
    (h17 : ¬ 17 ∣ Fintype.card V) : Dec (V × ZMod 17) := by
  obtain ⟨k, S, hk, ht, hc⟩ := h
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  rw [hn] at hk h9 h17
  have : NeZero n := ⟨by omega⟩
  choose e he using fun i => (ht i).coord (n := n) (by omega) hn
  obtain ⟨F, hF, cF⟩ := full17 (n := n) ⟨2 * (k + 1), by omega⟩ h9 h17
  obtain ⟨H, hH, cH⟩ := hollow17 (n := n) (by omega)
  let E : Fin (k + 1) → ZMod n × ZMod 17 ≃ V × ZMod 17 := fun i => (e i).prodCongr (Equiv.refl _)
  let I := (ZMod 17 ⊕ Option (ZMod 3)) ⊕ (Fin k × ZMod 17)
  let T : I → Perm (V × ZMod 17) := Sum.elim (fun a => (E 0).permCongr (F a))
    (fun p => (E p.1.succ).permCongr (H p.2))
  have hI : Fintype.card I = 21 + k * 17 := by simp [I]
  have key : ∀ i (u v : V) (y y' : ZMod 17), (S i u = v ∨ S i (S i u) = v) →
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
  have cov : ∀ u v : V × ZMod 17, u ≠ v → ∃ a, Near (T a) u v := by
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

/-- **Theorem.** If `K_n` splits into squares of Hamilton cycles, `n ≥ 9` and 17 does not divide `n`,
so does `K_{17n}`. -/
theorem sqDec_mul17 {n : ℕ} (h9 : 9 ≤ n) (h17 : ¬ 17 ∣ n) (h : SqDec n) : SqDec (17 * n) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (17 * n) := ⟨by omega⟩
  refine Dec.sqDec (V := ZMod n × ZMod 17) (by omega) (by simp [ZMod.card, mul_comm]) ?_
  exact (h.dec (by omega)).mul17 (by rw [ZMod.card]; exact h9) (by rw [ZMod.card]; exact h17)

/-- With the step by 13: `17 · 13^r · n` for every `r`. -/
theorem sqDec_mul17_mul13_pow {n : ℕ} (h9 : 9 ≤ n) (h17 : ¬ 17 ∣ n) (h : SqDec n) (r : ℕ) :
    SqDec (17 * (13 ^ r * n)) := by
  refine sqDec_mul17 (h9.trans (Nat.le_mul_of_pos_left _ (by positivity))) ?_
    (sqDec_mul13_pow h9 h r)
  intro hd
  exact h17 ((Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_right r (by norm_num))).1 hd)

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_mul17
open HamiltonSquares in
#print axioms sqDec_mul17_mul13_pow
