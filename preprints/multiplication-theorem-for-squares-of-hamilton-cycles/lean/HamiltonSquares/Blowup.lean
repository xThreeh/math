import HamiltonSquares.Basic

open Equiv Finset

namespace HamiltonSquares

/-! ### The thread: 13 translates of one periodic path -/

/-- next fibre, previous fibre and column step, read from the fibre -/
def nxt : ZMod 13 → ZMod 13 := (![5, 3, 9, 8, 2, 10, 12, 1, 6, 0, 11, 7, 4] : Fin 13 → Fin 13)
def prv : ZMod 13 → ZMod 13 := (![9, 7, 4, 1, 12, 0, 8, 11, 3, 2, 5, 10, 6] : Fin 13 → Fin 13)
def stp : ZMod 13 → ℤ := (![-2, 0, 0, 1, -1, 2, -2, -1, 1, 2, 0, 2, 0] : Fin 13 → ℤ)

theorem prv_nxt : ∀ y, prv (nxt y) = y := by decide
theorem nxt_prv : ∀ y, nxt (prv y) = y := by decide

def thread {n : ℕ} (a : ZMod 13) : Perm (ZMod n × ZMod 13) where
  toFun p := (p.1 + stp (p.2 - a), nxt (p.2 - a) + a)
  invFun p := (p.1 - stp (prv (p.2 - a)), prv (p.2 - a) + a)
  left_inv p := by simp [prv_nxt]
  right_inv p := by simp [nxt_prv]

/-- total column step and fibre after `j` steps -/
def far : ℕ → ZMod 13 → ℤ × ZMod 13
  | 0, y => (0, y)
  | j + 1, y => ((far j y).1 + stp (far j y).2, nxt (far j y).2)

theorem thread_pow {n : ℕ} (a : ZMod 13) (j : ℕ) (c : ZMod n) (y : ZMod 13) :
    ((thread a) ^ j) (c, y) = (c + (far j (y - a)).1, (far j (y - a)).2 + a) := by
  induction j with
  | zero => simp [far]
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp only [thread, Equiv.coe_fn_mk, far, add_sub_cancel_right, Prod.mk.injEq, and_true]
    push_cast; ring

theorem far_period : ∀ y, far 13 y = (2, y) := by decide
theorem far_reach : ∀ y y' : ZMod 13, ∃ j : Fin 13, (far j y).2 = y' := by decide

theorem thread_trans {n : ℕ} [NeZero n] (hn : Odd n) (a : ZMod 13) :
    Trans (thread (n := n) a) := by
  have h13 : ∀ c y, ((thread (n := n) a) ^ 13) (c, y) = (c + 2, y) := by
    intro c y; rw [thread_pow, far_period]; simp
  have hq : ∀ (q : ℕ) c y, ((thread (n := n) a) ^ (13 * q)) (c, y) = (c + 2 * q, y) := by
    intro q
    induction q with
    | zero => intros; simp
    | succ q ih =>
      intro c y
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, h13, ih]
      simp only [Prod.mk.injEq, and_true]; push_cast; ring
  obtain ⟨m, hm⟩ := hn
  have h2 : (2 : ZMod n) * (m + 1 : ℕ) = 1 := by
    have h := ZMod.natCast_self n
    have h' : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by rw [← hm]; exact h
    push_cast at h' ⊢
    linear_combination h'
  rintro ⟨c, y⟩ ⟨c', y'⟩
  obtain ⟨j, hj⟩ := far_reach (y - a) (y' - a)
  let c1 : ZMod n := c + (far j (y - a)).1
  have h0 : ((thread (n := n) a) ^ (j : ℕ)) (c, y) = (c1, y') := by
    rw [thread_pow, hj]; simp [c1]
  refine ⟨13 * (((m + 1 : ℕ) : ZMod n) * (c' - c1)).val + j, ?_⟩
  rw [pow_add, Perm.mul_apply, h0, hq]
  simp only [Prod.mk.injEq, and_true]
  rw [ZMod.natCast_zmod_val, ← mul_assoc, h2]; ring

/-- what one thread joins, read from the fibres: column step `e` -/
def Joins (a : ZMod 13) (e : ℤ) (y y' : ZMod 13) : Prop :=
  far 1 (y - a) = (e, y' - a) ∨ far 2 (y - a) = (e, y' - a) ∨
  far 1 (y' - a) = (-e, y - a) ∨ far 2 (y' - a) = (-e, y - a)

instance (a e y y') : Decidable (Joins a e y y') := by unfold Joins; infer_instance

theorem Joins.near {n : ℕ} {a e y y'} (h : Joins a e y y') (c : ZMod n) :
    Near (thread a) (c, y) (c + e, y') := by
  have p1 : ∀ u, (thread (n := n) a) u = ((thread a) ^ 1) u := by simp
  have p2 : ∀ u, (thread (n := n) a) ((thread a) u) = ((thread a) ^ 2) u := by simp [pow_two]
  unfold Near
  simp only [p2]
  rw [p1 (c, y), p1 (c + e, y')]
  simp only [thread_pow]
  rcases h with h | h | h | h <;> simp [h]

set_option maxRecDepth 100000 in
theorem joins_zero : ∀ y y' : ZMod 13, y ≠ y' → ∃ a, Joins a 0 y y' := by decide +kernel
theorem joins_one : ∀ y y' : ZMod 13, y' - y = 0 ∨ y' - y = 1 ∨ y' - y = -1 ∨
    ∃ a, Joins a 1 y y' := by decide +kernel
theorem joins_two : ∀ y y' : ZMod 13, y' - y = 0 ∨ y' - y = 1 ∨ y' - y = -1 ∨
    ∃ a, Joins a 2 y y' := by decide +kernel

/-! ### Three more squares that change slope at every column -/

def slope : ZMod 3 → ZMod 13 := (![0, 1, 12] : Fin 3 → Fin 13)

/-- the closed walk on the triangle: 0 on even places, then `j` twos, then ones, and a last two -/
def walk (h j x : ℕ) : ZMod 3 :=
  if x = 2 * h then 2 else if x % 2 = 0 then 0 else if x < 2 * j then 2 else 1

theorem sum_walk (h j : ℕ) (G : ZMod 3 → ZMod 13) (q : ℕ) (hq : q ≤ h) :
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

theorem choose_j : ∀ h : ZMod 13, ∃ j : Fin 4, 1 ≤ j.val ∧
    ∀ i : ZMod 3, h * slope (0 + i) + (j.val : ZMod 13) * slope (2 + i) +
      (h - (j.val : ZMod 13)) * slope (1 + i) + slope (2 + i) ≠ 0 := by decide +kernel

theorem slope_one : ∀ (a : ZMod 3) (s : ZMod 13), s = 0 ∨ s = 1 ∨ s = -1 →
    ∃ i, slope (a + i) = s := by decide
theorem slope_two : ∀ (a b : ZMod 3) (s : ZMod 13), a ≠ b → s = 0 ∨ s = 1 ∨ s = -1 →
    ∃ i, slope (a + i) + slope (b + i) = s := by decide

/-- `C_n²` with every vertex replaced by `K_13`: 16 squares of Hamilton cycles cover it. -/
theorem full {n : ℕ} [NeZero n] (hn : Odd n) (h9 : 9 ≤ n) :
    ∃ S : ZMod 13 ⊕ ZMod 3 → Perm (ZMod n × ZMod 13), (∀ i, Trans (S i)) ∧
      ∀ (c : ZMod n) (y y' : ZMod 13), (y ≠ y' → ∃ i, Near (S i) (c, y) (c, y')) ∧
        (∃ i, Near (S i) (c, y) (c + 1, y')) ∧ ∃ i, Near (S i) (c, y) (c + 2, y') := by
  obtain ⟨h, rfl⟩ := hn
  obtain ⟨⟨j, hj4⟩, hj1, hj⟩ := choose_j h
  simp only at hj1 hj
  let f : ZMod 3 → ZMod (2 * h + 1) → ZMod 13 := fun i c => slope (walk h j c.val + i)
  have hstep : ∀ c : ZMod (2 * h + 1), walk h j c.val ≠ walk h j (c + 1).val := by
    intro c
    have h1 := ZMod.val_lt c
    rw [val_succ (by omega)]
    unfold walk
    split_ifs <;> first | decide | (exfalso; omega)
  have hsum : ∀ i, ∑ x, f i x ≠ 0 := by
    intro i
    rw [← sum_zmod (f i)]
    have e1 : ∑ x ∈ range (2 * h + 1), f i (x : ZMod (2 * h + 1)) =
        ∑ x ∈ range (2 * h + 1), slope (walk h j x + i) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [f]; rw [ZMod.val_cast_of_lt (by simpa using hx)]
    have w : walk h j (2 * h) = 2 := by simp [walk]
    rw [e1, sum_range_succ, sum_walk h j (fun a => slope (a + i)) h le_rfl, w,
      show min h j = j from by omega, Nat.cast_sub (by omega)]
    exact hj i
  refine ⟨Sum.elim (fun a => thread a) (fun i => skew (f i)), ?_, ?_⟩
  · rintro (a | i)
    · exact thread_trans ⟨h, rfl⟩ a
    · exact skew_trans _ (hsum i)
  · intro c y y'
    refine ⟨fun hy => ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := joins_zero y y' hy
      exact ⟨Sum.inl a, by simpa using ha.near c⟩
    · by_cases hs : y' - y = 0 ∨ y' - y = 1 ∨ y' - y = -1
      · obtain ⟨i, hi⟩ := slope_one (walk h j c.val) _ hs
        refine ⟨Sum.inr i, Or.inl ?_⟩
        simp [skew, f, hi]
      · obtain ⟨a, ha⟩ : ∃ a, Joins a 1 y y' := by have := joins_one y y'; tauto
        exact ⟨Sum.inl a, by simpa using ha.near c⟩
    · by_cases hs : y' - y = 0 ∨ y' - y = 1 ∨ y' - y = -1
      · obtain ⟨i, hi⟩ := slope_two _ _ _ (hstep c) hs
        refine ⟨Sum.inr i, Or.inr (Or.inl ?_)⟩
        simp only [skew, Sum.elim_inr, Equiv.coe_fn_mk, f, Prod.mk.injEq]
        constructor
        · ring
        · rw [add_assoc, hi]; ring
      · obtain ⟨a, ha⟩ : ∃ a, Joins a 2 y y' := by have := joins_two y y'; tauto
        exact ⟨Sum.inl a, by simpa using ha.near c⟩

/-! ### Independent sets instead of `K_13` -/

/-- colours 0..4 of the columns, different at distance 1 and 2 around the cycle -/
def col (n x : ℕ) : ℕ :=
  if x + 1 = n ∧ n % 3 = 1 then 3 else if x + 1 = n ∧ n % 3 = 2 then 4
  else if x + 2 = n ∧ n % 3 = 2 then 3 else x % 3

theorem col_lt (n x : ℕ) : col n x < 5 := by unfold col; split_ifs <;> omega

/-- slope `s`: turn `k` of cycle `j` is at fibre `j + s k`; colour 0 means fibre `k` -/
def lab (s j : ZMod 13) : Perm (ZMod 13) where
  toFun k := if s = 0 then k else j + s * k
  invFun y := if s = 0 then y else (y - j) / s
  left_inv k := by by_cases h : s = 0 <;> simp [h]
  right_inv y := by
    by_cases h : s = 0
    · simp [h]
    · simp only [h, if_false]; field_simp; ring

theorem lab_solve {s s' : ZMod 13} (h : s ≠ s') (u y y' : ZMod 13) :
    ∃ j k, lab s j k = y ∧ lab s' j (k + u) = y' := by
  by_cases h0 : s = 0
  · subst h0
    have h1 : s' ≠ 0 := fun e => h e.symm
    exact ⟨y' - s' * (y + u), y, by simp [lab], by simp [lab, h1]⟩
  · by_cases h1 : s' = 0
    · subst h1
      exact ⟨y - s * (y' - u), y' - u, by simp [lab, h0], by simp [lab]⟩
    · have h2 : s - s' ≠ 0 := sub_ne_zero.2 h
      refine ⟨y - s * ((y - y' + s' * u) / (s - s')), (y - y' + s' * u) / (s - s'), ?_, ?_⟩
      · simp [lab, h0]
      · simp only [lab, h1, Equiv.coe_fn_mk, if_false]; field_simp; ring

/-- `C_n²` with every vertex replaced by 13 independent ones: 13 squares of Hamilton cycles. -/
theorem hollow {n : ℕ} [NeZero n] (h5 : 5 ≤ n) :
    ∃ S : ZMod 13 → Perm (ZMod n × ZMod 13), (∀ i, Trans (S i)) ∧
      ∀ (c : ZMod n) (y y' : ZMod 13),
        (∃ i, Near (S i) (c, y) (c + 1, y')) ∧ ∃ i, Near (S i) (c, y) (c + 2, y') := by
  let s : ZMod n → ZMod 13 := fun c => (col n c.val : ZMod 13)
  let g : ZMod n → ZMod 13 := fun c => if c + 1 = 0 then 1 else 0
  have cast5 : ∀ a b : Fin 5, a ≠ b → ((a.val : ℕ) : ZMod 13) ≠ ((b.val : ℕ) : ZMod 13) := by decide
  have cne : ∀ a b, col n a ≠ col n b → (col n a : ZMod 13) ≠ (col n b : ZMod 13) := by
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
  let E : ZMod 13 → ZMod n × ZMod 13 ≃ ZMod n × ZMod 13 := fun j =>
    { toFun := fun p => (p.1, lab (s p.1) j p.2)
      invFun := fun p => (p.1, (lab (s p.1) j).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun j => (E j).permCongr (skew g), fun j => (skew_trans g hg).conj _, ?_⟩
  intro c y y'
  constructor
  · obtain ⟨j, k, hk, hk'⟩ := lab_solve (h1 c) (g c) y y'
    refine ⟨j, Near.conj _ (Or.inl ?_)⟩
    have e1 : (E j).symm (c, y) = (c, k) := by rw [Equiv.symm_apply_eq]; simp [E, hk]
    have e2 : (E j).symm (c + 1, y') = (c + 1, k + g c) := by
      rw [Equiv.symm_apply_eq]; simp [E, hk']
    rw [e1, e2]; simp [skew]
  · obtain ⟨j, k, hk, hk'⟩ := lab_solve (h2 c) (g c + g (c + 1)) y y'
    refine ⟨j, Near.conj _ (Or.inr (Or.inl ?_))⟩
    have e1 : (E j).symm (c, y) = (c, k) := by rw [Equiv.symm_apply_eq]; simp [E, hk]
    have e2 : (E j).symm (c + 2, y') = (c + 1 + 1, k + (g c + g (c + 1))) := by
      rw [Equiv.symm_apply_eq, show c + 2 = c + 1 + 1 from by ring]; simp [E, hk']
    rw [e1, e2]; simp [skew, add_assoc]

end HamiltonSquares
