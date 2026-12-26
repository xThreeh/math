import HamiltonSquares.Main

open Equiv Finset

namespace HamiltonSquares

/-! # Infinite families `m q`, one finite certificate for each `m`

The points are `ZMod q × ZMod m`. The squares are `m` translates of one thread, which lives on the
column distances 1, 2, 4, 8, and straight squares, which advance a fixed number of columns at each
step. Column distances are paired as `s, 2 s`: a straight square of step `s` covers both. -/

/-! ### Families of squares that cover a relation -/

section Cov
variable {V : Type*} {k k' : ℕ} {R R' : V → V → Prop}

def Cov (V : Type*) (k : ℕ) (R : V → V → Prop) : Prop :=
  ∃ S : Fin k → Perm V, (∀ i, Trans (S i)) ∧ ∀ u v, R u v → ∃ i, Near (S i) u v

theorem Cov.mono (h : Cov V k R) (hR : ∀ u v, R' u v → R u v) : Cov V k R' := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨S, h1, fun u v h => h2 u v (hR u v h)⟩

theorem Cov.of {ι : Type*} [Fintype ι] (hk : Fintype.card ι = k) (S : ι → Perm V)
    (h1 : ∀ i, Trans (S i)) (h2 : ∀ u v, R u v → ∃ i, Near (S i) u v) : Cov V k R := by
  let e := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨fun i => S (e i), fun i => h1 _, fun u v h => ?_⟩
  obtain ⟨i, hi⟩ := h2 u v h
  exact ⟨e.symm i, by simpa using hi⟩

theorem Cov.zero (h : ∀ u v, ¬ R u v) : Cov V 0 R :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun u v h' => (h u v h').elim⟩

theorem Cov.add (h : Cov V k R) (h' : Cov V k' R') : Cov V (k + k') (fun u v => R u v ∨ R' u v) := by
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨S', h1', h2'⟩ := h'
  refine Cov.of (ι := Fin k ⊕ Fin k') (by simp) (Sum.elim S S') ?_ ?_
  · rintro (i | i)
    · exact h1 i
    · exact h1' i
  · rintro u v (h | h)
    · obtain ⟨i, hi⟩ := h2 u v h; exact ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := h2' u v h; exact ⟨Sum.inr i, hi⟩

theorem Cov.biUnion {ι : Type*} (P : Finset ι) (R : ι → V → V → Prop)
    (h : ∀ p ∈ P, Cov V k (R p)) : Cov V (P.card * k) (fun u v => ∃ p ∈ P, R p u v) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using Cov.zero (V := V) (R := fun u v => ∃ p ∈ (∅ : Finset ι), R p u v) (by simp)
  | insert a s ha ih =>
    have := (h a (mem_insert_self a s)).add (ih fun p hp => h p (mem_insert_of_mem hp))
    rw [card_insert_of_notMem ha, show (s.card + 1) * k = k + s.card * k from by ring]
    refine this.mono ?_
    rintro u v ⟨p, hp, hR⟩
    rcases mem_insert.1 hp with rfl | hp
    · exact Or.inl hR
    · exact Or.inr ⟨p, hp, hR⟩
end Cov

/-! ### Skew products with fibre `ZMod m` -/

section Skew
variable {n m : ℕ}

def skewG (f : ZMod n → ZMod m) : Perm (ZMod n × ZMod m) where
  toFun p := (p.1 + 1, p.2 + f p.1)
  invFun p := (p.1 - 1, p.2 - f (p.1 - 1))
  left_inv p := by simp
  right_inv p := by simp

theorem skewG_pow (f : ZMod n → ZMod m) (j : ℕ) (c : ZMod n) (y : ZMod m) :
    ((skewG f) ^ j) (c, y) = (c + j, y + ∑ i ∈ range j, f (c + i)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, sum_range_succ]
    simp only [skewG, Equiv.coe_fn_mk, Prod.mk.injEq]
    constructor
    · push_cast; ring
    · ring

theorem sum_zmodG [NeZero n] (g : ZMod n → ZMod m) :
    ∑ i ∈ range n, g (i : ZMod n) = ∑ x, g x := by
  refine sum_nbij' (fun i => (i : ZMod n)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro x _; simpa using ZMod.val_lt x
  · intro i hi; exact ZMod.val_cast_of_lt (by simpa using hi)
  · intro x _; simp
  · intros; rfl

theorem skewG_trans [NeZero n] [NeZero m] (f : ZMod n → ZMod m) (hf : IsUnit (∑ x, f x)) :
    Trans (skewG f) := by
  have hn : ∀ c y, ((skewG f) ^ n) (c, y) = (c, y + ∑ x, f x) := by
    intro c y
    have h := Equiv.sum_comp (Equiv.addLeft c) f
    simp only [Equiv.coe_addLeft] at h
    rw [skewG_pow, sum_zmodG (fun i => f (c + i)), h]; simp
  have hq : ∀ q c y, ((skewG f) ^ (n * q)) (c, y) = (c, y + q * ∑ x, f x) := by
    intro q
    induction q with
    | zero => intros; simp
    | succ q ih =>
      intro c y
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, hn, ih]
      simp only [Prod.mk.injEq, true_and]; push_cast; ring
  obtain ⟨b, hb⟩ := hf.exists_left_inv
  rintro ⟨c, y⟩ ⟨c', y'⟩
  let j0 := (c' - c).val
  let y1 := y + ∑ i ∈ range j0, f (c + i)
  refine ⟨n * ((y' - y1) * b).val + j0, ?_⟩
  have h0 : ((skewG f) ^ j0) (c, y) = (c', y1) := by
    rw [skewG_pow]; simp [j0, y1]
  rw [pow_add, Perm.mul_apply, h0, hq]
  simp only [Prod.mk.injEq, true_and]
  rw [ZMod.natCast_zmod_val, mul_assoc, hb]; ring
end Skew

/-! ### Closed walks on an odd cycle -/

section Walk
variable {k m : ℕ}

/-- A closed walk of length `n` from 0 on the cycle `ZMod k`; `σ i` is the sum of `t` along its
translate by `i`. -/
def Walks (t : ZMod k → ZMod m) (n : ℕ) (σ : ZMod k → ZMod m) : Prop :=
  ∃ w : ℕ → ZMod k, w 0 = 0 ∧ w n = 0 ∧ (∀ j < n, w (j + 1) = w j + 1 ∨ w j = w (j + 1) + 1) ∧
    ∀ i, ∑ j ∈ range n, t (w j + i) = σ i

/-- The same with first step from 0 to 1. -/
def Walks1 (t : ZMod k → ZMod m) (n : ℕ) (σ : ZMod k → ZMod m) : Prop :=
  ∃ w : ℕ → ZMod k, w 0 = 0 ∧ w 1 = 1 ∧ w (n + 1) = 0 ∧
    (∀ j < n + 1, w (j + 1) = w j + 1 ∨ w j = w (j + 1) + 1) ∧
    ∀ i, ∑ j ∈ range (n + 1), t (w j + i) = σ i

theorem Walks1.toWalks {t : ZMod k → ZMod m} {n σ} (h : Walks1 t n σ) : Walks t (n + 1) σ := by
  obtain ⟨w, h0, -, hn, ha, hs⟩ := h
  exact ⟨w, h0, hn, ha, hs⟩

theorem Walks1.base [NeZero k] (t : ZMod k → ZMod m) {n : ℕ} (hk : k = n + 1) :
    Walks1 t n (fun _ => ∑ x, t x) := by
  refine ⟨fun j => (j : ZMod k), by simp, by simp, by rw [← hk]; simp, ?_, ?_⟩
  · intro j _; left; push_cast; ring
  · intro i
    rw [← hk, sum_zmodG (fun x : ZMod k => t (x + i))]
    exact Equiv.sum_comp (Equiv.addRight i) t

theorem Walks1.there {t : ZMod k → ZMod m} {n σ} (h : Walks1 t n σ) :
    Walks1 t (n + 2) (fun i => σ i + (t i + t (i + 1))) := by
  obtain ⟨w, h0, h1, hn, ha, hs⟩ := h
  refine ⟨fun j => match j with | 0 => 0 | 1 => 1 | j + 2 => w j, rfl, rfl, hn, ?_, ?_⟩
  · intro j hj
    match j with
    | 0 => left; simp
    | 1 => right; simp [h0]
    | j + 2 => exact ha j (by omega)
  · intro i
    show _ = σ i + (t i + t (i + 1))
    rw [show n + 2 + 1 = n + 1 + 1 + 1 from rfl, sum_range_succ', sum_range_succ', ← hs i]
    simp only [zero_add]
    rw [add_comm 1 i]; ring

theorem Walks1.next {t : ZMod k → ZMod m} {n σ} (h : Walks1 t n σ) :
    Walks1 t (n + 2) (fun i => σ i + (t (i + 1) + t (i + 2))) := by
  obtain ⟨w, h0, h1, hn, ha, hs⟩ := h
  refine ⟨fun j => match j with | 0 => 0 | 1 => 1 | 2 => 2 | j + 3 => w (j + 1), rfl, rfl, hn, ?_, ?_⟩
  · intro j hj
    match j with
    | 0 => left; simp
    | 1 => left; show (2 : ZMod k) = 1 + 1; norm_num
    | 2 => right; show (2 : ZMod k) = w 1 + 1; rw [h1]; norm_num
    | j + 3 => exact ha (j + 1) (by omega)
  · intro i
    show _ = σ i + (t (i + 1) + t (i + 2))
    rw [show n + 2 + 1 = n + 1 + 1 + 1 from rfl, sum_range_succ', sum_range_succ', sum_range_succ',
      ← hs i, sum_range_succ', h0]
    simp only [zero_add]
    rw [add_comm 1 i, add_comm 2 i]; ring

theorem Walks.back {t : ZMod k → ZMod m} {n σ} (h : Walks t n σ) :
    Walks t (n + 2) (fun i => σ i + (t (i - 1) + t i)) := by
  obtain ⟨w, h0, hn, ha, hs⟩ := h
  refine ⟨fun j => match j with | 0 => 0 | 1 => -1 | j + 2 => w j, rfl, hn, ?_, ?_⟩
  · intro j hj
    match j with
    | 0 => right; simp
    | 1 => left; simp [h0]
    | j + 2 => exact ha j (by omega)
  · intro i
    show _ = σ i + (t (i - 1) + t i)
    rw [sum_range_succ', sum_range_succ', ← hs i]
    simp only [zero_add]
    rw [show (-1 : ZMod k) + i = i - 1 from by ring]; ring

theorem Walks1.cast {t : ZMod k → ZMod m} {n n' σ σ'} (h : Walks1 t n σ) (hn : n = n')
    (hσ : ∀ i, σ i = σ' i) : Walks1 t n' σ' := by
  subst hn; rwa [← funext hσ]

theorem Walks.cast {t : ZMod k → ZMod m} {n n' σ σ'} (h : Walks t n σ) (hn : n = n')
    (hσ : ∀ i, σ i = σ' i) : Walks t n' σ' := by
  subst hn; rwa [← funext hσ]

theorem walks_exist [NeZero k] (t : ZMod k → ZMod m) (a b c : ℕ) :
    Walks t (k + 2 * (a + b + c)) (fun i => ∑ x, t x + a * (t (i - 1) + t i) + b * (t i + t (i + 1)) +
      c * (t (i + 1) + t (i + 2))) := by
  obtain ⟨n, hk⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := NeZero.pos k; omega⟩
  have h1 : ∀ c, Walks1 t (n + 2 * c) (fun i => ∑ x, t x + c * (t (i + 1) + t (i + 2))) := by
    intro c
    induction c with
    | zero => simpa using Walks1.base t hk
    | succ c ih =>
      exact ih.next.cast (by ring) fun i => by push_cast; ring
  have h2 : ∀ b, Walks1 t (n + 2 * c + 2 * b)
      (fun i => ∑ x, t x + c * (t (i + 1) + t (i + 2)) + b * (t i + t (i + 1))) := by
    intro b
    induction b with
    | zero => simpa using h1 c
    | succ b ih =>
      exact ih.there.cast (by ring) fun i => by push_cast; ring
  have h3 : ∀ a, Walks t (n + 2 * c + 2 * b + 1 + 2 * a)
      (fun i => ∑ x, t x + c * (t (i + 1) + t (i + 2)) + b * (t i + t (i + 1)) +
        a * (t (i - 1) + t i)) := by
    intro a
    induction a with
    | zero => simpa using (h2 b).toWalks
    | succ a ih =>
      exact ih.back.cast (by ring) fun i => by push_cast; ring
  exact (h3 a).cast (by omega) fun i => by ring
end Walk

/-! ### Straight squares -/

section Straight
variable {q m : ℕ} [Fact q.Prime] [NeZero m]

theorem Walks.cov {k : ℕ} [NeZero k] {t : ZMod k → ZMod m} {σ} (h : Walks t q σ)
    (hσ : ∀ i, IsUnit (σ i)) {s : ZMod q} (hs : s ≠ 0) :
    Cov (ZMod q × ZMod m) k (fun u v => ∃ i, v = (u.1 + s, u.2 + t i) ∨
      v = (u.1 + 2 * s, u.2 + (t i + t (i + 1)))) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  obtain ⟨w, h0, hn, ha, hsum⟩ := h
  let f : ZMod k → ZMod q → ZMod m := fun i c => t (w c.val + i)
  let e : ZMod q × ZMod m ≃ ZMod q × ZMod m := (Equiv.mulLeft₀ s hs).prodCongr (Equiv.refl _)
  have hf : ∀ i, ∑ x, f i x = σ i := by
    intro i
    rw [← hsum i, ← sum_zmodG (f i)]
    refine sum_congr rfl fun x hx => ?_
    simp only [f]; rw [ZMod.val_cast_of_lt (by simpa using hx)]
  have hw : ∀ c : ZMod q, w (c + 1).val = w c.val + 1 ∨ w c.val = w (c + 1).val + 1 := by
    intro c
    have h1 := ha c.val (ZMod.val_lt c)
    have h2 : w (c + 1).val = w (c.val + 1) := by
      rw [val_succ hq2]
      split_ifs with h
      · rw [h, h0, hn]
      · rfl
    rwa [h2]
  have hS : ∀ i c y, e.permCongr (skewG (f i)) (c, y) = (c + s, y + f i (s⁻¹ * c)) := by
    intro i c y
    simp only [e, Equiv.permCongr_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, skewG,
      Equiv.coe_fn_mk, Prod.map, Equiv.refl_symm, Equiv.refl_apply, Prod.mk.injEq]
    constructor
    · show s * (s⁻¹ * c + 1) = c + s
      field_simp
    · simp
  refine Cov.of (ZMod.card k) (fun i => e.permCongr (skewG (f i)))
    (fun i => (skewG_trans _ (by rw [hf]; exact hσ i)).conj _) ?_
  rintro ⟨c, y⟩ v ⟨i, rfl | rfl⟩
  · refine ⟨i - w (s⁻¹ * c).val, Or.inl ?_⟩
    rw [hS]; simp [f]
  · have h1 : s⁻¹ * (c + s) = s⁻¹ * c + 1 := by field_simp
    rcases hw (s⁻¹ * c) with h | h
    · refine ⟨i - w (s⁻¹ * c).val, Or.inr (Or.inl ?_)⟩
      rw [hS, hS, h1]
      simp only [f, h, Prod.mk.injEq]
      constructor
      · ring
      · rw [show w (s⁻¹ * c).val + (i - w (s⁻¹ * c).val) = i from by ring,
          show w (s⁻¹ * c).val + 1 + (i - w (s⁻¹ * c).val) = i + 1 from by ring]; ring
    · refine ⟨i - w (s⁻¹ * c + 1).val, Or.inr (Or.inl ?_)⟩
      rw [hS, hS, h1]
      simp only [f, h, Prod.mk.injEq]
      constructor
      · ring
      · rw [show w (s⁻¹ * c + 1).val + (i - w (s⁻¹ * c + 1).val) = i from by ring,
          show w (s⁻¹ * c + 1).val + 1 + (i - w (s⁻¹ * c + 1).val) = i + 1 from by ring]; ring

/-- An odd cycle of slopes, with its length minus one. -/
abbrev Cyc (m : ℕ) := (k : ℕ) × (ZMod (k + 1) → ZMod m)

/-- The finite condition: for every residue of the number of columns there is a walk whose sums are
prime to `m`, with few steps back and forth over the first two edges. -/
def Cyc.Ok (c : Cyc m) : Prop :=
  (c.1 = 0 ∧ (c.2 0).val.Coprime m) ∨ ((c.1 % 2 = 0 ∧ c.1 ≤ 10) ∧ ∀ h : ZMod m,
    (2 * h + ((c.1 + 1 : ℕ) : ZMod m)).val.Coprime m → ∃ a b : Fin 4,
      2 * (a.val + b.val) + (c.1 + 1) ≤ 11 ∧ ∀ i,
        (∑ x, c.2 x + (a.val : ZMod m) * (c.2 (i - 1) + c.2 i) +
          (b.val : ZMod m) * (c.2 i + c.2 (i + 1)) +
          (h - (a.val : ZMod m) - (b.val : ZMod m)) * (c.2 (i + 1) + c.2 (i + 2))).val.Coprime m)

instance (c : Cyc m) : Decidable c.Ok := by unfold Cyc.Ok; infer_instance

theorem unit_iff (x : ZMod m) : IsUnit x ↔ x.val.Coprime m := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- The pairs covered by straight squares of step `s` with slopes on `c`. -/
def Cyc.On (c : Cyc m) (s : ZMod q) (u v : ZMod q × ZMod m) : Prop :=
  ∃ i, v = (u.1 + s, u.2 + c.2 i) ∨ v = (u.1 + 2 * s, u.2 + (c.2 i + c.2 (i + 1)))

theorem Cyc.Ok.cov {c : Cyc m} (hc : c.Ok) (h11 : 11 ≤ q) (hq : q.Coprime m) {s : ZMod q}
    (hs : s ≠ 0) : Cov (ZMod q × ZMod m) (c.1 + 1) (c.On s) := by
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

def len (L : List (Cyc m)) : ℕ := (L.map (fun c => c.1 + 1)).sum

theorem list_cov (L : List (Cyc m)) (hL : ∀ c ∈ L, c.Ok) (h11 : 11 ≤ q) (hq : q.Coprime m)
    {s : ZMod q} (hs : s ≠ 0) :
    Cov (ZMod q × ZMod m) (len L) (fun u v => ∃ c ∈ L, c.On s u v) := by
  induction L with
  | nil => exact Cov.zero (by simp)
  | cons c L ih =>
    refine (((hL c (by simp)).cov h11 hq hs).add (ih fun c hc => hL c (by simp [hc]))).mono ?_
    rintro u v ⟨d, hd, h⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Or.inl h
    · exact Or.inr ⟨d, hd, h⟩
end Straight

/-! ### The thread -/

section Thread
variable {q m : ℕ}

structure Thread (m : ℕ) where
  nxt : ZMod m → ZMod m
  prv : ZMod m → ZMod m
  stp : ZMod m → ℤ

def Thread.far (T : Thread m) : ℕ → ZMod m → ℤ × ZMod m
  | 0, y => (0, y)
  | j + 1, y => ((T.far j y).1 + T.stp (T.far j y).2, T.nxt (T.far j y).2)

/-- One round of the thread advances `w` columns and visits the whole fibre. -/
def Thread.Ok (T : Thread m) (w : ℤ) : Prop :=
  (∀ y, T.prv (T.nxt y) = y) ∧ (∀ y, T.nxt (T.prv y) = y) ∧ (∀ y, T.far m y = (w, y)) ∧
    ∀ y y' : ZMod m, ∃ j : Fin m, (T.far j y).2 = y'

instance [NeZero m] (T : Thread m) (w : ℤ) : Decidable (T.Ok w) := by
  unfold Thread.Ok; infer_instance

/-- Some translate of the thread joins two points at column distance `e` and difference `b`. -/
def Thread.Joins (T : Thread m) (e : ℤ) (b : ZMod m) : Prop :=
  ∃ z, T.far 1 z = (e, z + b) ∨ T.far 2 z = (e, z + b) ∨
    T.far 1 z = (-e, z - b) ∨ T.far 2 z = (-e, z - b)

instance [NeZero m] (T : Thread m) (e b) : Decidable (T.Joins e b) := by
  unfold Thread.Joins; infer_instance

def Thread.perm (T : Thread m) (h1 : ∀ y, T.prv (T.nxt y) = y) (h2 : ∀ y, T.nxt (T.prv y) = y)
    (a : ZMod m) : Perm (ZMod q × ZMod m) where
  toFun p := (p.1 + T.stp (p.2 - a), T.nxt (p.2 - a) + a)
  invFun p := (p.1 - T.stp (T.prv (p.2 - a)), T.prv (p.2 - a) + a)
  left_inv p := by simp [h1]
  right_inv p := by simp [h2]

theorem Thread.pow (T : Thread m) (h1 h2) (a : ZMod m) (j : ℕ) (c : ZMod q) (y : ZMod m) :
    ((T.perm h1 h2 a) ^ j) (c, y) = (c + (T.far j (y - a)).1, (T.far j (y - a)).2 + a) := by
  induction j with
  | zero => simp [Thread.far]
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp only [Thread.perm, Equiv.coe_fn_mk, Thread.far, add_sub_cancel_right, Prod.mk.injEq,
      and_true]
    push_cast; ring

theorem Thread.Ok.cov [Fact q.Prime] [NeZero m] {T : Thread m} {w : ℤ} (hT : T.Ok w)
    (hw : (w : ZMod q) ≠ 0) :
    Cov (ZMod q × ZMod m) m (fun u v => ∃ (e : ℤ) (b : ZMod m), T.Joins e b ∧
      v = (u.1 + e, u.2 + b)) := by
  obtain ⟨h1, h2, hp, hr⟩ := hT
  refine Cov.of (ZMod.card m) (T.perm h1 h2) ?_ ?_
  · intro a
    have hm : ∀ (c : ZMod q) y, ((T.perm h1 h2 a) ^ m) (c, y) = (c + w, y) := by
      intro c y; rw [T.pow, hp]; simp
    have hq : ∀ (r : ℕ) (c : ZMod q) y, ((T.perm h1 h2 a) ^ (m * r)) (c, y) = (c + r * w, y) := by
      intro r
      induction r with
      | zero => intros; simp
      | succ r ih =>
        intro c y
        rw [Nat.mul_succ, pow_add, Perm.mul_apply, hm, ih]
        simp only [Prod.mk.injEq, and_true]; push_cast; ring
    rintro ⟨c, y⟩ ⟨c', y'⟩
    obtain ⟨j, hj⟩ := hr (y - a) (y' - a)
    let c1 : ZMod q := c + (T.far j (y - a)).1
    have h0 : ((T.perm h1 h2 a) ^ (j : ℕ)) (c, y) = (c1, y') := by
      rw [T.pow, hj]; simp [c1]
    refine ⟨m * ((c' - c1) / w).val + j, ?_⟩
    rw [pow_add, Perm.mul_apply, h0, hq]
    simp only [Prod.mk.injEq, and_true]
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hw]; ring
  · rintro ⟨c, y⟩ v ⟨e, b, ⟨z, hz⟩, rfl⟩
    have p1 : ∀ a (u : ZMod q × ZMod m), T.perm h1 h2 a u = ((T.perm h1 h2 a) ^ 1) u := by simp
    have p2 : ∀ a (u : ZMod q × ZMod m), T.perm h1 h2 a (T.perm h1 h2 a u) =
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
end Thread

/-! ### Pairing the column distances -/

section Half
variable {q : ℕ} [Fact q.Prime]

/-- If 4 divides the order of 2 modulo `q`, the nonzero residues split into two halves, closed under
sign and exchanged by doubling. -/
theorem half (h4 : 4 ∣ orderOf (2 : ZMod q)) (h2 : (2 : ZMod q) ≠ 0) :
    ∃ A : ZMod q → Prop, A 1 ∧ ¬ A 0 ∧ (∀ x, A (-x) ↔ A x) ∧ ∀ x, x ≠ 0 → (A (2 * x) ↔ ¬ A x) := by
  let g : (ZMod q)ˣ := Units.mk0 2 h2
  have hg : orderOf g = orderOf (2 : ZMod q) := by rw [← orderOf_units]; rfl
  rw [← hg] at h4
  let H := Subgroup.zpowers g
  let r : (ZMod q)ˣ → (ZMod q)ˣ := fun u => (QuotientGroup.mk (s := H) u).out
  have hr : ∀ u, ∃ i : ℤ, u = r u * g ^ i := by
    intro u
    have : (r u)⁻¹ * u ∈ H := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 this
    exact ⟨i, by rw [hi]; group⟩
  have hrr : ∀ u, ∀ i : ℤ, r (u * g ^ i) = r u := by
    intro u i
    have : QuotientGroup.mk (s := H) (u * g ^ i) = QuotientGroup.mk (s := H) u :=
      (QuotientGroup.eq.2 (by rw [inv_mul_cancel_left]; exact Subgroup.zpow_mem_zpowers g i)).symm
    simp only [r, this]
  let B : (ZMod q)ˣ → Prop := fun u => ∃ i : ℤ, u = r u * g ^ (2 * i)
  have hev : ∀ i j : ℤ, g ^ i = g ^ j → (i - j) % 2 = 0 := by
    intro i j h
    have h1 : g ^ (i - j) = 1 := by rw [zpow_sub, h]; simp
    have h3 := orderOf_dvd_iff_zpow_eq_one.2 h1
    have h5 : (4 : ℤ) ∣ i - j := (by exact_mod_cast h4 : (4 : ℤ) ∣ (orderOf g : ℤ)).trans h3
    omega
  have hB : ∀ u (i : ℤ), u = r u * g ^ i → (B u ↔ i % 2 = 0) := by
    intro u i hi
    constructor
    · rintro ⟨j, hj⟩
      have := hev i (2 * j) (mul_left_cancel (hi.symm.trans hj))
      omega
    · intro h
      exact ⟨i / 2, by rw [show 2 * (i / 2) = i from by omega]; exact hi⟩
  have hBg : ∀ u (j : ℤ), (B (u * g ^ j) ↔ (B u ↔ j % 2 = 0)) := by
    intro u j
    obtain ⟨i, hi⟩ := hr u
    rw [hB u i hi, hB (u * g ^ j) (i + j) (by rw [hrr, zpow_add, ← mul_assoc, ← hi])]
    omega
  have hneg : ∃ j : ℤ, (-1 : (ZMod q)ˣ) = g ^ j ∧ j % 2 = 0 := by
    obtain ⟨d, hd⟩ := h4
    have hpos : 0 < orderOf g := orderOf_pos g
    refine ⟨((2 * d : ℕ) : ℤ), ?_, by push_cast; omega⟩
    have hsq : (g ^ (2 * d)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * d * 2 = orderOf g from by omega, pow_orderOf_eq_one]
    have hne : g ^ (2 * d) ≠ 1 := by
      intro h
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)
      omega
    have h6 : ((g ^ (2 * d) : (ZMod q)ˣ) : ZMod q) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq]; rfl
    rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h6) with h | h
    · exact absurd (Units.ext h) hne
    · rw [zpow_natCast]; exact (Units.ext (by rw [h]; simp)).symm
  obtain ⟨j, hj, hj2⟩ := hneg
  refine ⟨fun x => ∃ h : x ≠ 0, (B (Units.mk0 x h) ↔ B 1), ⟨one_ne_zero, by simp⟩, by simp, ?_, ?_⟩
  · have key : ∀ x, (∃ h : x ≠ 0, (B (Units.mk0 x h) ↔ B 1)) →
        ∃ h : -x ≠ 0, (B (Units.mk0 (-x) h) ↔ B 1) := by
      rintro x ⟨h, hx⟩
      refine ⟨neg_ne_zero.2 h, ?_⟩
      have e : Units.mk0 (-x) (neg_ne_zero.2 h) = Units.mk0 x h * g ^ j := by
        rw [← hj]; ext; simp
      rw [e, hBg]; tauto
    intro x
    exact ⟨fun h => by simpa using key _ h, key x⟩
  · intro x hx
    have e : Units.mk0 (2 * x) (mul_ne_zero h2 hx) = Units.mk0 x hx * g ^ (1 : ℤ) := by
      ext; simp [g, mul_comm]
    have h7 := hBg (Units.mk0 x hx) 1
    rw [← e] at h7
    have h8 : ¬ ((1 : ℤ) % 2 = 0) := by norm_num
    constructor
    · rintro ⟨_, h⟩ ⟨_, h'⟩
      tauto
    · intro h
      refine ⟨mul_ne_zero h2 hx, ?_⟩
      have h9 : ¬ (B (Units.mk0 x hx) ↔ B 1) := fun h' => h ⟨hx, h'⟩
      tauto

/-- The steps of the straight squares outside the distances 1, 2, 4, 8: there are `(q - 9) / 4`. -/
theorem steps (h11 : 11 ≤ q) (h4 : 4 ∣ orderOf (2 : ZMod q)) :
    ∃ P : Finset (ZMod q), 4 * P.card + 9 = q ∧ (∀ s ∈ P, s ≠ 0) ∧
      ∀ d : ZMod q, d ≠ 0 → (∃ e : ℤ, (e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8) ∧ (d = e ∨ d = -e)) ∨
        ∃ s ∈ P, d = s ∨ d = -s ∨ d = 2 * s ∨ d = -(2 * s) := by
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
  have h2 : (2 : ZMod q) ≠ 0 := by intro h; rw [h] at v2; simp at v2
  obtain ⟨A, hA1, hA0, hAn, hA2⟩ := half h4 h2
  have hA4 : A 4 := by
    have h := hA2 (2 * 1) (by simpa using h2)
    rw [hA2 1 one_ne_zero] at h
    have : (2 * (2 * 1) : ZMod q) = 4 := by norm_num
    rw [this] at h; tauto
  have vneg : ∀ x : ZMod q, x ≠ 0 → (-x).val = q - x.val := by
    intro x hx
    have : NeZero x := ⟨hx⟩
    exact ZMod.val_neg_of_ne_zero x
  let T := univ.filter A
  let T' := univ.filter (fun x => x ≠ 0 ∧ ¬ A x)
  let T1 := univ.filter (fun x : ZMod q => A x ∧ 2 * x.val < q)
  let T2 := univ.filter (fun x : ZMod q => A x ∧ ¬ 2 * x.val < q)
  let P := univ.filter (fun x : ZMod q => (A x ∧ 2 * x.val < q) ∧ x ≠ 1 ∧ x ≠ 4)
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
  have c5 : T1.card = P.card + 2 := by
    have e1 : T1 = insert 1 (insert 4 P) := by
      ext x
      simp only [T1, P, mem_univ, mem_insert, mem_filter, true_and]
      constructor
      · intro h; tauto
      · rintro (rfl | rfl | h)
        · exact ⟨hA1, by rw [v1]; omega⟩
        · exact ⟨hA4, by rw [v4]; omega⟩
        · exact h.1
    rw [e1, card_insert_of_notMem (by simp [P, h14]), card_insert_of_notMem (by simp [P])]
  refine ⟨P, by omega, fun s hs => ne0 s (by simp only [P, mem_filter] at hs; exact hs.2.1.1), ?_⟩
  -- every element of `A`, up to sign, is 1, 4 or a step
  have key : ∀ x, A x → (x = 1 ∨ x = -1 ∨ x = 4 ∨ x = -4) ∨ ∃ s ∈ P, x = s ∨ x = -s := by
    intro x hx
    by_cases hv : 2 * x.val < q
    · by_cases h : x = 1 ∨ x = 4
      · left; tauto
      · right; refine ⟨x, ?_, Or.inl rfl⟩
        simp only [P, mem_filter, mem_univ, true_and]; tauto
    · by_cases h : -x = 1 ∨ -x = 4
      · left
        rcases h with h | h
        · right; left; rw [← h]; ring
        · right; right; right; rw [← h]; ring
      · right; refine ⟨-x, ?_, Or.inr (by ring)⟩
        simp only [P, mem_filter, mem_univ, true_and]
        rw [hAn, vneg x (ne0 x hx)]
        have := ZMod.val_lt x
        refine ⟨⟨hx, by omega⟩, by tauto⟩
  intro d hd
  by_cases hAd : A d
  · rcases key d hAd with (h | h | h | h) | ⟨s, hs, h⟩
    · exact Or.inl ⟨1, by simp, by simp [h]⟩
    · exact Or.inl ⟨1, by simp, by simp [h]⟩
    · exact Or.inl ⟨4, by simp, by simp [h]⟩
    · exact Or.inl ⟨4, by simp, by simp [h]⟩
    · exact Or.inr ⟨s, hs, by tauto⟩
  · have e : 2 * (2⁻¹ * d) = d := mul_inv_cancel_left₀ h2 d
    have hd' : 2⁻¹ * d ≠ 0 := mul_ne_zero (inv_ne_zero h2) hd
    have h5 : A (2⁻¹ * d) := by
      have := hA2 _ hd'; rw [e] at this; tauto
    rcases key _ h5 with (h | h | h | h) | ⟨s, hs, h⟩
    · refine Or.inl ⟨2, by simp, Or.inl ?_⟩; rw [← e, h]; norm_num
    · refine Or.inl ⟨2, by simp, Or.inr ?_⟩; rw [← e, h]; norm_num
    · refine Or.inl ⟨8, by simp, Or.inl ?_⟩; rw [← e, h]; norm_num
    · refine Or.inl ⟨8, by simp, Or.inr ?_⟩; rw [← e, h]; norm_num
    · refine Or.inr ⟨s, hs, ?_⟩
      rcases h with h | h
      · right; right; left; rw [← e, h]
      · right; right; right; rw [← e, h]; ring
end Half

/-! ### Certificates -/

section Cert
variable {m : ℕ}

def Sl (L : List (Cyc m)) (b : ZMod m) : Prop := ∃ c ∈ L, ∃ i, c.2 i = b
def Sl2 (L : List (Cyc m)) (b : ZMod m) : Prop := ∃ c ∈ L, ∃ i, c.2 i + c.2 (i + 1) = b
instance (L : List (Cyc m)) (b) : Decidable (Sl L b) := by unfold Sl; infer_instance
instance (L : List (Cyc m)) (b) : Decidable (Sl2 L b) := by unfold Sl2; infer_instance

/-- `T` is the thread; `A`, `B`, `C` are the straight squares of steps 1, 2 and 4; `F` those of any
other step. None of the conditions mentions `q`. -/
structure Cert (T : Thread m) (w : ℤ) (A B C F : List (Cyc m)) : Prop where
  thread : T.Ok w
  adv : ∃ j : Fin 8, w = 2 ^ j.val ∨ w = -2 ^ j.val
  cyc : (∀ c ∈ A, c.Ok) ∧ (∀ c ∈ B, c.Ok) ∧ (∀ c ∈ C, c.Ok) ∧ ∀ c ∈ F, c.Ok
  count : 4 * (m + (len A + len B + len C)) + 1 = 9 * m ∧ len F = m
  d0 : ∀ b, b ≠ 0 → T.Joins 0 b
  d1 : ∀ b, T.Joins 1 b ∨ Sl A b
  d2 : ∀ b, T.Joins 2 b ∨ Sl2 A b ∨ Sl B b
  d4 : ∀ b, T.Joins 4 b ∨ Sl2 B b ∨ Sl C b
  d8 : ∀ b, T.Joins 8 b ∨ Sl2 C b
  full : ∀ b, Sl F b ∧ Sl2 F b

/-- **Theorem.** One certificate for `m` splits `K_{mq}` into squares of Hamilton cycles for every
prime `q ≥ 11` that does not divide `m` and such that 4 divides the order of 2 modulo `q`. -/
theorem Cert.sqDec [NeZero m] {T : Thread m} {w : ℤ} {A B C F : List (Cyc m)}
    (h : Cert T w A B C F) {q : ℕ} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime m)
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec (m * q) := by
  have : Fact q.Prime := ⟨hp⟩
  have hm : 0 < m := NeZero.pos m
  have hge : q ≤ m * q := Nat.le_mul_of_pos_left _ hm
  have : NeZero (m * q) := ⟨by omega⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    omega
  have hw : (w : ZMod q) ≠ 0 := by
    obtain ⟨j, h | h⟩ := h.adv <;> rw [h] <;> push_cast
    · exact pow_ne_zero _ h2
    · exact neg_ne_zero.2 (pow_ne_zero _ h2)
  have h40 : (4 : ZMod q) ≠ 0 := by
    have := mul_ne_zero h2 h2; norm_num at this; exact this
  obtain ⟨P, hP, hP0, hd⟩ := steps h11 h4
  obtain ⟨S, tr, cv⟩ := (((h.thread.cov hw).add
    ((list_cov A h.cyc.1 h11 hq one_ne_zero).add
      ((list_cov B h.cyc.2.1 h11 hq h2).add (list_cov C h.cyc.2.2.1 h11 hq h40)))).add
    (Cov.biUnion P _ fun s hs => list_cov F h.cyc.2.2.2 h11 hq (hP0 s hs)))
  -- one orientation of every pair is covered
  have fwd : ∀ (c : ZMod q) (y b : ZMod m) (d : ZMod q),
      (d = 0 ∧ b ≠ 0) ∨ (∃ e : ℤ, (e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8) ∧ d = e) ∨
        (∃ s ∈ P, d = s ∨ d = 2 * s) → ∃ i, Near (S i) (c, y) (c + d, y + b) := by
    intro c y b d hyp
    apply cv
    rcases hyp with ⟨rfl, hb⟩ | ⟨e, he, rfl⟩ | ⟨s, hs, hyp⟩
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
    · obtain ⟨⟨t, ht, i, hi⟩, ⟨t', ht', i', hi'⟩⟩ := h.full b
      rcases hyp with rfl | rfl
      · exact Or.inr ⟨_, hs, t, ht, i, Or.inl (by rw [hi])⟩
      · exact Or.inr ⟨s, hs, t', ht', i', Or.inr (by rw [hi'])⟩
  refine Dec.sqDec (V := ZMod q × ZMod m) (by omega) (by simp [ZMod.card, mul_comm])
    ⟨_, S, ?_, tr, ?_⟩
  · obtain ⟨c1, c2⟩ := h.count
    rw [c2, Fintype.card_prod, ZMod.card, ZMod.card]
    calc _ = (4 * (m + (len A + len B + len C)) + 1) + 4 * P.card * m := by ring
      _ = (4 * P.card + 9) * m := by rw [c1]; ring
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
#print axioms Cert.sqDec
