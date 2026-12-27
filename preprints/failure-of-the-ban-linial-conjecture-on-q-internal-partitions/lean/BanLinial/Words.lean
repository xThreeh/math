/-!
Threshold words on the line.

`b i = true` exactly when the window `[i-k, i+k]` holds at least `θ` true letters, with `1 ≤ θ ≤ k`.
Every such word with infinitely many runs is eventually periodic, with a period at most `k * (k+1)`.
-/
namespace BanLinial

/-- Number of `i < n` with `p i = true`. -/
def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt p n + (if p n = true then 1 else 0)

theorem cnt_true (p : Nat → Bool) (a : Nat) : ∀ x, a ≤ x → (∀ i, a ≤ i → i < x → p i = true) →
    cnt p x = cnt p a + (x - a) := by
  intro x
  induction x with
  | zero => intro h _; have : a = 0 := by omega
            subst this; simp
  | succ x ih =>
    intro h hp
    by_cases e : a = x + 1
    · subst e; simp
    · have h1 := ih (by omega) (fun i h1 h2 => hp i h1 (by omega))
      have h2 := hp x (by omega) (by omega)
      simp only [cnt, h2, if_true]; omega

theorem cnt_false (p : Nat → Bool) (a : Nat) : ∀ x, a ≤ x → (∀ i, a ≤ i → i < x → p i = false) →
    cnt p x = cnt p a := by
  intro x
  induction x with
  | zero => intro h _; have : a = 0 := by omega
            subst this; rfl
  | succ x ih =>
    intro h hp
    by_cases e : a = x + 1
    · subst e; rfl
    · have h1 := ih (by omega) (fun i h1 h2 => hp i h1 (by omega))
      have h2 := hp x (by omega) (by omega)
      simp [cnt, h2, h1]

/-- The threshold rule. -/
def Fixed (b : Nat → Bool) (k θ : Nat) : Prop :=
  ∀ i, k ≤ i → (b i = true ↔ cnt b (i - k) + θ ≤ cnt b (i + k + 1))

theorem up_step {b k θ} (h : Fixed b k θ) (i : Nat) (hi : k ≤ i) (h0 : b i = false) (h1 : b (i+1) = true) :
    b (i + k + 1) = true ∧ b (i - k) = false ∧ cnt b (i + k + 2) = cnt b (i + 1 - k) + θ ∧
      cnt b (i + k + 1) < cnt b (i - k) + θ := by
  have a0 : ¬ (cnt b (i - k) + θ ≤ cnt b (i + k + 1)) := by
    intro c; have := (h i hi).2 c; simp [h0] at this
  have a1 := (h (i+1) (by omega)).1 h1
  have e1 : cnt b (i + 1 + k + 1) = cnt b (i + k + 1) + (if b (i+k+1) = true then 1 else 0) := by
    rw [show i + 1 + k + 1 = (i + k + 1) + 1 by omega]; rfl
  have e2 : cnt b (i + 1 - k) = cnt b (i - k) + (if b (i-k) = true then 1 else 0) := by
    rw [show i + 1 - k = (i - k) + 1 by omega]; rfl
  rw [show i + k + 2 = i + 1 + k + 1 by omega]
  cases x : b (i+k+1) <;> cases y : b (i-k) <;> simp [x, y] at e1 e2 ⊢ <;> omega

theorem down_step {b k θ} (h : Fixed b k θ) (i : Nat) (hi : k ≤ i) (h0 : b i = true) (h1 : b (i+1) = false) :
    b (i + k + 1) = false ∧ b (i - k) = true ∧ cnt b (i + k + 1) = cnt b (i - k) + θ := by
  have a0 := (h i hi).1 h0
  have a1 : ¬ (cnt b (i + 1 - k) + θ ≤ cnt b (i + 1 + k + 1)) := by
    intro c; have := (h (i+1) (by omega)).2 c; simp [h1] at this
  have e1 : cnt b (i + 1 + k + 1) = cnt b (i + k + 1) + (if b (i+k+1) = true then 1 else 0) := by
    rw [show i + 1 + k + 1 = (i + k + 1) + 1 by omega]; rfl
  have e2 : cnt b (i + 1 - k) = cnt b (i - k) + (if b (i-k) = true then 1 else 0) := by
    rw [show i + 1 - k = (i - k) + 1 by omega]; rfl
  cases x : b (i+k+1) <;> cases y : b (i-k) <;> simp [x, y] at e1 e2 ⊢ <;> omega

/-- `[u j, v j]` are the successive maximal runs of true letters from `u 0` on. -/
structure Runs (b : Nat → Bool) (k : Nat) (u v : Nat → Nat) : Prop where
  start : k + 1 ≤ u 0
  before : b (u 0 - 1) = false
  le : ∀ j, u j ≤ v j
  gap : ∀ j, v j + 2 ≤ u (j+1)
  on : ∀ j x, u j ≤ x → x ≤ v j → b x = true
  off : ∀ j x, v j < x → x < u (j+1) → b x = false

namespace Runs
variable {b : Nat → Bool} {k θ : Nat} {u v : Nat → Nat}

theorem ge (r : Runs b k u v) (j : Nat) : ∀ t, u j + 2 * t ≤ u (j + t) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have := r.gap (j+t); have := r.le (j+t)
    rw [show j + (t+1) = j + t + 1 by omega]; omega

theorem mono (r : Runs b k u v) {i j : Nat} (h : i ≤ j) : u i + 2 * (j - i) ≤ u j := by
  have := r.ge i (j - i); rwa [show i + (j - i) = j by omega] at this

theorem locate (r : Runs b k u v) (j x : Nat) (h : u j ≤ x) : ∃ i, j ≤ i ∧ u i ≤ x ∧ x < u (i+1) := by
  have key : ∀ t, x < u (j + t) → ∃ i, j ≤ i ∧ u i ≤ x ∧ x < u (i+1) := by
    intro t
    induction t with
    | zero => intro c; simp at c; omega
    | succ t ih =>
      intro c
      by_cases g : x < u (j+t)
      · exact ih g
      · exact ⟨j+t, by omega, by omega, by rwa [show j + (t+1) = j+t+1 by omega] at c⟩
  exact key (x+1) (by have := r.ge j (x+1); omega)

theorem big (r : Runs b k u v) (j : Nat) : k + 1 ≤ u j := by
  have := r.mono (Nat.zero_le j); have := r.start; omega

theorem prev (r : Runs b k u v) (j : Nat) : b (u j - 1) = false := by
  cases j with
  | zero => exact r.before
  | succ j => exact r.off j _ (by have := r.gap j; omega) (by have := r.gap j; omega)

theorem up (r : Runs b k u v) (h : Fixed b k θ) (j : Nat) :
    b (u j + k) = true ∧ b (u j - 1 - k) = false ∧ cnt b (u j + k + 1) = cnt b (u j - k) + θ ∧
      cnt b (u j + k) < cnt b (u j - 1 - k) + θ := by
  have g := r.big j
  have := up_step h (u j - 1) (by omega) (r.prev j)
    (by rw [show u j - 1 + 1 = u j by omega]; exact r.on j _ (Nat.le_refl _) (r.le j))
  rwa [show u j - 1 + k + 1 = u j + k by omega, show u j - 1 + k + 2 = u j + k + 1 by omega,
    show u j - 1 + 1 - k = u j - k by omega] at this

theorem down (r : Runs b k u v) (h : Fixed b k θ) (j : Nat) :
    b (v j + k + 1) = false ∧ b (v j - k) = true ∧ cnt b (v j + k + 1) = cnt b (v j - k) + θ := by
  have g := r.big j; have l := r.le j
  exact down_step h (v j) (by omega) (r.on j _ l (Nat.le_refl _)) (r.off j _ (by omega) (by have := r.gap j; omega))

/-- Shifting a run by `k` to the right lands in another run, and the next one lands in the next one. -/
theorem shift_step (r : Runs b k u v) (h : Fixed b k θ) (i j : Nat) (h1 : u i ≤ u j + k) (h2 : u j + k ≤ v i) :
    u (i+1) ≤ u (j+1) + k ∧ u (j+1) + k ≤ v (i+1) ∧ v i ≤ v j + k ∧ v j + k + 1 < u (i+1) := by
  have lj := r.le j; have gj := r.gap j; have gi := r.gap i; have li := r.le (i+1)
  have dj := (r.down h j).1
  have a : v i ≤ v j + k := by
    apply Classical.byContradiction; intro c
    have := r.on i (v j + k + 1) (by omega) (by omega); simp [this] at dj
  have bb : v j + k + 1 < u (i+1) := by
    apply Classical.byContradiction; intro c
    have e : u (i+1) ≠ v j + k + 1 := by
      intro e; have := r.on (i+1) (u (i+1)) (Nat.le_refl _) li; rw [e] at this; simp [this] at dj
    have := r.on j (u (i+1) - 1 - k) (by omega) (by omega)
    have w := (r.up h (i+1)).2.1; simp [this] at w
  have t := (r.up h (j+1)).1
  have cc : u (i+1) ≤ u (j+1) + k := by
    apply Classical.byContradiction; intro c
    have := r.off i (u (j+1) + k) (by omega) (by omega); simp [this] at t
  refine ⟨cc, ?_, a, bb⟩
  apply Classical.byContradiction; intro c
  have q := (r.down h (i+1)).2.1
  have w := (r.up h (i+1)).2.1
  have z : v (i+1) - k ≤ v j := by
    apply Classical.byContradiction; intro c'
    have := r.off j (v (i+1) - k) (by omega) (by omega); simp [this] at q
  have := r.on j (u (i+1) - 1 - k) (by omega) (by omega)
  simp [this] at w

theorem shift (r : Runs b k u v) (h : Fixed b k θ) (hθ : θ ≤ k) :
    ∃ m, 1 ≤ m ∧ ∀ j, u (j+m) ≤ u j + k ∧ u j + k ≤ v (j+m) ∧ v (j+m) ≤ v j + k ∧ v j + k + 1 < u (j+m+1) := by
  obtain ⟨m, _, h1, h2⟩ := r.locate 0 (u 0 + k) (by omega)
  have h3 : u 0 + k ≤ v m := by
    apply Classical.byContradiction; intro c
    have := r.off m _ (by omega) h2; have t := (r.up h 0).1; simp [this] at t
  have key : ∀ j, u (j+m) ≤ u j + k ∧ u j + k ≤ v (j+m) := by
    intro j
    induction j with
    | zero => simpa using ⟨h1, h3⟩
    | succ j ih =>
      have := r.shift_step h (j+m) j ih.1 ih.2
      rw [show j + 1 + m = j + m + 1 by omega]; exact ⟨this.1, this.2.1⟩
  refine ⟨m, ?_, fun j => ?_⟩
  · apply Classical.byContradiction; intro c
    have m0 : m = 0 := by omega
    subst m0
    have e := (r.up h 0).2.2.2
    have g := r.start
    have t := cnt_true b (u 0) (u 0 + k) (by omega) (fun i a c => r.on 0 i a (by omega))
    have mono : cnt b (u 0 - 1 - k) ≤ cnt b (u 0) := by
      have : ∀ a t, cnt b a ≤ cnt b (a+t) := by
        intro a t; induction t with
        | zero => exact Nat.le_refl _
        | succ t ih => rw [← Nat.add_assoc]; simp only [cnt]; omega
      have := this (u 0 - 1 - k) (k+1); rwa [show u 0 - 1 - k + (k+1) = u 0 by omega] at this
    omega
  · have := r.shift_step h (j+m) j (key j).1 (key j).2
    exact ⟨(key j).1, (key j).2, this.2.2.1, this.2.2.2⟩

theorem cnt_run (r : Runs b k u v) (j x : Nat) (h1 : u j ≤ x) (h2 : x ≤ v j + 1) : cnt b x = cnt b (u j) + (x - u j) :=
  cnt_true b (u j) x h1 (fun i a c => r.on j i a (by omega))

theorem cnt_gap (r : Runs b k u v) (j x : Nat) (h1 : v j < x) (h2 : x ≤ u (j+1)) : cnt b (u (j+1)) = cnt b x :=
  cnt_false b x _ h2 (fun i a c => r.off j i (by omega) c)

end Runs

/-- A sequence whose `m`-differences are `(2m+1)`-periodic has constant `m(2m+1)`-differences. -/
theorem const_diff (x : Nat → Int) (m j0 : Nat)
    (h : ∀ j, j0 ≤ j → x (j + m + (2*m+1)) - x (j + (2*m+1)) = x (j + m) - x j) :
    ∀ j, j0 ≤ j → x (j + m * (2*m+1)) - x j = x (j0 + m * (2*m+1)) - x j0 := by
  have a : ∀ t j, j0 ≤ j → x (j + m + t * (2*m+1)) - x (j + t * (2*m+1)) = x (j+m) - x j := by
    intro t
    induction t with
    | zero => intro j _; simp
    | succ t ih =>
      intro j hj
      have h1 := h (j + t * (2*m+1)) (by omega)
      have h2 := ih j hj
      rw [show j + m + (t+1) * (2*m+1) = j + t * (2*m+1) + m + (2*m+1) by rw [Nat.succ_mul]; omega,
        show j + (t+1) * (2*m+1) = j + t * (2*m+1) + (2*m+1) by rw [Nat.succ_mul]; omega, h1,
        show j + t * (2*m+1) + m = j + m + t * (2*m+1) by omega]; exact h2
  have c : ∀ t j, j0 ≤ j → x (j + (2*m+1) + t * m) - x (j + t * m) = x (j + (2*m+1)) - x j := by
    intro t
    induction t with
    | zero => intro j _; simp
    | succ t ih =>
      intro j hj
      have h1 := h (j + t * m) (by omega)
      have h2 := ih j hj
      rw [show j + (2*m+1) + (t+1) * m = j + t * m + m + (2*m+1) by rw [Nat.succ_mul t m]; omega,
        show j + (t+1) * m = j + t * m + m by rw [Nat.succ_mul t m]; omega]
      rw [show j + (2*m+1) + t * m = j + t * m + (2*m+1) by omega] at h2
      omega
  have s : ∀ j, j0 ≤ j → x (j + 1 + m * (2*m+1)) - x (j+1) = x (j + m * (2*m+1)) - x j := by
    intro j hj
    have a1 := a m (j+1) (by omega)
    have a2 := a m (j+1+m) (by omega)
    have c1 := c (2*m+1) j hj
    rw [Nat.mul_comm (2*m+1) m] at c1
    rw [show j + 1 + m + m + m * (2*m+1) = j + (2*m+1) + m * (2*m+1) by omega,
      show j + 1 + m + m = j + (2*m+1) by omega] at a2
    omega
  intro j hj
  obtain ⟨t, rfl⟩ : ∃ t, j = j0 + t := ⟨j - j0, by omega⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    have := s (j0 + t) (by omega); have := ih (by omega)
    rw [show j0 + (t+1) = j0 + t + 1 by omega]; omega

/-- A threshold word with infinitely many runs is eventually periodic with a short period. -/
theorem short_period {b : Nat → Bool} {k θ : Nat} {u v : Nat → Nat} (r : Runs b k u v) (h : Fixed b k θ)
    (hθ : θ ≤ k) : ∃ D x0, 1 ≤ D ∧ D ≤ k * (k+1) ∧ ∀ x, x0 ≤ x → b (x + D) = b x := by
  obtain ⟨m, hm, H⟩ := r.shift h hθ
  let c : Nat → Nat := fun j => cnt b (u j)
  have cs : ∀ j, c (j+1) = c j + (v j + 1 - u j) := by
    intro j
    have e1 := r.cnt_run j (v j + 1) (by have := r.le j; omega) (Nat.le_refl _)
    have e2 := r.cnt_gap j (v j + 1) (by omega) (by have := r.gap j; omega)
    show cnt b (u (j+1)) = cnt b (u j) + _; omega
  have U : ∀ j, 1 ≤ j → c (j+m+m) + (u (j+m) + k + 1) = c j + θ + u (j+m+m) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e := (r.up h (i+1+m)).2.2.1
    have a := H (i+1+m); have a' := H (i+1); have p := H i
    have q := r.cnt_run (i+1+m+m) (u (i+1+m) + k + 1) (by omega) (by omega)
    rw [show i + m + 1 = i + 1 + m by omega] at p
    have g := r.cnt_gap i (u (i+1+m) - k) (by omega) (by omega)
    show cnt b (u (i+1+m+m)) + _ = cnt b (u (i+1)) + _ + _
    omega
  have V : ∀ j, c (j+m+m+1) + (k + u j) = c j + θ + v (j+m) := by
    intro j
    have e := (r.down h (j+m)).2.2
    have a := H (j+m); have a' := H j
    have g := r.cnt_gap (j+m+m) (v (j+m) + k + 1) (by omega) (by omega)
    have q := r.cnt_run j (v (j+m) - k) (by omega) (by omega)
    show cnt b (u (j+m+m+1)) + _ = cnt b (u j) + _ + _
    omega
  -- the `m`-differences of `c` are periodic
  have hc : ∀ j, 1 ≤ j → (c (j + m + (2*m+1)) : Int) - c (j + (2*m+1)) = c (j+m) - c j := by
    intro j hj
    have a := U j hj
    have e := V (j+m)
    have f := cs (j+m+m)
    have l := r.le (j+m+m)
    rw [show j + m + (2*m+1) = j+m+m+m+1 by omega, show j + (2*m+1) = j+m+m+1 by omega]
    omega
  have hu : ∀ j, 1 + m ≤ j → (u (j + m + (2*m+1)) : Int) - u (j + (2*m+1)) = u (j+m) - u j := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + m := ⟨j - m, by omega⟩
    have a := U i (by omega)
    have a' := U (i + (2*m+1)) (by omega)
    have e := hc i (by omega)
    have e' := hc (i+m) (by omega)
    rw [show i + (2*m+1) + m + m = i + m + m + (2*m+1) by omega, show i + (2*m+1) + m = i + m + (2*m+1) by omega] at a'
    omega
  have Kc := const_diff (fun j => (c j : Int)) m 1 hc
  have Ku := const_diff (fun j => (u j : Int)) m (1+m) hu
  generalize hM : m * (2*m+1) = M at Kc Ku
  have M1 : 1 ≤ M := by rw [← hM]; exact Nat.mul_pos hm (by omega)
  let j0 := 1 + m
  have dpos : u j0 + 2 * M ≤ u (j0 + M) := r.ge j0 M
  have m2 : 2 * m ≤ k := by have := r.ge 0 m; have := (H 0).1; omega
  have up : ∀ t j, u (j + t * m) ≤ u j + t * k := by
    intro t
    induction t with
    | zero => intro j; simp
    | succ t ih =>
      intro j
      have a := ih j; have e := (H (j + t*m)).1
      rw [show j + (t+1)*m = j + t*m + m by rw [Nat.succ_mul]; omega, Nat.succ_mul]; omega
  have dle : u (j0 + M) ≤ u j0 + (k+1) * k := by
    have a := up (2*m+1) j0
    rw [Nat.mul_comm (2*m+1) m, hM] at a
    have : (2*m+1) * k ≤ (k+1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  refine ⟨u (j0 + M) - u j0, u j0, by omega, by rw [Nat.mul_comm k]; omega, ?_⟩
  intro x hx
  obtain ⟨i, hi, i1, i2⟩ := r.locate j0 x hx
  have hu1 : u (i + M) = u i + (u (j0 + M) - u j0) := by
    have := Ku i hi
    show _ = _ + (u (1+m+M) - u (1+m)); have : u (1+m) ≤ u (1+m+M) := by have := r.ge (1+m) M; omega
    omega
  have hu2 : u (i + 1 + M) = u (i+1) + (u (j0 + M) - u j0) := by
    have := Ku (i+1) (by omega)
    show _ = _ + (u (1+m+M) - u (1+m)); have : u (1+m) ≤ u (1+m+M) := by have := r.ge (1+m) M; omega
    omega
  have hv : v (i + M) = v i + (u (j0 + M) - u j0) := by
    have a := Kc i (by omega); have a' := Kc (i+1) (by omega)
    have e := cs i; have e' := cs (i+M); have := r.le i; have := r.le (i+M)
    rw [show i + 1 + M = i + M + 1 by omega] at a'
    omega
  by_cases g : x ≤ v i
  · rw [r.on i x i1 g]; exact r.on (i+M) _ (by omega) (by omega)
  · rw [r.off i x (by omega) i2]
    exact r.off (i+M) _ (by omega) (by rw [show i + M + 1 = i + 1 + M by omega]; omega)

end BanLinial
