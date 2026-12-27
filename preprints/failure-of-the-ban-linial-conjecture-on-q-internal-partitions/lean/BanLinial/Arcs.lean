import BanLinial.Main

/-!
The graphs of arcs. The vertices lie on a circle of length `P q`; the closed neighbourhood of a vertex
at position `y` is the arc of `W` vertices that starts `f (y mod P)` places before it. Whether such a
graph has a partition is a question about words that obey a local rule.
-/

namespace BanLinial

/-- `b` lies on the arc of `a`. -/
def arc (P W : Nat) (f : Nat → Nat) (N a b : Nat) : Bool := decide (((b + N - a) % N + f (a % P)) % N < W)

/-- The finite condition that makes the arc relation symmetric and joins consecutive vertices. -/
def Good (P W : Nat) (f : Nat → Nat) : Prop :=
  ∀ r, r < P → f r + 1 < W ∧ ∀ e, e < W → 0 < e → (e + f r < W ↔ e ≤ f ((r + e) % P))

theorem arc_symm {P W : Nat} {f : Nat → Nat} (hP : 0 < P) (g : Good P W f) {q a b : Nat} (hN : 2 * W ≤ P * q)
    (ha : a < P * q) (hb : b < P * q) (hab : a < b) : arc P W f (P * q) a b = arc P W f (P * q) b a := by
  generalize hNN : P * q = N at *
  have fa := g (a % P) (Nat.mod_lt _ hP)
  have fb := g (b % P) (Nat.mod_lt _ hP)
  have d1 : (b + N - a) % N = b - a := by
    rw [show b + N - a = (b - a) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have d2 : (a + N - b) % N = N - (b - a) := by
    rw [show a + N - b = N - (b - a) by omega, Nat.mod_eq_of_lt (by omega)]
  have e1 : (a % P + (b - a)) % P = b % P := by
    rw [Nat.mod_add_mod]; congr 1; omega
  have e2 : (b % P + (N - (b - a))) % P = a % P := by
    rw [Nat.mod_add_mod, show b + (N - (b - a)) = a + N by omega, ← hNN, Nat.add_mul_mod_self_left]
  have c1 := fa.2 (b - a)
  have c2 := fb.2 (N - (b - a))
  rw [e1] at c1
  rw [e2] at c2
  have w1 := fa.1
  have w2 := fb.1
  unfold arc
  rw [d1, d2]
  have m : ∀ v, v < 2 * N → (v % N < W ↔ v < W ∨ N ≤ v ∧ v < N + W) := by
    intro v hv
    by_cases c : v < N
    · rw [Nat.mod_eq_of_lt c]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have m1 := m (b - a + f (a % P)) (by omega)
  have m2 := m (N - (b - a) + f (b % P)) (by omega)
  simp only [decide_eq_decide]
  rw [m1, m2]
  by_cases k1 : b - a < W
  · have := c1 k1 (by omega); omega
  · by_cases k2 : N - (b - a) < W
    · have := c2 k2 (by omega); omega
    · omega

/-- The graph on a circle of `N` vertices given by the arcs. -/
def arcGraph (P W : Nat) (f : Nat → Nat) (N : Nat) : Graph N where
  adj x y := decide (x ≠ y) && (arc P W f N x.val y.val || arc P W f N y.val x.val)
  symm x y := by rw [Bool.or_comm]; congr 1; simp [eq_comm]
  irrefl x := by simp

theorem arc_adj {P W : Nat} {f : Nat → Nat} (hP : 0 < P) (g : Good P W f) {q : Nat} (hN : 2 * W ≤ P * q)
    (x y : Fin (P * q)) : (arcGraph P W f (P * q)).adj x y = (decide (x ≠ y) && arc P W f (P * q) x.val y.val) := by
  by_cases h : x = y
  · simp [arcGraph, h]
  · have hv : x.val ≠ y.val := fun e => h (Fin.ext e)
    have : arc P W f (P * q) y.val x.val = arc P W f (P * q) x.val y.val := by
      rcases Nat.lt_or_ge x.val y.val with c | c
      · exact (arc_symm hP g hN x.isLt y.isLt c).symm
      · exact arc_symm hP g hN y.isLt x.isLt (by omega)
    simp [arcGraph, this]

theorem arc_window {P W : Nat} {f : Nat → Nat} {q i j : Nat} (hN : 0 < P * q)
    (hi : f (i % P) ≤ i) (hj : j < P * q) :
    arc P W f (P * q) (i % (P * q)) ((i - f (i % P) + j) % (P * q)) = decide (j < W)  := by
  unfold arc
  rw [Nat.mod_mul_right_mod]
  by_cases c : i ≤ i - f (i % P) + j + P * q
  · rw [dmod hN c, Nat.mod_add_mod,
      show i - f (i % P) + j + P * q - i + f (i % P) = j + P * q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · -- a long offset: move the window by enough periods
    have big : f (i % P) ≤ P * q * f (i % P) := Nat.le_mul_of_pos_left _ hN
    have e : (i - f (i % P) + j) % (P * q) = (i - f (i % P) + j + P * q * f (i % P)) % (P * q) := by
      rw [Nat.add_mul_mod_self_left]
    rw [e, dmod hN (by omega), Nat.mod_add_mod,
      show i - f (i % P) + j + P * q * f (i % P) + P * q - i + f (i % P) = (j + P * q * f (i % P)) + P * q by omega,
      Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem arc_count {P W : Nat} {f : Nat → Nat} (hP : 0 < P) (g : Good P W f) {q : Nat} (hN : 2 * W ≤ P * q)
    (h0 : 0 < P * q) (p : Fin (P * q) → Bool) (i : Nat) (hi : f (i % P) ≤ i) (x : Fin (P * q)) (hx : x.val = i % (P * q)) :
    cnt (ext h0 p) (i - f (i % P)) + ((arcGraph P W f (P * q)).deg p x + (if p x = true then 1 else 0))
      = cnt (ext h0 p) (i - f (i % P) + W) := by
  let F : Nat → Bool := fun y => arc P W f (P * q) (i % (P * q)) (y % (P * q)) && ext h0 p y
  have hF : ∀ y, F (y + P * q) = F y := by intro y; simp [F, ext, Nat.add_mod_right]
  have h1 : (arcGraph P W f (P * q)).deg p x + (if p x = true then 1 else 0) = cnt F (P * q) := by
    unfold Graph.deg
    rw [countP_finRange]
    have := cnt_remove (lift fun y : Fin (P*q) => arc P W f (P * q) x.val y.val && p y)
      (lift fun y => (arcGraph P W f (P * q)).adj x y && p y) x.val (by simp [lift, arcGraph])
      (by intro j hj
          by_cases c : j < P * q
          · have : x ≠ ⟨j, c⟩ := by intro e; apply hj; rw [e]
            simp [lift, arc_adj hP g hN, c, this]
          · simp [lift, c]) (P * q)
    have nx : arc P W f (P * q) x.val x.val = true := by
      have := (g (x.val % P) (Nat.mod_lt _ hP)).1
      simp only [arc, Nat.add_sub_cancel_left, Nat.mod_self, Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
    simp only [lift, x.isLt, dif_pos, nx, Bool.true_and, true_and] at this
    rw [← this]
    apply cnt_congr
    intro y hy
    simp [F, ext, lift, hy, hx, Nat.mod_eq_of_lt hy]
  rw [h1]
  have h2 := cnt_window hF (i - f (i % P))
  rw [cnt_add] at h2
  have h3 : cnt (fun j => F (i - f (i % P) + j)) (P * q) = cnt (fun j => ext h0 p (i - f (i % P) + j)) W := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show W ≤ P * q by omega)
    have val : ∀ j, j < P * q → F (i - f (i % P) + j) = (decide (j < W) && ext h0 p (i - f (i % P) + j)) := by
      intro j hj
      simp only [F]
      rw [arc_window h0 hi hj]
    refine (congrArg (cnt fun j => F (i - f (i % P) + j)) hc).trans ?_
    rw [cnt_add]
    have z : cnt (fun j => F (i - f (i % P) + (W + j))) c = 0 := by
      rw [cnt_false _ 0 _ (by omega)]
      · rfl
      · intro j _ hj; rw [val _ (by omega)]; simp; intro h; omega
    rw [z, Nat.add_zero]
    apply cnt_congr; intro j hj
    rw [val j (by omega)]; simp [hj]
  rw [cnt_add _ (i - f (i % P)) W, ← h3]
  omega

theorem arc_regular {P W : Nat} {f : Nat → Nat} (hP : 0 < P) (g : Good P W f) {q : Nat} (hN : 2 * W ≤ P * q)
    (h0 : 0 < P * q) : (arcGraph P W f (P * q)).Regular (W - 1) := by
  intro x
  have fx := (g (x.val % P) (Nat.mod_lt _ hP)).1
  have e0 : (x.val + P * q) % P = x.val % P := Nat.add_mul_mod_self_left _ _ _
  have h := arc_count hP g hN h0 (fun _ => true) (x.val + P * q) (by rw [e0]; omega) x
    (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])
  have e : ∀ m, cnt (ext h0 fun _ => true) m = m := by
    intro m; rw [cnt_true _ 0 m (by omega) (by simp [ext])]; simp [cnt]
  rw [e, e] at h
  simp only [if_true] at h
  omega

theorem arc_connected {P W : Nat} {f : Nat → Nat} (hP : 0 < P) (g : Good P W f) {q : Nat} (hN : 2 * W ≤ P * q)
    (h0 : 0 < P * q) : (arcGraph P W f (P * q)).Connected := by
  have key : ∀ i (h : i < P * q), (arcGraph P W f (P * q)).Reach ⟨0, h0⟩ ⟨i, h⟩ := by
    intro i
    induction i with
    | zero => intro h; exact .refl _
    | succ i ih =>
      intro h
      refine .step (ih (by omega)) ?_
      have := (g (i % P) (Nat.mod_lt _ hP)).1
      rw [arc_adj hP g hN]
      have c : arc P W f (P * q) i (i + 1) = true := by
        unfold arc
        rw [show i + 1 + P * q - i = 1 + P * q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (a := 1) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        simp; omega
      simp [c]
  intro x y
  exact (key x.val x.isLt).symm.trans (key y.val y.isLt)

/-! ### The rule for words -/

/-- The rule on the line: the letter at offset `e` of the window that starts at `x`. -/
def Rule (P W θ : Nat) (T : List (List Nat)) (b : Nat → Bool) : Prop :=
  ∀ x, W ≤ x → ∀ e, e ∈ T.getD (x % P) [] → e < W ∧ (b (x + e) = true ↔ cnt b x + θ ≤ cnt b (x + W))

/-- The table lists offsets of vertices whose arc is the window. -/
def Table (P W : Nat) (f : Nat → Nat) (T : List (List Nat)) : Prop :=
  ∀ r, r < P → ∀ e, e ∈ T.getD r [] → e < W ∧ f ((r + e) % P) = e

/-- Offsets of the vertices whose arc starts at residue `r`. -/
def table (P W : Nat) (f : Nat → Nat) : List (List Nat) :=
  (List.range P).map fun r => (List.range W).filter fun e => f ((r + e) % P) == e

end BanLinial
