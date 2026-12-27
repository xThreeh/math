import BanLinial.Words

/-!
Regular graphs of arbitrarily large order without a `q`-internal partition, `q = s / d`.

The graph is the `k`-th power of a cycle in which every vertex is replaced by a clique of `t`
vertices; it is `d`-regular with `d + 1 = t (2k + 1)`.
-/

namespace BanLinial

/-- Finite simple graphs on `n` vertices. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ x y, adj x y = adj y x
  irrefl : ∀ x, adj x x = false

/-- Number of neighbours of `x` in the set `p`. -/
def Graph.deg {n} (G : Graph n) (p : Fin n → Bool) (x : Fin n) : Nat :=
  (List.finRange n).countP (fun y => G.adj x y && p y)

def Graph.Regular {n} (G : Graph n) (d : Nat) : Prop := ∀ x, G.deg (fun _ => true) x = d

inductive Graph.Reach {n} (G : Graph n) : Fin n → Fin n → Prop
  | refl (x) : Graph.Reach G x x
  | step {x y z} : Graph.Reach G x y → G.adj y z = true → Graph.Reach G x z

def Graph.Connected {n} (G : Graph n) : Prop := ∀ x y, G.Reach x y

/-- In a `d`-regular graph, the partition `(p, not p)` is `(s/d)`-internal: both parts are nonempty,
each vertex of `p` has at least `s` neighbours in `p`, and each vertex outside `p` has at least
`d - s` neighbours outside `p`. -/
def Graph.Internal {n} (G : Graph n) (d s : Nat) (p : Fin n → Bool) : Prop :=
  (∃ x, p x = true) ∧ (∃ x, p x = false) ∧
  (∀ x, p x = true → s ≤ G.deg p x) ∧ (∀ x, p x = false → d - s ≤ G.deg (fun y => !p y) x)

/-! ### Counting -/

theorem cnt_congr {p q : Nat → Bool} : ∀ n, (∀ i, i < n → p i = q i) → cnt p n = cnt q n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; simp only [cnt]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem cnt_add (p : Nat → Bool) (a : Nat) : ∀ m, cnt p (a + m) = cnt p a + cnt (fun i => p (a + i)) m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc]; simp only [cnt]; omega

def lift {n : Nat} (f : Fin n → Bool) (i : Nat) : Bool := if h : i < n then f ⟨i, h⟩ else false

theorem countP_finRange : ∀ {n : Nat} (f : Fin n → Bool), (List.finRange n).countP f = cnt (lift f) n := by
  intro n
  induction n with
  | zero => intro f; simp [cnt]
  | succ n ih =>
    intro f
    rw [List.finRange_succ_last, List.countP_append, List.countP_map, ih]
    simp only [cnt]
    congr 1
    · apply cnt_congr; intro i hi; simp [lift, hi, Nat.lt_succ_of_lt hi, Function.comp]
    · simp [lift, List.countP_cons, Fin.last]

/-- A periodic word has the same count on every window of one period. -/
theorem cnt_window {p : Nat → Bool} {n : Nat} (h : ∀ i, p (i + n) = p i) :
    ∀ a, cnt p (a + n) = cnt p a + cnt p n := by
  intro a
  induction a with
  | zero => simp [cnt]
  | succ a ih => rw [show a + 1 + n = (a + n) + 1 by omega]; simp only [cnt]; rw [ih, h a]; omega

theorem cnt_remove (f g : Nat → Bool) (x : Nat) (hg : g x = false) (e : ∀ i, i ≠ x → g i = f i) :
    ∀ m, cnt f m = cnt g m + (if x < m ∧ f x = true then 1 else 0) := by
  intro m
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    simp only [cnt]
    by_cases c : m = x
    · subst c; rw [ih, hg]; cases f m <;> simp
    · rw [ih, e m c]
      have : (x < m + 1 ∧ f x = true) ↔ (x < m ∧ f x = true) := by constructor <;> (rintro ⟨a, b⟩; exact ⟨by omega, b⟩)
      simp only [this]; omega

theorem cnt_split (f p : Nat → Bool) : ∀ m, cnt (fun i => f i && p i) m + cnt (fun i => f i && !p i) m = cnt f m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cnt]
    by_cases hf : f m = true <;> by_cases hp : p m = true <;> simp [hf, hp] <;> omega

theorem cnt_blocks (q : Nat → Bool) (t : Nat) (ht : 1 ≤ t) : ∀ m, cnt (fun i => q (i / t)) (t * m) = t * cnt q m := by
  intro m
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [Nat.mul_succ, cnt_add, ih]
    have : cnt (fun i => q ((t * m + i) / t)) t = cnt (fun _ => q m) t := by
      apply cnt_congr; intro i hi
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; simp
    rw [this]; simp only [cnt]
    cases hq : q m
    · rw [cnt_false _ 0 t (by omega) (by simp)]; simp [cnt]
    · rw [cnt_true _ 0 t (by omega) (by simp)]; simp [cnt, Nat.mul_succ]

/-! ### The graph -/

/-- Circular distance at most `k` between classes `a, b < n`. -/
def near (n k a b : Nat) : Bool := decide ((b + n - a) % n ≤ k) || decide ((a + n - b) % n ≤ k)

theorem near_symm (n k a b) : near n k a b = near n k b a := by simp [near, Bool.or_comm]

theorem dmod {n x y : Nat} (hn : 0 < n) (h : y ≤ x + n) : (x % n + n - y % n) % n = (x + n - y) % n := by
  have ex := Nat.div_add_mod x n
  have ey := Nat.div_add_mod y n
  have lx := Nat.mod_lt x hn
  have ly := Nat.mod_lt y hn
  have hq : y / n ≤ x / n + 1 := by
    have := Nat.div_le_div_right (c := n) h
    rwa [Nat.add_div_right _ hn] at this
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hq
  have key : (x + n - y) + n = (x % n + n - y % n) + n * c := by
    have e : n * (x / n + 1) = n * (y / n) + n * c := by rw [hc, Nat.mul_add]
    rw [Nat.mul_succ] at e
    omega
  rw [← Nat.add_mod_right (x + n - y) n, key, Nat.add_mul_mod_self_left]

/-- Read from `i - k` on, the classes near class `i` are exactly the first `2k + 1`. -/
theorem near_window {n k i j : Nat} (hn : 2 * k + 1 ≤ n) (hi : k ≤ i) (hj : j < n) :
    near n k (i % n) ((i - k + j) % n) = decide (j ≤ 2 * k) := by
  have n0 : 0 < n := by omega
  unfold near
  rw [dmod n0 (by omega), dmod n0 (by omega)]
  by_cases c : k ≤ j
  · have e1 : i - k + j + n - i = (j - k) + n := by omega
    rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (show j - k < n by omega)]
    by_cases c0 : j = k
    · subst c0; simp; omega
    · rw [Nat.mod_eq_of_lt (show i + n - (i - k + j) < n by omega)]
      have : ¬ (i + n - (i - k + j) ≤ k) := by omega
      simp [this]; omega
  · have e2 : i + n - (i - k + j) = (k - j) + n := by omega
    rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (show k - j < n by omega)]
    have : k - j ≤ k := by omega
    have : j ≤ 2 * k := by omega
    simp [*]

/-- The `k`-th power of the cycle of length `n`, each vertex replaced by a clique of size `t`. -/
def blowup (n k t : Nat) : Graph (t * n) where
  adj x y := decide (x ≠ y) && near n k (x.val / t) (y.val / t)
  symm x y := by rw [near_symm]; congr 1; simp [eq_comm]
  irrefl x := by simp

theorem div_lt {n t : Nat} {x : Nat} (h : x < t * n) : x / t < n := Nat.div_lt_of_lt_mul h

/-- Periodic extension of a set of vertices. -/
def ext {N : Nat} (hN : 0 < N) (p : Fin N → Bool) (i : Nat) : Bool := p ⟨i % N, Nat.mod_lt _ hN⟩

theorem mod_div {t n i : Nat} : (i % (t * n)) / t = (i / t) % n := by
  rw [Nat.mod_mul_right_div_self]

/-- Closed neighbourhoods are windows of the periodic extension. -/
theorem closed_count {n k t : Nat} (hn : 2 * k + 1 ≤ n) (ht : 1 ≤ t) (hN : 0 < t * n)
    (p : Fin (t * n) → Bool) (i : Nat) (hi : k ≤ i) (x : Fin (t * n)) (hx : x.val / t = i % n) :
    cnt (ext hN p) (t * (i - k)) + ((blowup n k t).deg p x + (if p x = true then 1 else 0))
      = cnt (ext hN p) (t * (i + k + 1)) := by
  let F : Nat → Bool := fun y => near n k (i % n) ((y / t) % n) && ext hN p y
  have hF : ∀ y, F (y + t * n) = F y := by
    intro y; simp only [F, ext]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mod_right]
    simp [Nat.add_mod_right]
  have h1 : (blowup n k t).deg p x + (if p x = true then 1 else 0) = cnt F (t * n) := by
    unfold Graph.deg
    rw [countP_finRange]
    have := cnt_remove (lift fun y : Fin (t*n) => near n k (x.val / t) (y.val / t) && p y)
      (lift fun y => (blowup n k t).adj x y && p y) x.val (by simp [lift, blowup])
      (by intro j hj
          by_cases c : j < t * n
          · have : x ≠ ⟨j, c⟩ := by intro e; apply hj; rw [e]
            simp [lift, blowup, c, this]
          · simp [lift, c]) (t * n)
    have nx : near n k (x.val / t) (x.val / t) = true := by
      simp [near]
    simp only [lift, x.isLt, dif_pos, nx, Bool.true_and, true_and] at this
    rw [← this]
    apply cnt_congr
    intro y hy
    have e : (y / t) % n = y / t := Nat.mod_eq_of_lt (div_lt hy)
    simp [F, ext, lift, hy, hx, e, Nat.mod_eq_of_lt hy]
  rw [h1]
  have h2 := cnt_window hF (t * (i - k))
  rw [cnt_add] at h2
  have h3 : cnt (fun j => F (t * (i - k) + j)) (t * n) = cnt (fun j => ext hN p (t * (i - k) + j)) (t * (2 * k + 1)) := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hn
    have val : ∀ j, j < t * n → F (t * (i-k) + j) = (decide (j / t ≤ 2 * k) && ext hN p (t * (i-k) + j)) := by
      intro j hj
      simp only [F]
      rw [Nat.mul_add_div (by omega), near_window hn hi (div_lt hj)]
    have tn : t * n = t * (2 * k + 1) + t * c := by rw [hc, Nat.mul_add]
    refine (congrArg (cnt fun j => F (t * (i - k) + j)) tn).trans ?_
    rw [cnt_add]
    have z : cnt (fun j => F (t * (i - k) + (t * (2 * k + 1) + j))) (t * c) = 0 := by
      rw [cnt_false _ 0 _ (by omega)]
      · rfl
      · intro j _ hj
        rw [val _ (by omega), Nat.mul_add_div (by omega)]
        have := Nat.zero_le (j / t)
        have : ¬ (2 * k + 1 + j / t ≤ 2 * k) := by omega
        simp [this]
    rw [z, Nat.add_zero]
    apply cnt_congr; intro j hj
    have lt : j < t * n := Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left t hn)
    rw [val j lt]
    have : j / t ≤ 2 * k := by have := Nat.div_lt_of_lt_mul hj; omega
    simp [this]
  have h4 : t * (i + k + 1) = t * (i - k) + t * (2 * k + 1) := by rw [← Nat.mul_add]; congr 1; omega
  rw [h4, cnt_add _ (t * (i-k)) (t * (2*k+1)), ← h3]
  omega

theorem blowup_regular {n k t : Nat} (hn : 2 * k + 1 ≤ n) (ht : 1 ≤ t) :
    (blowup n k t).Regular (t * (2 * k + 1) - 1) := by
  intro x
  have hN : 0 < t * n := Nat.mul_pos ht (by omega)
  have lx := div_lt x.isLt
  have l0 := Nat.zero_le (x.val / t)
  have h := closed_count hn ht hN (fun _ => true) (x.val / t + n) (by omega) x
    (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt lx])
  have e : ∀ m, cnt (ext hN fun _ => true) m = m := by
    intro m; rw [cnt_true _ 0 m (by omega) (by simp [ext])]; simp [cnt]
  rw [e, e, show x.val / t + n + k + 1 = (x.val / t + n - k) + (2 * k + 1) by omega, Nat.mul_add] at h
  simp only [if_true] at h
  omega

theorem Graph.Reach.trans {n} {G : Graph n} {x y z} (a : G.Reach x y) (b : G.Reach y z) : G.Reach x z := by
  induction b with
  | refl => exact a
  | step _ e ih => exact ih.step e

theorem Graph.Reach.symm {n} {G : Graph n} {x y} (a : G.Reach x y) : G.Reach y x := by
  induction a with
  | refl => exact .refl _
  | step _ e ih => exact Graph.Reach.trans (.step (.refl _) (by rw [G.symm]; exact e)) ih

theorem blowup_connected {n k t : Nat} (hn : 2 * k + 1 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    (blowup n k t).Connected := by
  have hN : 0 < t * n := Nat.mul_pos ht (by omega)
  have key : ∀ i (h : i < t * n), (blowup n k t).Reach ⟨0, hN⟩ ⟨i, h⟩ := by
    intro i
    induction i with
    | zero => intro h; exact .refl _
    | succ i ih =>
      intro h
      refine .step (ih (by omega)) ?_
      have a : i / t ≤ (i + 1) / t := Nat.div_le_div_right (by omega)
      have b : (i + 1) / t ≤ i / t + 1 := by
        have := Nat.div_le_div_right (c := t) (show i + 1 ≤ i + t by omega)
        rwa [Nat.add_div_right _ (by omega)] at this
      have c : ((i + 1) / t + n - i / t) % n ≤ k := by
        rw [show (i + 1) / t + n - i / t = ((i + 1) / t - i / t) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      simp [blowup, near, c]
  intro x y
  exact (key x.val x.isLt).symm.trans (key y.val y.isLt)

/-! ### Runs of a word that keeps changing -/

theorem least (P : Nat → Prop) : ∀ m z, P (z + m) → ∃ y, z ≤ y ∧ P y ∧ ∀ i, z ≤ i → i < y → ¬ P i := by
  intro m
  induction m with
  | zero => intro z h; exact ⟨z, Nat.le_refl _, h, fun i a b => by omega⟩
  | succ m ih =>
    intro z h
    by_cases c : P z
    · exact ⟨z, Nat.le_refl _, c, fun i a b => by omega⟩
    · obtain ⟨y, a, b, d⟩ := ih (z + 1) (by rwa [show z + 1 + m = z + (m + 1) by omega])
      refine ⟨y, by omega, b, fun i hi hy => ?_⟩
      by_cases e : i = z
      · subst e; exact c
      · exact d i (by omega) hy

theorem exists_runs {b : Nat → Bool} (k : Nat) (ht : ∀ z, ∃ m, b (z + m) = true) (hf : ∀ z, ∃ m, b (z + m) = false) :
    ∃ u v, Runs b k u v := by
  have T : ∀ z, ∃ y, z ≤ y ∧ b y = true ∧ ∀ i, z ≤ i → i < y → ¬ b i = true :=
    fun z => let ⟨m, h⟩ := ht z; least (fun i => b i = true) m z h
  have F : ∀ z, ∃ y, z ≤ y ∧ b y = false ∧ ∀ i, z ≤ i → i < y → ¬ b i = false :=
    fun z => let ⟨m, h⟩ := hf z; least (fun i => b i = false) m z h
  obtain ⟨f, hF⟩ := Classical.axiomOfChoice F
  obtain ⟨g, hG⟩ := Classical.axiomOfChoice T
  let w : Nat → Nat := fun j => Nat.rec (f k) (fun _ z => f (g z)) j
  have wf : ∀ j, b (w j) = false := by
    intro j; cases j with
    | zero => exact (hF k).2.1
    | succ j => exact (hF (g (w j))).2.1
  have ws : ∀ j, w (j + 1) = f (g (w j)) := fun _ => rfl
  have w0 : k ≤ w 0 := (hF k).1
  have lt1 : ∀ j, w j < g (w j) := by
    intro j
    have a := (hG (w j)).1; have c := (hG (w j)).2.1; have d := wf j
    rcases Nat.lt_or_ge (w j) (g (w j)) with h | h
    · exact h
    · have : g (w j) = w j := by omega
      rw [this, d] at c; cases c
  have lt2 : ∀ j, g (w j) < w (j + 1) := by
    intro j
    have a := (hF (g (w j))).1; have c := (hG (w j)).2.1; have d := wf (j + 1)
    rw [← ws] at a
    rcases Nat.lt_or_ge (g (w j)) (w (j+1)) with h | h
    · exact h
    · have : w (j+1) = g (w j) := by omega
      rw [this, c] at d; cases d
  refine ⟨fun j => g (w j), fun j => w (j + 1) - 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := lt1 0; show k + 1 ≤ g (w 0); omega
  · have := lt1 0
    have := (hG (w 0)).2.2 (g (w 0) - 1) (by omega) (by omega)
    simpa using this
  · intro j; have := lt2 j; show g (w j) ≤ w (j+1) - 1; omega
  · intro j; have := lt2 j; have := lt1 (j+1); show w (j+1) - 1 + 2 ≤ g (w (j+1)); omega
  · intro j x h1 h2
    have h1' : g (w j) ≤ x := h1
    have h2' : x ≤ w (j+1) - 1 := h2
    have := lt2 j
    have := (hF (g (w j))).2.2 x h1' (by rw [← ws]; omega)
    simpa using this
  · intro j x h1 h2
    have h1' : w (j+1) - 1 < x := h1
    have h2' : x < g (w (j+1)) := h2
    have := (hG (w (j+1))).2.2 x (by omega) h2'
    simpa using this

/-! ### No partition -/

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem fac_pos : ∀ n, 1 ≤ fac n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.mul_pos (by omega) (fac_pos n)

theorem dvd_fac {D : Nat} (h : 1 ≤ D) : ∀ n, D ≤ n → D ∣ fac n := by
  intro n
  induction n with
  | zero => intro c; omega
  | succ n ih =>
    intro c
    by_cases e : D = n + 1
    · rw [e]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- A word of period `n = c (k(k+1))! + 1` fixed by a threshold rule with `θ ≤ k` is constant. -/
theorem const_word {b : Nat → Bool} {k θ c : Nat} (h : Fixed b k θ) (hθ : θ ≤ k)
    (per : ∀ i, b (i + (c * fac (k * (k + 1)) + 1)) = b i) (x y : Nat) : b x = b y := by
  let n := c * fac (k * (k + 1)) + 1
  have perm : ∀ m i, b (i + m * n) = b i := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [Nat.succ_mul, ← Nat.add_assoc, per, ih]
  by_cases hc : ∃ i j, b i = true ∧ b j = false
  · obtain ⟨i, j, hi, hj⟩ := hc
    have far : ∀ z i, ∃ m, b (z + m) = b i := by
      intro z i
      refine ⟨i + z * n - z, ?_⟩
      have : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
      rw [show z + (i + z * n - z) = i + z * n by omega, perm]
    obtain ⟨u, v, r⟩ := exists_runs (b := b) k (fun z => hi ▸ far z i) (fun z => hj ▸ far z j)
    obtain ⟨D, x0, d1, d2, hD⟩ := short_period r h hθ
    have hDm : ∀ m x, x0 ≤ x → b (x + D * m) = b x := by
      intro m
      induction m with
      | zero => intro x _; simp
      | succ m ih => intro x hx; rw [Nat.mul_succ, ← Nat.add_assoc, hD _ (by omega), ih x hx]
    obtain ⟨e, he⟩ := Nat.dvd_trans (dvd_fac d1 _ d2) (Nat.dvd_mul_left _ c)
    have one : ∀ x, x0 ≤ x → b (x + 1) = b x := by
      intro x hx
      rw [← hDm e (x + 1) (by omega), ← he, show x + 1 + c * fac (k*(k+1)) = x + (c * fac (k*(k+1)) + 1) by omega, per]
    have cst : ∀ m, b (x0 + m) = b x0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [← Nat.add_assoc, one _ (by omega), ih]
    have all : ∀ i, b i = b x0 := by
      intro i
      rw [← perm x0 i]
      have : x0 ≤ x0 * n := Nat.le_mul_of_pos_right x0 (by omega)
      rw [show i + x0 * n = x0 + (i + x0 * n - x0) by omega, cst]
    rw [all x, all y]
  · cases hx : b x <;> cases hy : b y <;> first | rfl | exact absurd ⟨_, _, hx, hy⟩ hc | exact absurd ⟨_, _, hy, hx⟩ hc

theorem deg_compl {n} (G : Graph n) (p : Fin n → Bool) (x) :
    G.deg p x + G.deg (fun y => !p y) x = G.deg (fun _ => true) x := by
  unfold Graph.deg
  rw [countP_finRange, countP_finRange, countP_finRange, ← cnt_split (lift fun y => G.adj x y && true) (lift p)]
  congr 1 <;> (apply cnt_congr; intro i hi; simp [lift, hi])

theorem no_partition {k t s c : Nat} (ht : 1 ≤ t) (hs : s < t * k)
    (hn : 2 * k + 1 ≤ c * fac (k * (k + 1)) + 1) (p) :
    ¬ (blowup (c * fac (k * (k + 1)) + 1) k t).Internal (t * (2 * k + 1) - 1) s p := by
  generalize hnn : c * fac (k * (k + 1)) + 1 = n at p hn
  rintro ⟨⟨x1, h1⟩, ⟨x0, h0⟩, hin, hout⟩
  have hN : 0 < t * n := Nat.mul_pos ht (by omega)
  have reg := blowup_regular (k := k) hn ht
  have sd : s ≤ t * (2 * k + 1) - 1 := by
    have : t * (2 * k + 1) = t * k + t * k + t := by rw [Nat.mul_add, Nat.two_mul, Nat.mul_add]; simp
    omega
  -- membership is decided by the closed neighbourhood
  have rule : ∀ x, p x = true ↔ s + 1 ≤ (blowup n k t).deg p x + (if p x = true then 1 else 0) := by
    intro x
    cases hx : p x
    · have a := hout x hx; have b := deg_compl (blowup n k t) p x; rw [reg x] at b
      simp; omega
    · have a := hin x hx; simp; exact a
  let P := ext hN p
  have loc : ∀ i j, k ≤ i → j / t = i → (P j = true ↔ cnt P (t * (i - k)) + (s + 1) ≤ cnt P (t * (i + k + 1))) := by
    intro i j hi hj
    have h := closed_count hn ht hN p i hi ⟨j % (t * n), Nat.mod_lt _ hN⟩ (by show j % (t*n) / t = _; rw [mod_div, hj])
    have r := rule ⟨j % (t * n), Nat.mod_lt _ hN⟩
    show p _ = true ↔ _
    rw [r]; simp only [P]; omega
  have Pper : ∀ i, P (i + t * n) = P i := by intro i; simp [P, ext]
  have twin : ∀ j, P j = P (t * (j / t)) := by
    have big : ∀ j, k ≤ j / t → P j = P (t * (j / t)) := by
      intro j hj
      have a := loc (j / t) j hj rfl
      have b := loc (j / t) (t * (j / t)) hj (Nat.mul_div_cancel_left _ (by omega))
      have := a.trans b.symm
      cases h : P j <;> cases h' : P (t * (j / t)) <;> simp [h, h'] at this ⊢
    intro j
    have := Nat.zero_le (j / t)
    have := big (j + t * n) (by rw [Nat.add_mul_div_left _ _ (by omega)]; omega)
    rw [Pper, Nat.add_mul_div_left _ _ (by omega), Nat.mul_add, Pper] at this
    exact this
  let q : Nat → Bool := fun i => P (t * i)
  have cq : ∀ m, cnt P (t * m) = t * cnt q m := by
    intro m; rw [← cnt_blocks q t ht m]; exact cnt_congr _ (fun i _ => twin i)
  have fx : Fixed q k (s / t + 1) := by
    intro i hi
    have h := loc i (t * i) hi (Nat.mul_div_cancel_left _ (by omega))
    show P (t * i) = true ↔ _
    rw [h, cq, cq]
    have ds := Nat.div_add_mod s t
    have ms := Nat.mod_lt s (show 0 < t by omega)
    constructor
    · intro a
      rcases Nat.lt_or_ge (cnt q (i + k + 1)) (cnt q (i - k) + (s / t + 1)) with c | c
      · have := Nat.mul_le_mul_left t (show cnt q (i + k + 1) ≤ cnt q (i - k) + s / t by omega)
        rw [Nat.mul_add] at this; omega
      · exact c
    · intro a
      have := Nat.mul_le_mul_left t a
      rw [Nat.mul_add, Nat.mul_add] at this; omega
  have qper : ∀ i, q (i + (c * fac (k * (k + 1)) + 1)) = q i := by
    intro i; rw [hnn]; show P (t * (i + n)) = _; rw [Nat.mul_add, Pper]
  have θk : s / t + 1 ≤ k := by have := Nat.div_lt_of_lt_mul hs; omega
  have cst := const_word fx θk qper
  have val : ∀ x : Fin (t * n), p x = q (x.val / t) := by
    intro x
    show _ = P (t * (x.val / t))
    rw [← twin]; simp [P, ext, Nat.mod_eq_of_lt x.isLt]
  rw [val] at h1 h0
  rw [cst _ (x0.val / t), h0] at h1
  cases h1

theorem Graph.Internal.swap {n} {G : Graph n} {d s p} (hs : s ≤ d) (h : G.Internal d s p) :
    G.Internal d (d - s) (fun y => !p y) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, a, b⟩ := h
  refine ⟨⟨y, by simp [hy]⟩, ⟨x, by simp [hx]⟩, fun z hz => b z (by simpa using hz), fun z hz => ?_⟩
  have := a z (by simpa using hz)
  simpa [show d - (d - s) = s by omega] using this

/-- **Main theorem.** Let `d + 1 = t (2k + 1)` with `t, k ≥ 1`. For every `s ≤ d` with `s < t k` or
`d - s < t k` there are arbitrarily large connected `d`-regular graphs without an
`(s/d)`-internal partition. -/
theorem no_internal_partition (t k s d N : Nat) (ht : 1 ≤ t) (hk : 1 ≤ k) (hd : d + 1 = t * (2 * k + 1))
    (hsd : s ≤ d) (hs : s < t * k ∨ d - s < t * k) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  have d' : d = t * (2 * k + 1) - 1 := by omega
  let c := N + 2 * k
  have hc : c ≤ c * fac (k * (k + 1)) := Nat.le_mul_of_pos_right c (fac_pos _)
  have hn : 2 * k + 1 ≤ c * fac (k * (k + 1)) + 1 := by omega
  refine ⟨t * (c * fac (k * (k + 1)) + 1), ?_, blowup _ k t, ?_, blowup_connected hn hk ht, ?_⟩
  · exact Nat.le_trans (show N ≤ c * fac (k * (k + 1)) + 1 by omega) (Nat.le_mul_of_pos_left _ ht)
  · rw [d']; exact blowup_regular hn ht
  · rintro ⟨p, hp⟩
    rcases hs with h | h
    · rw [d'] at hp; exact no_partition ht h hn p hp
    · have := hp.swap hsd
      rw [d'] at this h; exact no_partition ht h hn _ this

/-- Even degree: only `s = d/2` is left out. -/
theorem even_degree (k s N : Nat) (hk : 1 ≤ k) (hs : s ≤ 2 * k) (hne : s ≠ k) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular (2 * k) ∧ G.Connected ∧ ¬ ∃ p, G.Internal (2 * k) s p :=
  no_internal_partition 1 k s (2 * k) N (by omega) hk (by omega) hs (by omega)

/-- Degree `1` modulo `4`: only `s = (d - 1)/2` and `s = (d + 1)/2` are left out. -/
theorem degree_one_mod_four (k s N : Nat) (hk : 1 ≤ k) (hs : s ≤ 4 * k + 1) (h1 : s ≠ 2 * k) (h2 : s ≠ 2 * k + 1) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular (4 * k + 1) ∧ G.Connected ∧ ¬ ∃ p, G.Internal (4 * k + 1) s p :=
  no_internal_partition 2 k s (4 * k + 1) N (by omega) hk (by omega) hs (by omega)

end BanLinial
