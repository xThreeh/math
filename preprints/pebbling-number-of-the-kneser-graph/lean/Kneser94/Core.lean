/-!
# Pebbling on the Kneser graph K(9,4): definitions and general lemmas

A vertex is a 4-subset of {0,...,8}, stored as a 9-bit mask. Two vertices are adjacent when
the subsets are disjoint. A pebbling move removes two pebbles from a vertex and puts one on a
neighbour.
-/
namespace Kneser94

/-- Number of ones among the lowest `k` bits. -/
def pop : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => x % 2 + pop k (x / 2)

/-- `x` is the mask of a 4-subset of {0,...,8}. -/
def isV (x : Nat) : Bool := Nat.blt x 512 && Nat.beq (pop 9 x) 4

/-- Adjacency in K(9,4): both are 4-subsets and they are disjoint. -/
def Adj (a b : Nat) : Prop := isV a = true ∧ isV b = true ∧ a &&& b = 0

instance (a b : Nat) : Decidable (Adj a b) := by unfold Adj; infer_instance

abbrev Config := Nat → Nat

/-- Take two pebbles from `a`, put one on `b`. -/
def move (C : Config) (a b : Nat) : Config :=
  fun x => if x = b then C b + 1 else if x = a then C a - 2 else C x

/-- Some sequence of legal moves puts a pebble on `r`. -/
inductive Solvable (r : Nat) : Config → Prop
  | here (C : Config) : 1 ≤ C r → Solvable r C
  | step (C : Config) (a b : Nat) : Adj a b → 2 ≤ C a → Solvable r (move C a b) → Solvable r C

/-- The 126 vertices. -/
def verts : List Nat := (List.range 512).filter isV

/-- Weighted sum of a configuration over a list of (vertex, weight). -/
def ws : List (Nat × Nat) → Config → Nat
  | [], _ => 0
  | (v, w) :: l, C => w * C v + ws l C

/-- Number of pebbles on the 126 vertices. -/
def size (C : Config) : Nat := ws (verts.map fun v => (v, 1)) C

/-- Total coefficient of a vertex in such a list. -/
def cf : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (v, w) :: l, a => (if v = a then w else 0) + cf l a

theorem Adj.ne {a b : Nat} (h : Adj a b) : a ≠ b := by
  intro e
  subst e
  obtain ⟨h1, _, h3⟩ := h
  rw [Nat.and_self] at h3
  subst h3
  exact absurd h1 (by decide)

theorem mono {r : Nat} (hr : isV r = true) {C : Config} (h : Solvable r C) :
    ∀ D : Config, (∀ v, isV v = true → C v ≤ D v) → Solvable r D := by
  induction h with
  | here C h => intro D hD; exact .here D (Nat.le_trans h (hD r hr))
  | step C a b hab h2 _ ih =>
    intro D hD
    refine .step D a b hab (Nat.le_trans h2 (hD a hab.1)) (ih _ ?_)
    intro v hv
    have hv' := hD v hv
    have ha := hD a hab.1
    have hb := hD b hab.2.1
    unfold move
    split
    · omega
    · split <;> omega

theorem ws_move (l : List (Nat × Nat)) (C : Config) {a b : Nat} (hab : a ≠ b) (h : 2 ≤ C a) :
    ws l (move C a b) + 2 * cf l a = ws l C + cf l b := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨v, w⟩ := p
    simp only [ws, cf]
    by_cases hb : v = b
    · subst hb
      have : move C a v v = C v + 1 := by simp [move]
      rw [this, Nat.mul_add, if_neg (fun e => hab e.symm), if_pos rfl]
      omega
    · by_cases ha : v = a
      · subst ha
        have h1 : move C v b v = C v - 2 := by simp [move, hb]
        rw [h1, if_pos rfl, if_neg hb]
        have h2 : w * (C v - 2) + 2 * w = w * C v := by
          rw [Nat.mul_comm 2 w, ← Nat.mul_add]; congr 1; omega
        omega
      · have : move C a b v = C v := by simp [move, ha, hb]
        rw [this, if_neg ha, if_neg hb]
        omega

/-- The same sum over the numbers of pairs of pebbles. -/
def hs (l : List (Nat × Nat)) (C : Config) : Nat := ws l (fun v => C v / 2)

theorem hs_move (l : List (Nat × Nat)) (C : Config) {a b : Nat} (hab : a ≠ b) (h : 2 ≤ C a)
    (hb : ∀ p ∈ l, p.1 ≠ b) : hs l (move C a b) + cf l a = hs l C := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨v, w⟩ := p
    have ih := ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    have hvb : v ≠ b := hb (v, w) (List.mem_cons_self ..)
    simp only [hs, ws, cf] at *
    by_cases ha : v = a
    · subst ha
      have h1 : move C v b v = C v - 2 := by simp [move, hvb]
      rw [h1, if_pos rfl]
      have h2 : w * ((C v - 2) / 2) + w = w * (C v / 2) := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    · have : move C a b v = C v := by simp [move, ha, hvb]
      rw [this, if_neg ha]
      omega

/-- A sum over a list with repetitions, regrouped by vertex. -/
theorem ws_regroup (T : List (Nat × Nat)) (C : Config) (V : List Nat) (hV : V.Nodup)
    (hT : ∀ p ∈ T, p.1 ∈ V) : ws T C = ws (V.map fun v => (v, cf T v)) C := by
  have single : ∀ (V : List Nat) (v w : Nat) (T : List (Nat × Nat)), V.Nodup →
      ws (V.map fun x => (x, (if v = x then w else 0) + cf T x)) C =
        (if v ∈ V then w * C v else 0) + ws (V.map fun x => (x, cf T x)) C := by
    intro V v w T hV
    induction V with
    | nil => rfl
    | cons x V ih =>
      have hx := List.nodup_cons.mp hV
      simp only [List.map_cons, ws]
      rw [ih hx.2]
      by_cases hvx : v = x
      · subst hvx
        rw [if_pos rfl, if_neg hx.1, if_pos (List.mem_cons_self ..), Nat.add_mul]
        omega
      · have : (v ∈ x :: V) = (v ∈ V) := by simp [hvx]
        rw [if_neg hvx, Nat.zero_add]
        simp only [this]
        omega
  induction T with
  | nil =>
    clear hV hT
    induction V with
    | nil => rfl
    | cons x V ih => simpa [ws, cf] using ih
  | cons p T ih =>
    obtain ⟨v, w⟩ := p
    have h1 : v ∈ V := hT (v, w) (List.mem_cons_self ..)
    simp only [cf]
    rw [single V v w T hV, if_pos h1, ← ih (fun q hq => hT q (List.mem_cons_of_mem _ hq))]
    rfl

theorem ws_le (V : List Nat) (f g : Nat → Nat) (C : Config)
    (h : ∀ v ∈ V, f v * C v ≤ g v * C v) :
    ws (V.map fun v => (v, f v)) C ≤ ws (V.map fun v => (v, g v)) C := by
  induction V with
  | nil => exact Nat.le_refl _
  | cons x V ih =>
    simp only [List.map_cons, ws]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem ws_const (V : List Nat) (k : Nat) (C : Config) :
    ws (V.map fun v => (v, k)) C = k * ws (V.map fun v => (v, 1)) C := by
  induction V with
  | nil => rfl
  | cons x V ih => simp only [List.map_cons, ws, ih, Nat.mul_add, Nat.one_mul]

theorem ws_append (l m : List (Nat × Nat)) (C : Config) : ws (l ++ m) C = ws l C + ws m C := by
  induction l with
  | nil => simp [ws]
  | cons p l ih => simp only [List.cons_append, ws, ih, Nat.add_assoc]

theorem mem_verts {v : Nat} : v ∈ verts ↔ isV v = true := by
  unfold verts
  rw [List.mem_filter, List.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    unfold isV at h
    rw [Bool.and_eq_true] at h
    exact Nat.blt_eq.mp h.1

theorem verts_nodup : verts.Nodup := List.Nodup.sublist (List.filter_sublist) List.nodup_range

/-! ## Relabelling -/

/-- `g` is an automorphism: it maps vertices to vertices, one to one, and keeps adjacency. -/
structure Auto (g : Nat → Nat) : Prop where
  adj : ∀ a b, Adj a b → Adj (g a) (g b)
  inj : ∀ a b, isV a = true → isV b = true → g a = g b → a = b

theorem Auto.solvable {g : Nat → Nat} (hg : Auto g) {r : Nat} (hr : isV r = true)
    (_hgr : isV (g r) = true) {D : Config} (h : Solvable r D) :
    ∀ C : Config, (∀ v, isV v = true → D v ≤ C (g v)) → Solvable (g r) C := by
  induction h with
  | here D h => intro C hC; exact .here C (Nat.le_trans h (hC r hr))
  | step D a b hab h2 _ ih =>
    intro C hC
    have ha := hC a hab.1
    have hb := hC b hab.2.1
    refine .step C (g a) (g b) (hg.adj a b hab) (Nat.le_trans h2 ha) (ih _ ?_)
    intro v hv
    have hv' := hC v hv
    unfold move
    by_cases e1 : v = b
    · subst e1; simp; exact hv'
    · have e1' : g v ≠ g b := fun e => e1 (hg.inj v b hv hab.2.1 e)
      by_cases e2 : v = a
      · subst e2; simp [e1, e1']; omega
      · have e2' : g v ≠ g a := fun e => e2 (hg.inj v a hv hab.1 e)
        simp [e1, e1', e2, e2']; exact hv'

end Kneser94
