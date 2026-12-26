import Kneser94.Core
/-!
# The weight function: 23 core vertices

Root `{0,1,2,3}` (mask 15). `uM = {5,6,7,8}` has weight 80; the four `bM i` have weight 40; the twelve
`cM i m` have weight 20; the six `yM i m` have weight 14. `yM i m` is adjacent to `cM i m` and to
`cM j m`, where `{i, j}` is a pair of the `m`-th perfect matching of `{0,1,2,3}`.
-/
namespace Kneser94

abbrev uM : Nat := 480
def bM (i : Fin 4) : Nat := 31 - 2 ^ i.val
def cM (i : Fin 4) (m : Fin 3) : Nat := 2 ^ i.val + 480 - 2 ^ (5 + m.val)
/-- Partner of `i` in the `m`-th perfect matching. -/
def mate (i : Fin 4) (m : Fin 3) : Nat := i.val ^^^ (m.val + 1)
def yM (i : Fin 4) (m : Fin 3) : Nat := 31 - 2 ^ i.val - 2 ^ mate i m + 2 ^ (5 + m.val)

/-- Tree part of the core with its weights. -/
def T : List (Nat × Nat) :=
  [(480, 80), (30, 40), (29, 40), (27, 40), (23, 40),
   (449, 20), (417, 20), (353, 20), (450, 20), (418, 20), (354, 20),
   (452, 20), (420, 20), (356, 20), (456, 20), (424, 20), (360, 20)]
/-- The same vertices, each counted once. -/
def T1 : List (Nat × Nat) := T.map fun p => (p.1, 1)
/-- The six raised vertices. -/
def Y : List (Nat × Nat) := [(60, 1), (51, 1), (90, 1), (85, 1), (150, 1), (153, 1)]

theorem facts : ∀ i : Fin 4, ∀ m : Fin 3,
    Adj (yM i m) (cM i m) ∧ Adj (cM i m) (bM i) ∧ Adj (bM i) uM ∧
    cf T (yM i m) = 0 ∧ cf T (cM i m) = 20 ∧ cf T (bM i) = 40 ∧
    cf T1 (cM i m) = 1 ∧ cf T1 (bM i) = 1 ∧
    cf Y (yM i m) = 1 ∧ cf Y (cM i m) = 0 ∧ cf Y (bM i) = 0 ∧
    (∀ p ∈ Y, p.1 ≠ cM i m) ∧ (∀ p ∈ Y, p.1 ≠ bM i) ∧
    yM i m ≠ uM ∧ cM i m ≠ uM ∧ bM i ≠ uM ∧ yM i m ≠ bM i ∧ yM i m ≠ cM i m ∧ cM i m ≠ bM i := by
  decide

theorem facts2 : ∀ i : Fin 4, ∀ m n : Fin 3, m ≠ n →
    yM i m ≠ yM i n ∧ yM i m ≠ cM i n ∧ cM i m ≠ cM i n := by decide

theorem adj_root : Adj uM 15 := by decide
theorem factsU : cf T uM = 80 ∧ cf T1 uM = 1 ∧ cf Y uM = 0 ∧ (∀ p ∈ Y, p.1 ≠ uM) := by decide

theorem mv_dst (C : Config) (a b : Nat) : move C a b b = C b + 1 := by simp [move]
theorem mv_src (C : Config) {a b : Nat} (h : a ≠ b) : move C a b a = C a - 2 := by simp [move, h]
theorem mv_oth (C : Config) {a b x : Nat} (h1 : x ≠ a) (h2 : x ≠ b) : move C a b x = C x := by
  simp [move, h1, h2]

/-- A pebble can be brought to `uM` with `k` moves out of the raised vertices. -/
def Arr (k : Nat) (C : Config) : Prop :=
  ∃ D : Config, (Solvable 15 D → Solvable 15 C) ∧ D uM = C uM + 1 ∧
    ws T D = ws T C + 20 * k ∧ hs Y D + k = hs Y C

theorem arr_b {C : Config} (i : Fin 4) (h : 2 ≤ C (bM i)) : Arr 0 C := by
  obtain ⟨_, _, a3, _, _, w3, _, _, _, _, y3, _⟩ := facts i 0
  have hw := ws_move T C a3.ne h
  have hh := hs_move Y C a3.ne h factsU.2.2.2
  have := factsU.1
  exact ⟨_, .step C _ _ a3 h, mv_dst .., by omega, by omega⟩

theorem arr_c {C : Config} {k : Nat} (i : Fin 4) (m : Fin 3) (h : 2 ≤ C (cM i m))
    (r : Arr k (move C (cM i m) (bM i))) : Arr k C := by
  obtain ⟨_, a2, _, _, w2, w3, _, _, _, y2, _, _, ny, _, n2, n3, _⟩ := facts i m
  obtain ⟨D, d1, d2, d3, d4⟩ := r
  have hw := ws_move T C a2.ne h
  have hh := hs_move Y C a2.ne h ny
  rw [mv_oth C (Ne.symm n2) (Ne.symm n3)] at d2
  exact ⟨D, fun s => .step C _ _ a2 h (d1 s), d2, by omega, by omega⟩

theorem arr_y {C : Config} {k : Nat} (i : Fin 4) (m : Fin 3) (h : 2 ≤ C (yM i m))
    (r : Arr k (move C (yM i m) (cM i m))) : Arr (k + 1) C := by
  obtain ⟨a1, _, _, w1, w2, _, _, _, y1, _, _, ny, _, n1, n2, _⟩ := facts i m
  obtain ⟨D, d1, d2, d3, d4⟩ := r
  have hw := ws_move T C a1.ne h
  have hh := hs_move Y C a1.ne h ny
  rw [mv_oth C (Ne.symm n1) (Ne.symm n2)] at d2
  exact ⟨D, fun s => .step C _ _ a1 h (d1 s), d2, by omega, by omega⟩

/-- One pebble to `bM i`, starting with `c ≥ 1` (cost 1) or not (cost 2). -/
theorem send1 {C : Config} {k : Nat} (i : Fin 4) (m : Fin 3) (h : 2 ≤ C (yM i m))
    (c : 1 ≤ C (cM i m))
    (r : ∀ D : Config, D (bM i) = C (bM i) + 1 → D (yM i m) = C (yM i m) - 2 →
      D (cM i m) = C (cM i m) - 1 →
      (∀ n, m ≠ n → D (yM i n) = C (yM i n) ∧ D (cM i n) = C (cM i n)) → Arr k D) :
    Arr (k + 1) C := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, n4, n5, n6⟩ := facts i m
  refine arr_y i m h (arr_c i m (by rw [mv_dst]; omega) (r _ ?_ ?_ ?_ ?_))
  · rw [mv_dst, mv_oth C n4.symm n6.symm]
  · rw [mv_oth _ n5 n4, mv_src C n5]
  · rw [mv_src _ n6, mv_dst]; omega
  · intro n hn
    obtain ⟨p1, p2, p3⟩ := facts2 i m n hn
    obtain ⟨q1, q2, q3⟩ := facts2 i n m hn.symm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, o4, o5, o6⟩ := facts i n
    exact ⟨by rw [mv_oth _ q2 o4, mv_oth _ p1.symm q2],
      by rw [mv_oth _ p3.symm o6, mv_oth _ p2.symm p3.symm]⟩

theorem send2 {C : Config} {k : Nat} (i : Fin 4) (m : Fin 3) (h : 4 ≤ C (yM i m))
    (r : ∀ D : Config, D (bM i) = C (bM i) + 1 → D (yM i m) = C (yM i m) - 4 →
      (∀ n, m ≠ n → D (yM i n) = C (yM i n) ∧ D (cM i n) = C (cM i n)) → Arr k D) :
    Arr (k + 2) C := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, n4, n5, n6⟩ := facts i m
  refine arr_y i m (by omega) (send1 i m (by rw [mv_src C n5]; omega) (by rw [mv_dst]; omega) ?_)
  intro D d1 d2 _ d4
  rw [mv_oth C n4.symm n6.symm] at d1
  rw [mv_src C n5] at d2
  refine r D d1 (by omega) ?_
  intro n hn
  obtain ⟨p1, p2, p3⟩ := facts2 i m n hn
  obtain ⟨_, q2, _⟩ := facts2 i n m hn.symm
  have := d4 n hn
  rwa [mv_oth C p1.symm q2, mv_oth C p2.symm p3.symm] at this

/-- The seven ways of bringing a pebble to `uM` that the proof uses. -/
structure NoArr (C : Config) (i : Fin 4) : Prop where
  k1 : ∀ m, 2 ≤ C (yM i m) → 1 ≤ C (cM i m) → 1 ≤ C (bM i) → False
  k2a : ∀ m, 4 ≤ C (yM i m) → 1 ≤ C (bM i) → False
  k2b : ∀ m n, m ≠ n → 2 ≤ C (yM i m) → 1 ≤ C (cM i m) → 2 ≤ C (yM i n) → 1 ≤ C (cM i n) → False
  k3a : ∀ m, 6 ≤ C (yM i m) → 1 ≤ C (cM i m) → False
  k3b : ∀ m n, m ≠ n → 2 ≤ C (yM i m) → 1 ≤ C (cM i m) → 4 ≤ C (yM i n) → False
  k4a : ∀ m, 8 ≤ C (yM i m) → False
  k4b : ∀ m n, m ≠ n → 4 ≤ C (yM i m) → 4 ≤ C (yM i n) → False

section
variable {C : Config} (i : Fin 4)
theorem K1 (m : Fin 3) (h : 2 ≤ C (yM i m)) (c : 1 ≤ C (cM i m)) (b : 1 ≤ C (bM i)) : Arr 1 C :=
  send1 i m h c fun D d _ _ _ => arr_b i (by omega)
theorem K2a (m : Fin 3) (h : 4 ≤ C (yM i m)) (b : 1 ≤ C (bM i)) : Arr 2 C :=
  send2 i m h fun D d _ _ => arr_b i (by omega)
theorem K2b (m n : Fin 3) (hn : m ≠ n) (h : 2 ≤ C (yM i m)) (c : 1 ≤ C (cM i m))
    (h' : 2 ≤ C (yM i n)) (c' : 1 ≤ C (cM i n)) : Arr 2 C :=
  send1 i m h c fun D d _ _ e => K1 i n (by have := e n hn; omega) (by have := e n hn; omega) (by omega)
theorem K3a (m : Fin 3) (h : 6 ≤ C (yM i m)) (c : 1 ≤ C (cM i m)) : Arr 3 C :=
  send1 i m (by omega) c fun D d e _ _ => K2a i m (by omega) (by omega)
theorem K3b (m n : Fin 3) (hn : m ≠ n) (h : 2 ≤ C (yM i m)) (c : 1 ≤ C (cM i m))
    (h' : 4 ≤ C (yM i n)) : Arr 3 C :=
  send1 i m h c fun D d _ _ e => K2a i n (by have := e n hn; omega) (by omega)
theorem K4a (m : Fin 3) (h : 8 ≤ C (yM i m)) : Arr 4 C :=
  send2 i m (by omega) fun D d e _ => K2a i m (by omega) (by omega)
theorem K4b (m n : Fin 3) (hn : m ≠ n) (h : 4 ≤ C (yM i m)) (h' : 4 ≤ C (yM i n)) : Arr 4 C :=
  send2 i m h fun D d _ e => K2a i n (by have := e n hn; omega) (by omega)
end

/-- Tree vertices of the core other than `uM` hold at most one pebble. -/
def Small (C : Config) : Prop := ∀ i m, C (bM i) ≤ 1 ∧ C (cM i m) ≤ 1

theorem branch {C : Config} (hs : Small C) {i : Fin 4} (h : NoArr C i) :
    20 * (C (yM i 0) / 2 + C (cM i 0) + (C (yM i 1) / 2 + C (cM i 1)) +
      (C (yM i 2) / 2 + C (cM i 2))) + 40 * C (bM i) ≤ 100 := by
  have s0 := hs i 0
  have s1 := (hs i 1).2
  have s2 := (hs i 2).2
  have a0 := h.k1 0; have a1 := h.k1 1; have a2 := h.k1 2
  have b0 := h.k2a 0; have b1 := h.k2a 1; have b2 := h.k2a 2
  have e01 := h.k2b 0 1 (by decide); have e02 := h.k2b 0 2 (by decide); have e12 := h.k2b 1 2 (by decide)
  have f0 := h.k3a 0; have f1 := h.k3a 1; have f2 := h.k3a 2
  have g01 := h.k3b 0 1 (by decide); have g02 := h.k3b 0 2 (by decide); have g12 := h.k3b 1 2 (by decide)
  have g10 := h.k3b 1 0 (by decide); have g20 := h.k3b 2 0 (by decide); have g21 := h.k3b 2 1 (by decide)
  have l0 := h.k4a 0; have l1 := h.k4a 1; have l2 := h.k4a 2
  have m01 := h.k4b 0 1 (by decide); have m02 := h.k4b 0 2 (by decide); have m12 := h.k4b 1 2 (by decide)
  clear h hs
  generalize C (bM i) = b at *
  generalize C (cM i 0) = c0 at *
  generalize C (cM i 1) = c1 at *
  generalize C (cM i 2) = c2 at *
  generalize C (yM i 0) = y0 at *
  generalize C (yM i 1) = y1 at *
  generalize C (yM i 2) = y2 at *
  have hb : b = 0 ∨ b = 1 := by omega
  have h0 : c0 = 0 ∨ c0 = 1 := by omega
  have h1 : c1 = 0 ∨ c1 = 1 := by omega
  have h2 : c2 = 0 ∨ c2 = 1 := by omega
  rcases hb with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> simp at * <;> omega

theorem sumT (C : Config) : ws T C = 80 * C uM + 40 * (C (bM 0) + C (bM 1) + C (bM 2) + C (bM 3)) +
    20 * (C (cM 0 0) + C (cM 0 1) + C (cM 0 2) + C (cM 1 0) + C (cM 1 1) + C (cM 1 2) +
      C (cM 2 0) + C (cM 2 1) + C (cM 2 2) + C (cM 3 0) + C (cM 3 1) + C (cM 3 2)) := by
  have e : T = [(uM, 80), (bM 0, 40), (bM 1, 40), (bM 2, 40), (bM 3, 40),
    (cM 0 0, 20), (cM 0 1, 20), (cM 0 2, 20), (cM 1 0, 20), (cM 1 1, 20), (cM 1 2, 20),
    (cM 2 0, 20), (cM 2 1, 20), (cM 2 2, 20), (cM 3 0, 20), (cM 3 1, 20), (cM 3 2, 20)] := by decide
  rw [e]; simp only [ws]; omega

theorem sumY (C : Config) : 2 * hs Y C =
    C (yM 0 0) / 2 + C (yM 0 1) / 2 + C (yM 0 2) / 2 + C (yM 1 0) / 2 + C (yM 1 1) / 2 +
    C (yM 1 2) / 2 + C (yM 2 0) / 2 + C (yM 2 1) / 2 + C (yM 2 2) / 2 + C (yM 3 0) / 2 +
    C (yM 3 1) / 2 + C (yM 3 2) / 2 := by
  have e : Y = [(yM 0 0, 1), (yM 2 0, 1), (yM 0 1, 1), (yM 1 1, 1), (yM 0 2, 1), (yM 1 2, 1)] := by decide
  have p1 : yM 1 0 = yM 0 0 := by decide
  have p2 : yM 3 0 = yM 2 0 := by decide
  have p3 : yM 2 1 = yM 0 1 := by decide
  have p4 : yM 3 1 = yM 1 1 := by decide
  have p5 : yM 3 2 = yM 0 2 := by decide
  have p6 : yM 2 2 = yM 1 2 := by decide
  rw [e, p1, p2, p3, p4, p5, p6]; simp only [hs, ws]; omega

/-- No pebble can be brought to `uM`: each pair on a raised vertex is paid 40 by missing pebbles. -/
theorem quiet {C : Config} (hs' : Small C) (h : ∀ i, NoArr C i) :
    40 * hs Y C + ws T C ≤ 400 + 80 * C uM := by
  have b0 := branch hs' (h 0); have b1 := branch hs' (h 1)
  have b2 := branch hs' (h 2); have b3 := branch hs' (h 3)
  have := sumT C; have := sumY C
  omega

theorem u_small {C : Config} (h : ¬ Solvable 15 C) : C uM ≤ 1 := by
  apply Nat.le_of_not_lt
  intro h2
  exact h (.step C uM 15 adj_root h2 (.here _ (by rw [mv_dst]; omega)))

theorem no_arr {C : Config} (h1 : ¬ Arr 1 C) (h2 : ¬ Arr 2 C) (h3 : ¬ Arr 3 C) (h4 : ¬ Arr 4 C)
    (i : Fin 4) : NoArr C i where
  k1 := fun m a b c => h1 (K1 i m a b c)
  k2a := fun m a b => h2 (K2a i m a b)
  k2b := fun m n e a b c d => h2 (K2b i m n e a b c d)
  k3a := fun m a b => h3 (K3a i m a b)
  k3b := fun m n e a b c => h3 (K3b i m n e a b c)
  k4a := fun m a => h4 (K4a i m a)
  k4b := fun m n e a b => h4 (K4b i m n e a b)

/-- With a pebble already on `uM`. -/
theorem loaded : ∀ (n : Nat) (C : Config), ws T1 C ≤ n → ¬ Solvable 15 C → C uM = 1 →
    40 * hs Y C + ws T C ≤ 480 := by
  intro n
  induction n with
  | zero =>
    intro C hn _ hu
    have : T1 = (480, 1) :: T1.tail := by decide
    have hu' : C 480 = 1 := hu
    rw [this] at hn; simp only [ws] at hn; omega
  | succ n ih =>
    intro C hn hC hu
    by_cases hs' : Small C
    · have : ∀ k, ¬ Arr k C := by
        rintro k ⟨D, d1, d2, _⟩
        have := u_small (fun s => hC (d1 s))
        omega
      have := quiet hs' (no_arr (this 1) (this 2) (this 3) (this 4))
      omega
    · have : ∃ i m, ¬ (C (bM i) ≤ 1 ∧ C (cM i m) ≤ 1) := by
        apply Classical.byContradiction
        intro hne
        exact hs' fun i m => Classical.byContradiction fun hx => hne ⟨i, m, hx⟩
      obtain ⟨i, m, him⟩ := this
      by_cases hb : 2 ≤ C (bM i)
      · obtain ⟨D, d1, d2, _⟩ := arr_b i hb
        have := u_small (fun s => hC (d1 s))
        omega
      · have hc : 2 ≤ C (cM i m) := by omega
        obtain ⟨_, a2, _, _, w2, w3, t2, t3, _, y2, _, _, ny, _, n2, n3, _⟩ := facts i m
        have hw := ws_move T C a2.ne hc
        have ht := ws_move T1 C a2.ne hc
        have hh := hs_move Y C a2.ne hc ny
        have := ih (move C (cM i m) (bM i)) (by omega) (fun s => hC (.step C _ _ a2 hc s))
          (by rw [mv_oth C n2.symm n3.symm]; exact hu)
        omega

theorem after {C : Config} (hC : ¬ Solvable 15 C) (hu : C uM = 0) {k : Nat} (h : Arr k C) :
    40 * hs Y C + ws T C ≤ 480 + 20 * k := by
  obtain ⟨D, d1, d2, d3, d4⟩ := h
  have := loaded _ D (Nat.le_refl _) (fun s => hC (d1 s)) (by omega)
  omega

/-- Pairs on the raised vertices next to branch `i`. -/
def pr (C : Config) (i : Fin 4) : Nat := C (yM i 0) / 2 + C (yM i 1) / 2 + C (yM i 2) / 2
/-- Weight of branch `i`. -/
def br (C : Config) (i : Fin 4) : Nat := 40 * C (bM i) + 20 * (C (cM i 0) + C (cM i 1) + C (cM i 2))

theorem br0 {C : Config} (hs : Small C) (i : Fin 4) : br C i ≤ 100 := by
  have := hs i 0; have := hs i 1; have := hs i 2
  unfold br; omega

theorem br1 {C : Config} (hs : Small C) (i : Fin 4) (h1 : ¬ Arr 1 C) (h : 1 ≤ pr C i) :
    br C i ≤ 80 := by
  unfold pr at h; unfold br
  have s0 := hs i 0
  have s1 := (hs i 1).2
  have s2 := (hs i 2).2
  have a0 := fun x y z => h1 (K1 (C := C) i 0 x y z)
  have a1 := fun x y z => h1 (K1 (C := C) i 1 x y z)
  have a2 := fun x y z => h1 (K1 (C := C) i 2 x y z)
  clear h1 hs
  generalize C (bM i) = b at *
  generalize C (cM i 0) = c0 at *
  generalize C (cM i 1) = c1 at *
  generalize C (cM i 2) = c2 at *
  generalize C (yM i 0) = y0 at *
  generalize C (yM i 1) = y1 at *
  generalize C (yM i 2) = y2 at *
  have hb : b = 0 ∨ b = 1 := by omega
  have h0 : c0 = 0 ∨ c0 = 1 := by omega
  have h1 : c1 = 0 ∨ c1 = 1 := by omega
  have h2 : c2 = 0 ∨ c2 = 1 := by omega
  rcases hb with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> simp at * <;> omega

theorem br2 {C : Config} (hs : Small C) (i : Fin 4) (h1 : ¬ Arr 1 C) (h2 : ¬ Arr 2 C)
    (h : 2 ≤ pr C i) : br C i ≤ 60 := by
  unfold pr at h; unfold br
  have s0 := hs i 0
  have s1 := (hs i 1).2
  have s2 := (hs i 2).2
  have a0 := fun x y z => h1 (K1 (C := C) i 0 x y z)
  have a1 := fun x y z => h1 (K1 (C := C) i 1 x y z)
  have a2 := fun x y z => h1 (K1 (C := C) i 2 x y z)
  have b0 := fun x y => h2 (K2a (C := C) i 0 x y)
  have b1 := fun x y => h2 (K2a (C := C) i 1 x y)
  have b2 := fun x y => h2 (K2a (C := C) i 2 x y)
  have e01 := fun x y z w => h2 (K2b (C := C) i 0 1 (by decide) x y z w)
  have e02 := fun x y z w => h2 (K2b (C := C) i 0 2 (by decide) x y z w)
  have e12 := fun x y z w => h2 (K2b (C := C) i 1 2 (by decide) x y z w)
  clear h1 h2 hs
  generalize C (bM i) = b at *
  generalize C (cM i 0) = c0 at *
  generalize C (cM i 1) = c1 at *
  generalize C (cM i 2) = c2 at *
  generalize C (yM i 0) = y0 at *
  generalize C (yM i 1) = y1 at *
  generalize C (yM i 2) = y2 at *
  have hb : b = 0 ∨ b = 1 := by omega
  have h0 : c0 = 0 ∨ c0 = 1 := by omega
  have h1 : c1 = 0 ∨ c1 = 1 := by omega
  have h2 : c2 = 0 ∨ c2 = 1 := by omega
  rcases hb with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> simp at * <;> omega

theorem br3 {C : Config} (hs : Small C) (i : Fin 4) (h1 : ¬ Arr 1 C) (h2 : ¬ Arr 2 C)
    (h3 : ¬ Arr 3 C) (h : 3 ≤ pr C i) : br C i ≤ 40 := by
  unfold pr at h; unfold br
  have s0 := hs i 0
  have s1 := (hs i 1).2
  have s2 := (hs i 2).2
  have a0 := fun x y z => h1 (K1 (C := C) i 0 x y z)
  have a1 := fun x y z => h1 (K1 (C := C) i 1 x y z)
  have a2 := fun x y z => h1 (K1 (C := C) i 2 x y z)
  have b0 := fun x y => h2 (K2a (C := C) i 0 x y)
  have b1 := fun x y => h2 (K2a (C := C) i 1 x y)
  have b2 := fun x y => h2 (K2a (C := C) i 2 x y)
  have e01 := fun x y z w => h2 (K2b (C := C) i 0 1 (by decide) x y z w)
  have e02 := fun x y z w => h2 (K2b (C := C) i 0 2 (by decide) x y z w)
  have e12 := fun x y z w => h2 (K2b (C := C) i 1 2 (by decide) x y z w)
  have f0 := fun x y => h3 (K3a (C := C) i 0 x y)
  have f1 := fun x y => h3 (K3a (C := C) i 1 x y)
  have f2 := fun x y => h3 (K3a (C := C) i 2 x y)
  have g01 := fun x y z => h3 (K3b (C := C) i 0 1 (by decide) x y z)
  have g02 := fun x y z => h3 (K3b (C := C) i 0 2 (by decide) x y z)
  have g10 := fun x y z => h3 (K3b (C := C) i 1 0 (by decide) x y z)
  have g12 := fun x y z => h3 (K3b (C := C) i 1 2 (by decide) x y z)
  have g20 := fun x y z => h3 (K3b (C := C) i 2 0 (by decide) x y z)
  have g21 := fun x y z => h3 (K3b (C := C) i 2 1 (by decide) x y z)
  clear h1 h2 h3 hs
  generalize C (bM i) = b at *
  generalize C (cM i 0) = c0 at *
  generalize C (cM i 1) = c1 at *
  generalize C (cM i 2) = c2 at *
  generalize C (yM i 0) = y0 at *
  generalize C (yM i 1) = y1 at *
  generalize C (yM i 2) = y2 at *
  have hb : b = 0 ∨ b = 1 := by omega
  have h0 : c0 = 0 ∨ c0 = 1 := by omega
  have h1 : c1 = 0 ∨ c1 = 1 := by omega
  have h2 : c2 = 0 ∨ c2 = 1 := by omega
  rcases hb with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> simp at * <;> omega

/-- Each raised vertex is next to exactly two branches. -/
theorem pr_sum (C : Config) : pr C 0 + pr C 1 + pr C 2 + pr C 3 = 2 * hs Y C ∧
    pr C 0 ≤ hs Y C ∧ pr C 1 ≤ hs Y C ∧ pr C 2 ≤ hs Y C ∧ pr C 3 ≤ hs Y C := by
  have e : Y = [(yM 0 0, 1), (yM 2 0, 1), (yM 0 1, 1), (yM 1 1, 1), (yM 0 2, 1), (yM 1 2, 1)] := by decide
  have p1 : yM 1 0 = yM 0 0 := by decide
  have p2 : yM 3 0 = yM 2 0 := by decide
  have p3 : yM 2 1 = yM 0 1 := by decide
  have p4 : yM 3 1 = yM 1 1 := by decide
  have p5 : yM 3 2 = yM 0 2 := by decide
  have p6 : yM 2 2 = yM 1 2 := by decide
  unfold pr
  rw [e, p1, p2, p3, p4, p5, p6]; simp only [hs, ws]; omega

/-- Validity on the core once the tree vertices hold at most one pebble. -/
theorem core {C : Config} (hC : ¬ Solvable 15 C) (hs' : Small C) :
    28 * hs Y C + ws T C ≤ 480 := by
  have hu := u_small hC
  by_cases hu1 : C uM = 1
  · have := loaded _ C (Nat.le_refl _) hC hu1; omega
  have hu0 : C uM = 0 := by omega
  have eT : ws T C = br C 0 + br C 1 + br C 2 + br C 3 := by
    have := sumT C
    unfold br; omega
  have a0 := br0 hs' 0; have a1 := br0 hs' 1; have a2 := br0 hs' 2; have a3 := br0 hs' 3
  by_cases h1 : Arr 1 C
  · have := after hC hu0 h1; omega
  have p := pr_sum C
  have b0 := br1 hs' 0 h1; have b1 := br1 hs' 1 h1; have b2 := br1 hs' 2 h1; have b3 := br1 hs' 3 h1
  by_cases h2 : Arr 2 C
  · have := after hC hu0 h2; omega
  have c0 := br2 hs' 0 h1 h2; have c1 := br2 hs' 1 h1 h2
  have c2 := br2 hs' 2 h1 h2; have c3 := br2 hs' 3 h1 h2
  by_cases h3 : Arr 3 C
  · have := after hC hu0 h3; omega
  have d0 := br3 hs' 0 h1 h2 h3; have d1 := br3 hs' 1 h1 h2 h3
  have d2 := br3 hs' 2 h1 h2 h3; have d3 := br3 hs' 3 h1 h2 h3
  by_cases h4 : Arr 4 C
  · have := after hC hu0 h4; omega
  · have := quiet hs' (no_arr h1 h2 h3 h4); omega

/-- The same without assuming that the tree vertices hold at most one pebble. -/
theorem core_all : ∀ (n : Nat) (C : Config), ws T1 C ≤ n → ¬ Solvable 15 C →
    28 * hs Y C + ws T C ≤ 480 := by
  intro n
  induction n with
  | zero =>
    intro C hn hC
    refine core hC fun i m => ?_
    have e : T1 = [(uM, 1), (bM 0, 1), (bM 1, 1), (bM 2, 1), (bM 3, 1),
      (cM 0 0, 1), (cM 0 1, 1), (cM 0 2, 1), (cM 1 0, 1), (cM 1 1, 1), (cM 1 2, 1),
      (cM 2 0, 1), (cM 2 1, 1), (cM 2 2, 1), (cM 3 0, 1), (cM 3 1, 1), (cM 3 2, 1)] := by decide
    rw [e] at hn; simp only [ws] at hn
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl <;> omega
  | succ n ih =>
    intro C hn hC
    by_cases hs' : Small C
    · exact core hC hs'
    · have : ∃ i m, ¬ (C (bM i) ≤ 1 ∧ C (cM i m) ≤ 1) := by
        apply Classical.byContradiction
        intro hne
        exact hs' fun i m => Classical.byContradiction fun hx => hne ⟨i, m, hx⟩
      obtain ⟨i, m, him⟩ := this
      obtain ⟨_, a2, a3, _, w2, w3, t2, t3, _, y2, y3, _, ny, _⟩ := facts i m
      obtain ⟨u1, u2, u3, u4⟩ := factsU
      by_cases hb : 2 ≤ C (bM i)
      · have hw := ws_move T C a3.ne hb
        have ht := ws_move T1 C a3.ne hb
        have hh := hs_move Y C a3.ne hb u4
        have := ih _ (by omega) (fun s => hC (.step C _ _ a3 hb s))
        omega
      · have hc : 2 ≤ C (cM i m) := by omega
        have hw := ws_move T C a2.ne hc
        have ht := ws_move T1 C a2.ne hc
        have hh := hs_move Y C a2.ne hc ny
        have := ih _ (by omega) (fun s => hC (.step C _ _ a2 hc s))
        omega

end Kneser94
