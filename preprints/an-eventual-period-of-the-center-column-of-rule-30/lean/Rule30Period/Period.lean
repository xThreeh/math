import Lean.Elab.Command

/-!
# Rule 30: an eventual period of the center column needs `T + P > 262144`

If the center column has period `P > 0` from time `T`, the block of `l` cells that starts at `N`
occurs again at `N - P` whenever `T + P ≤ N`. The kernel computes the first `C * B` center cells and
checks that the block of `40` cells at `N` occurs at no earlier position. Hence `N < T + P`.

A row is packed into a natural number and is kept only where it can still reach the center:
`Good r K m t` says that `r` holds the cells of row `t` at distance at most `m` from the center, and
one step costs one cell on each side. The run is cut into `C` pieces of `B` steps. The states between
pieces are found by compiled code, and the kernel checks each piece by itself (`check`).
-/

namespace Rule30Period

/-- Rule 30: `left xor (center or right)`. -/
def rule (a b c : Bool) : Bool := xor a (b || c)

/-- Rule 30 from a single black cell at position `0`: `cell t p` is the color (`true` is black)
of the cell at position `p` after `t` steps. -/
def cell : Nat → Int → Bool
  | 0, p => decide (p = 0)
  | t + 1, p => rule (cell t (p - 1)) (cell t p) (cell t (p + 1))

/-- The center column. -/
def center (t : Nat) : Bool := cell t 0

/-- One step on a packed row: bit `k` becomes `left xor (center or right)`. -/
def stepRow (r : Nat) : Nat := (r <<< 1) ^^^ (r ||| (r >>> 1))

theorem cell_congr' {t : Nat} {p q : Int} (h : p = q) : cell t p = cell t q := h ▸ rfl

/-- Steps in one piece. -/
abbrev B : Nat := 2048
/-- Number of pieces. -/
abbrev C : Nat := 129
/-- Position of the block. -/
abbrev N : Nat := 262144

/-- `r` holds the cells of row `t` at distance at most `m` from the center, which is bit `K`. -/
def Good (r K m t : Nat) : Prop :=
  ∀ k : Nat, K ≤ k + m → k ≤ K + m → r.testBit k = cell t ((k : Int) - K)

theorem good_zero (m : Nat) : Good (2 ^ m) m m 0 := by
  intro k _ _
  rw [Nat.testBit_two_pow, cell]
  exact decide_eq_decide.mpr (by omega)

theorem good_step {r K m t : Nat} (hK : m + 1 ≤ K) (h : Good r K (m + 1) t) :
    Good (stepRow r) K m (t + 1) := by
  intro k h1 h2
  have e : cell (t + 1) ((k : Int) - K) = rule (cell t ((k : Int) - K - 1))
      (cell t ((k : Int) - K)) (cell t ((k : Int) - K + 1)) := rfl
  have a := h (k - 1) (by omega) (by omega)
  have b := h k (by omega) (by omega)
  have c := h (1 + k) (by omega) (by omega)
  rw [e]
  simp only [stepRow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, rule]
  rw [show decide (k ≥ 1) = true from decide_eq_true (by omega), Bool.true_and, a, b, c,
    cell_congr' (show ((k - 1 : Nat) : Int) - K = (k : Int) - K - 1 by omega),
    cell_congr' (show ((1 + k : Nat) : Int) - K = (k : Int) - K + 1 by omega)]

theorem good_trim {r K m t d w : Nat} (hd : d + m ≤ K) (hw : K - d + m < w) (h : Good r K m t) :
    Good ((r >>> d) % 2 ^ w) (K - d) m t := by
  intro k h1 h2
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (by omega), Bool.true_and,
    h (d + k) (by omega) (by omega)]
  exact cell_congr' (by omega)

/-- Run `n` steps from the row `r`, writing the center cells into `acc` from bit `j` on; at the end
compare the trimmed row with `R` and the center cells with `A`. The `Nat.ble 0` tests are always
true; they make the kernel evaluate each value as it goes. -/
def loop (K d w R A : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, r, acc => Nat.beq ((r >>> d) % 2 ^ w) R && Nat.beq acc A
  | n + 1, j, r, acc =>
    if (Nat.ble 0 (acc ||| (((r >>> K) % 2) <<< j)) && Nat.ble 0 (stepRow r)) = true
    then loop K d w R A n (j + 1) (stepRow r) (acc ||| (((r >>> K) % 2) <<< j))
    else false

theorem loop_succ (K d w R A n j r acc : Nat) :
    loop K d w R A (n + 1) j r acc =
      loop K d w R A n (j + 1) (stepRow r) (acc ||| (((r >>> K) % 2) <<< j)) := by
  rw [loop, Nat.ble_eq_true_of_le (Nat.zero_le _), Nat.ble_eq_true_of_le (Nat.zero_le _)]
  rfl

theorem testBit_put (acc r K j i : Nat) :
    (acc ||| (((r >>> K) % 2) <<< j)).testBit i =
      (acc.testBit i || (decide (i = j) && r.testBit K)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show (2 : Nat) = 2 ^ 1 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i = j
  · subst h; simp
  · by_cases h' : j ≤ i
    · simp [h, show ¬ i - j < 1 by omega]
    · simp [h, h']

theorem loop_spec {K d w R A : Nat} : ∀ (n j r acc m t : Nat), m + n ≤ K → d + m ≤ K →
    K - d + m < w → Good r K (m + n) t → (∀ i, j ≤ i → acc.testBit i = false) →
    loop K d w R A n j r acc = true →
    Good R (K - d) m (t + n) ∧
      (∀ i, i < j → A.testBit i = acc.testBit i) ∧ ∀ i, i < n → A.testBit (j + i) = center (t + i)
  | 0, j, r, acc, m, t, _, hd, hw, hg, _, h => by
    simp only [loop, Bool.and_eq_true] at h
    have e1 := Nat.eq_of_beq_eq_true h.1
    have e2 := Nat.eq_of_beq_eq_true h.2
    subst e1; subst e2
    exact ⟨good_trim hd hw hg, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, j, r, acc, m, t, hK, hd, hw, hg, hacc, h => by
    rw [loop_succ] at h
    have hc : r.testBit K = center t := by
      rw [hg K (by omega) (by omega), show ((K : Int) - K) = 0 by omega]; rfl
    obtain ⟨g, lo, hi⟩ := loop_spec n (j + 1) (stepRow r) _ m (t + 1) (by omega) hd hw
      (good_step (by omega) hg)
      (fun i hi => by rw [testBit_put, hacc i (by omega), decide_eq_false (by omega)]; rfl) h
    refine ⟨by rw [show t + (n + 1) = t + 1 + n by omega]; exact g, fun i hi' => ?_, fun i hi' => ?_⟩
    · rw [lo i (by omega), testBit_put, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
    · rcases i with _ | i
      · rw [Nat.add_zero, lo j (by omega), testBit_put, hacc j (Nat.le_refl _), decide_eq_true rfl,
          Bool.true_and, Bool.false_or, hc]; rfl
      · rw [show j + (i + 1) = j + 1 + i by omega, hi i (by omega)]
        exact congrArg center (by omega)

/-- Piece `i`: from the row `S` at time `i * B` to the row `S'` at time `(i + 1) * B`, with the
center cells of `X` in between. -/
def check (X i S S' : Nat) : Bool :=
  Nat.ble (i + 1) C &&
    loop ((C - i) * B) B (2 * ((C - i - 1) * B) + 1) S' ((X >>> (i * B)) % 2 ^ B) B 0 S 0

/-- What is known after `i` pieces. -/
def Inv (X i S : Nat) : Prop :=
  i ≤ C ∧ Good S ((C - i) * B) ((C - i) * B) (i * B) ∧ ∀ t, t < i * B → X.testBit t = center t

theorem inv_zero (X : Nat) : Inv X 0 (2 ^ (C * B)) :=
  ⟨Nat.zero_le _, by simpa using good_zero (C * B), fun t ht => by omega⟩

theorem inv_succ {X i S S' : Nat} (h : Inv X i S) (hc : check X i S S' = true) :
    Inv X (i + 1) S' := by
  obtain ⟨_, hg, hX⟩ := h
  simp only [check, Bool.and_eq_true] at hc
  have hi : i + 1 ≤ C := Nat.le_of_ble_eq_true hc.1
  have hm : (C - i) * B = (C - i - 1) * B + B := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hl := hc.2
  generalize hA : (X >>> (i * B)) % 2 ^ B = A at hl
  have key := loop_spec (K := (C - i) * B) (d := B) (w := 2 * ((C - i - 1) * B) + 1) (R := S') (A := A)
    B 0 S 0 ((C - i - 1) * B) (i * B) (by omega) (by omega) (by omega)
    (by rw [← hm]; exact hg) (fun i _ => Nat.zero_testBit i) hl
  obtain ⟨g, _, hb⟩ := key
  refine ⟨hi, ?_, fun t ht => ?_⟩
  · rw [show C - (i + 1) = C - i - 1 by omega, show (i + 1) * B = i * B + B from Nat.succ_mul i B]
    rw [show (C - i) * B - B = (C - i - 1) * B by omega] at g
    exact g
  · rw [Nat.succ_mul] at ht
    by_cases hlt : t < i * B
    · exact hX t hlt
    · have := hb (t - i * B) (by omega)
      rw [Nat.zero_add, ← hA, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        decide_eq_true (show t - i * B < B by omega), Bool.true_and, Nat.add_sub_cancel' (by omega)] at this
      exact this

/-! ### The computation -/

/-- Compiled run: the states between pieces and the center cells. -/
def compute : Array Nat × Nat := Id.run do
  let mut S := 2 ^ (C * B)
  let mut states := #[S]
  let mut X := 0
  for i in [0:C] do
    let K := (C - i) * B
    let mut acc := 0
    for j in [0:B] do
      acc := acc ||| (((S >>> K) % 2) <<< j)
      S := stepRow S
    S := (S >>> B) % 2 ^ (2 * ((C - i - 1) * B) + 1)
    X := X ||| (acc <<< (i * B))
    states := states.push S
  return (states, X)

open Lean Elab Command in
/-- Adds `prefixBits`, the states `state i`, and the theorem `inv i` for each piece, each one checked
by the kernel. -/
elab "add_pieces" : command => do
  let ns := `Rule30Period
  let (states, X) := compute
  let nat := mkConst ``Nat
  let addDef (n : Name) (v : Nat) : CommandElabM Unit := liftCoreM <| addDecl <| .defnDecl
    { name := n, levelParams := [], type := nat, value := mkRawNatLit v, hints := .abbrev, safety := .safe }
  let XC := mkConst (ns ++ `prefixBits)
  addDef (ns ++ `prefixBits) X
  let st (i : Nat) : Name := ns ++ Name.mkSimple s!"state{i}"
  let iv (i : Nat) : Name := ns ++ Name.mkSimple s!"inv{i}"
  for i in [0:C] do
    addDef (st (i + 1)) states[i + 1]!
    let S := if i = 0 then mkApp2 (mkConst ``HPow.hPow [0, 0, 0]) nat nat else mkConst (st i)
    let S ← if i = 0 then
        liftTermElabM do
          let e ← Term.elabTerm (← `(2 ^ (C * B))) (some nat)
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
      else pure S
    let S' := mkConst (st (i + 1))
    let i' := mkNatLit i
    let prev := if i = 0 then mkApp (mkConst ``inv_zero) XC else mkConst (iv i)
    let ok := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    liftCoreM <| addDecl <| .thmDecl
      { name := iv (i + 1), levelParams := []
        type := mkApp3 (mkConst ``Inv) XC (mkNatLit (i + 1)) S'
        value := mkApp6 (mkConst ``inv_succ) XC i' S S' prev ok }

set_option Elab.async false in
add_pieces

/-- `prefixBits` holds the first `C * B` cells of the center column. -/
theorem prefix_eq (t : Nat) (ht : t < C * B) : prefixBits.testBit t = center t :=
  inv129.2.2 t ht

/-! ### The block at `N` occurs at no earlier position -/

/-- Bit `i` of the result stays on while the block at `i` agrees with the block at `N`. -/
def occ (X M F : Nat) : Nat → Nat
  | 0 => F
  | l + 1 => occ X M F l &&& ((X >>> l) ^^^ (cond (X.testBit (M + l)) 0 F))

theorem occ_spec (X M : Nat) : ∀ l i, i < M → (∀ j, j < l → X.testBit (i + j) = X.testBit (M + j)) →
    (occ X M (2 ^ M - 1) l).testBit i = true
  | 0, i, hi, _ => by rw [occ, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  | l + 1, i, hi, h => by
    have e := h l (Nat.lt_succ_self l)
    rw [occ, Nat.testBit_and, occ_spec X M l i hi fun j hj => h j (by omega), Bool.true_and,
      Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm l i, e]
    cases X.testBit (M + l)
    · simp [Nat.testBit_two_pow_sub_one, hi]
    · simp

theorem occ_zero : occ prefixBits N (2 ^ N - 1) 40 = 0 := by decide +kernel

/-- **An eventual period needs `T + P > 262144`.** -/
theorem transient_add_period_gt (T P : Nat) (hP : 0 < P)
    (h : ∀ t, T ≤ t → center (t + P) = center t) : 262144 < T + P := by
  refine Nat.lt_of_not_le fun hle => ?_
  have hb := occ_spec prefixBits N 40 (N - P) (by show 262144 - P < 262144; omega) fun j hj => by
    rw [prefix_eq _ (by show 262144 - P + j < 129 * 2048; omega),
      prefix_eq _ (by show 262144 + j < 129 * 2048; omega)]
    have := h (262144 - P + j) (by omega)
    rw [show 262144 - P + j + P = 262144 + j by omega] at this
    exact this.symm
  rw [occ_zero, Nat.zero_testBit] at hb
  exact Bool.noConfusion hb

end Rule30Period
