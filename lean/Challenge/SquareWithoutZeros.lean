import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Option

namespace SquareWithoutZeros

open Finset

/-- Every ordered pair is joined by a walk of length two. -/
def Good {V : Type*} (M : V → V → Prop) : Prop := ∀ i j, ∃ k, M i k ∧ M k j

/-- The square of a matrix of zeros and ones has no zero entry exactly when its relation is `Good`. -/
theorem square_ne_zero {V : Type*} [Fintype V] (M : V → V → Prop) [∀ i j, Decidable (M i j)] :
    (∀ i j, ((Matrix.of fun i j => if M i j then (1 : ℕ) else 0) *
      (Matrix.of fun i j => if M i j then (1 : ℕ) else 0)) i j ≠ 0) ↔ Good M := by
  sorry

variable {V : Type*}

/-- The relation `A` with a new vertex `none`: `c` are its in-neighbours, `r` its out-neighbours and
`l` says whether it has a loop. -/
def extend (A : V → V → Prop) (c r : Set V) (l : Prop) : Option V → Option V → Prop
  | some i, some j => A i j
  | some i, none => i ∈ c
  | none, some j => j ∈ r
  | none, none => l

/-- The four conditions of the extension. -/
theorem good_extend (A : V → V → Prop) (c r : Set V) (l : Prop) :
    Good (extend A c r l) ↔
      (∀ i j, (¬ ∃ k, A i k ∧ A k j) → i ∈ c ∧ j ∈ r) ∧
      (∀ i, (∃ k, A i k ∧ k ∈ c) ∨ (l ∧ i ∈ c)) ∧
      (∀ j, (∃ k, k ∈ r ∧ A k j) ∨ (l ∧ j ∈ r)) ∧
      ((∃ k, k ∈ r ∧ k ∈ c) ∨ l) := by
  sorry

open Classical in
/-- The sets of in-neighbours that satisfy the conditions on columns. -/
noncomputable def C [Fintype V] (A : V → V → Prop) (l : Prop) : Finset (Finset V) :=
  univ.filter fun c => (∀ i j, (¬ ∃ k, A i k ∧ A k j) → i ∈ c) ∧
    ∀ i, (∃ k, A i k ∧ k ∈ c) ∨ (l ∧ i ∈ c)

open Classical in
/-- The sets of out-neighbours that satisfy the conditions on rows. -/
noncomputable def R [Fintype V] (A : V → V → Prop) (l : Prop) : Finset (Finset V) :=
  univ.filter fun r => (∀ i j, (¬ ∃ k, A i k ∧ A k j) → j ∈ r) ∧
    ∀ j, (∃ k, k ∈ r ∧ A k j) ∨ (l ∧ j ∈ r)

open Classical in
/-- The number of extensions of `A`. -/
theorem card_extensions [Fintype V] (A : V → V → Prop) :
    (univ.filter fun x : (Finset V × Finset V) × Bool =>
        Good (extend A x.1.1 x.1.2 (x.2 = true))).card =
      (C A True).card * (R A True).card + ((C A False).card * (R A False).card -
        ∑ c ∈ C A False, ((R A False).filter fun r => Disjoint r c).card) := by
  sorry

open Classical in
/-- The sum that gives `a(n)` from the matrices of order `n - 1`. -/
theorem card_good [Fintype V] :
    (univ.filter fun M : Option V → Option V → Prop => Good M).card =
      ∑ A : V → V → Prop, ((C A True).card * (R A True).card +
        ((C A False).card * (R A False).card -
          ∑ c ∈ C A False, ((R A False).filter fun r => Disjoint r c).card)) := by
  sorry

/-- Renaming the vertices. -/
instance rename : MulAction (Equiv.Perm V) {M : V → V → Prop // Good M} where
  smul σ M := ⟨fun i j => M.1 (σ⁻¹ i) (σ⁻¹ j), fun i j => by
    obtain ⟨k, h1, h2⟩ := M.2 (σ⁻¹ i) (σ⁻¹ j)
    exact ⟨σ k, by simpa using h1, by simpa using h2⟩⟩
  one_smul M := rfl
  mul_smul σ τ M := by
    apply Subtype.ext; funext i j
    change M.1 ((σ * τ)⁻¹ i) ((σ * τ)⁻¹ j) = M.1 (τ⁻¹ (σ⁻¹ i)) (τ⁻¹ (σ⁻¹ j))
    simp [mul_inv_rev]

/-- The numbers of matrices fixed by the even permutations add up to a multiple of `n! / 2`. -/
theorem symmetry [Fintype V] [DecidableEq V] [Nontrivial V] :
    (Fintype.card V).factorial / 2 ∣ ∑ σ : alternatingGroup V,
      Nat.card (MulAction.fixedBy {M : V → V → Prop // Good M} σ) := by
  sorry

/-- The three conditions on the rows, where `z` is the last vertex. -/
theorem good_rows (M : V → V → Prop) (z : V) :
    Good M ↔
      (∀ i, i ≠ z → ¬ M i z → ∀ j, ∃ k, M i k ∧ M k j) ∧
      (∀ i, i ≠ z → M i z → ∀ j, (¬ ∃ k, k ≠ z ∧ M i k ∧ M k j) → M z j) ∧
      (∀ j, (∃ k, k ≠ z ∧ M z k ∧ M k j) ∨ (M z z ∧ M z j)) := by
  sorry

/-- The condition on the first rows, which does not depend on the last one. -/
def FirstRows (A : V → Option V → Prop) : Prop :=
  ∀ i, ¬ A i none → ∀ j, ∃ k, A i (some k) ∧ A k j

/-- The two conditions on the last row. -/
def LastRow (A : V → Option V → Prop) (b : Option V → Prop) : Prop :=
  (∀ i, A i none → ∀ j, (¬ ∃ k, A i (some k) ∧ A k j) → b j) ∧
    ∀ j, (∃ k, b (some k) ∧ A k j) ∨ (b none ∧ b j)

open Classical in
/-- The sum that gives `a(n)` from the choices of the first `n - 1` rows. -/
theorem card_rows [Fintype V] :
    (univ.filter fun M : Option V → Option V → Prop => Good M).card =
      ∑ A ∈ univ.filter fun A : V → Option V → Prop => FirstRows A,
        (univ.filter fun b => LastRow A b).card := by
  sorry

open Classical in
/-- The number of matrices with a given row `v` depends only on the size of that row and on its loop. -/
theorem card_first_row [Fintype V] (v : V) (N N' : Finset V) (hv : v ∈ N ↔ v ∈ N')
    (hc : N.card = N'.card) :
    (univ.filter fun M : V → V → Prop => Good M ∧ ∀ j, M v j ↔ j ∈ N).card =
      (univ.filter fun M : V → V → Prop => Good M ∧ ∀ j, M v j ↔ j ∈ N').card := by
  sorry

/-! The program of `SquareWithoutZeros.Program`, copied with the same instances as in the core of Lean. -/

section Program

attribute [local instance high] instPowNat

/-- The set of the `t < k` with `p t`, as bits. -/
@[specialize] def bits (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => bits p k + if p k then 2 ^ k else 0

/-- Whether `p t` holds for some `t < k`. -/
@[specialize] def anyBelow (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => anyBelow p k || p k

/-- The words `f t` for `t < k`, joined by `and`. -/
@[specialize] def allBelow (f : Nat → UInt64) : Nat → UInt64
  | 0 => 0xFFFFFFFFFFFFFFFF
  | k + 1 => allBelow f k &&& f k

/-- `acc + f a + f (a + 1) + ... + f (a + k - 1)`. -/
@[specialize] def sumFrom (f : Nat → Nat) (a : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => sumFrom f (a + 1) k (acc + f a)

/-- The family of the sets `t < 2 ^ m` with `p t`. -/
def fam (m : Nat) (p : Nat → Bool) : UInt64 := UInt64.ofNat (bits p (2 ^ m))

/-- The families `fam m (p s)` for the sets `s < 2 ^ m`. -/
def famTable (m : Nat) (p : Nat → Nat → Bool) : Array UInt64 := Array.ofFn fun s : Fin (2 ^ m) => fam m (p s.1)

/-- The number of bits of `x` below `k`. -/
def ones (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => ones x k + if x.testBit k then 1 else 0

/-- The number of bits of each number of 16 bits. -/
def onesTable : Array Nat := Array.ofFn fun x : Fin 65536 => ones x.1 16

/-- The number of bits of a word. -/
def pop (T : Array Nat) (x : UInt64) : Nat :=
  T.getD (x &&& 0xFFFF).toNat 0 + T.getD ((x >>> 16) &&& 0xFFFF).toNat 0 +
    T.getD ((x >>> 32) &&& 0xFFFF).toNat 0 + T.getD (x >>> 48).toNat 0

/-- The tables that the program uses. -/
structure Tables where
  /-- The families of the sets that meet `s`. -/
  meets : Array UInt64
  /-- The families of the sets that contain `s`. -/
  contains : Array UInt64
  /-- The families of the sets disjoint from `s`. -/
  disjoint : Array UInt64
  /-- `onesTable`. -/
  ones : Array Nat

/-- The tables for `m` vertices. -/
def tables (m : Nat) : Tables where
  meets := famTable m fun s t => s &&& t != 0
  contains := famTable m fun s t => s &&& t == s
  disjoint := famTable m fun s t => s &&& t == 0
  ones := onesTable

/-- Row `i` of the relation: the out-neighbours of `i`. -/
def row (m code i : Nat) : Nat := code / 2 ^ (m * i) % 2 ^ m

/-- The vertices `j` reached from `i` by a walk of length two. -/
def reach (m code i : Nat) : Nat :=
  bits (fun j => anyBelow (fun k => (row m code i).testBit k && (row m code k).testBit j) m) m

/-- Column `j`: the in-neighbours of `j`. -/
def column (m code j : Nat) : Nat := bits (fun k => (row m code k).testBit j) m

/-- The vertices `i` from which some vertex is not reached. -/
def zeroRows (m code : Nat) : Nat := bits (fun i => anyBelow (fun j => !(reach m code i).testBit j) m) m

/-- The vertices `j` that some vertex does not reach. -/
def zeroColumns (m code : Nat) : Nat := bits (fun j => anyBelow (fun i => !(reach m code i).testBit j) m) m

/-- The family `C A l` of `card_good`. -/
def famC (T : Tables) (m code : Nat) (l : Bool) : UInt64 :=
  T.contains.getD (zeroRows m code) 0 &&&
    allBelow (fun i => T.meets.getD (row m code i) 0 ||| if l then T.contains.getD (2 ^ i) 0 else 0) m

/-- The family `R A l` of `card_good`. -/
def famR (T : Tables) (m code : Nat) (l : Bool) : UInt64 :=
  T.contains.getD (zeroColumns m code) 0 &&&
    allBelow (fun j => T.meets.getD (column m code j) 0 ||| if l then T.contains.getD (2 ^ j) 0 else 0) m

/-- The number of extensions of the relation `code`, as in `card_extensions`. -/
def extensions (T : Tables) (m code : Nat) : Nat :=
  let c1 := famC T m code true
  let r1 := famR T m code true
  let c0 := famC T m code false
  let r0 := famR T m code false
  let d := sumFrom (fun t => if (c0 >>> t.toUInt64) &&& 1 != 0 then pop T.ones (r0 &&& T.disjoint.getD t 0) else 0)
    0 (2 ^ m) 0
  pop T.ones c1 * pop T.ones r1 + (pop T.ones c0 * pop T.ones r0 - d)

/-- The sum of `f` over `[a, a + k)`, split into 64 tasks that run in parallel. -/
def parallelSum (f : Nat → Nat) (k : Nat) : Nat :=
  let parts := (List.range 64).map fun h =>
    Task.spawn fun _ => sumFrom f (h * k / 64) ((h + 1) * k / 64 - h * k / 64) 0
  parts.foldl (fun acc t => acc + t.get) 0

/-- The number of binary matrices of order `m + 1` whose square has no zero entry, for `m ≤ 6`. -/
def total (m : Nat) : Nat :=
  let T := tables m
  parallelSum (extensions T m) (2 ^ (m * m))

/-- `m` and the number for the order `m + 1`, from Table 1 of the paper. -/
def table : List (Nat × Nat) :=
  [(1, 3), (2, 73), (3, 6003), (4, 2318521), (5, 4132876803), (6, 32246907334993)]

end Program

open Classical in
/-- `total m` is the number of binary matrices of order `m + 1` whose square has no zero entry, for `m ≤ 6`. -/
theorem card_eq_total {m : ℕ} (hm : m ≤ 6) :
    (univ.filter fun M : Fin (m + 1) → Fin (m + 1) → Prop => Good M).card = total m := by
  sorry

open Classical in
/-- If every value printed by the program equals the table, the table is correct. -/
theorem values (h : ∀ x ∈ table, total x.1 = x.2) :
    ∀ x ∈ table, (univ.filter fun M : Fin (x.1 + 1) → Fin (x.1 + 1) → Prop => Good M).card = x.2 := by
  sorry

end SquareWithoutZeros
