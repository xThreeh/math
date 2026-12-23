import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! # Directed Hamiltonian paths and one more vertex -/

namespace HamiltonianPaths

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `l` is a Hamiltonian path of the digraph induced on `X`. -/
def Path (D : V → V → Prop) (X : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ X) ∧ l.IsChain D

/-- The last vertices of the Hamiltonian paths of `D[X]`. -/
def E (D : V → V → Prop) (X : Finset V) : Set V := {u | ∃ l, Path D X l ∧ l.getLast? = some u}

/-- The first vertices of the Hamiltonian paths of `D[X]`. -/
def S (D : V → V → Prop) (X : Finset V) : Set V := {w | ∃ l, Path D X l ∧ l.head? = some w}

/-- The union of the sets `S (V \ X)` over the sets `X ≠ V` with `u ∈ E X`. -/
def T (D : V → V → Prop) (u : V) : Set V := {w | ∃ X, X ≠ univ ∧ u ∈ E D X ∧ w ∈ S D Xᶜ}

/-- The digraph with a new vertex `none`, its in-neighbors `I` and its out-neighbors `O`. -/
def extend (D : V → V → Prop) (I O : Finset V) : Option V → Option V → Prop
  | some u, some v => D u v
  | some u, none => u ∈ I
  | none, some w => w ∈ O
  | none, none => False

omit [Fintype V] [DecidableEq V] in
theorem eq_map_some : ∀ l : List (Option V), none ∉ l → ∃ a : List V, l = a.map some
  | [], _ => ⟨[], rfl⟩
  | none :: _, h => (h (by simp)).elim
  | some x :: l, h => by
    obtain ⟨a, rfl⟩ := eq_map_some l (fun h' => h (by simp [h']))
    exact ⟨x :: a, rfl⟩

/-- A Hamiltonian path of the extended digraph is a path before the new vertex and a path after it. -/
theorem split (D : V → V → Prop) (I O : Finset V) :
    (∃ l, Path (extend D I O) univ l) ↔ ∃ a b : List V, (a ++ b).Nodup ∧ (∀ v, v ∈ a ++ b) ∧
      a.IsChain D ∧ b.IsChain D ∧ (∀ u ∈ a.getLast?, u ∈ I) ∧ ∀ w ∈ b.head?, w ∈ O := by
  have chain : ∀ a b : List V, (a.map some ++ none :: b.map some).IsChain (extend D I O) ↔
      a.IsChain D ∧ b.IsChain D ∧ (∀ u ∈ a.getLast?, u ∈ I) ∧ ∀ w ∈ b.head?, w ∈ O := by
    intro a b
    rw [List.isChain_append, List.isChain_cons, List.isChain_map, List.isChain_map]
    have h1 : (∀ y ∈ (b.map some).head?, extend D I O none y) ↔ ∀ w ∈ b.head?, w ∈ O := by
      cases b <;> simp [extend]
    have h2 : (∀ x ∈ (a.map some).getLast?, ∀ y ∈ (none :: b.map some).head?, extend D I O x y) ↔
        ∀ u ∈ a.getLast?, u ∈ I := by
      rw [List.getLast?_map]
      cases a.getLast? <;> simp [extend]
    rw [h1, h2]
    simp only [extend]
    tauto
  constructor
  · rintro ⟨l, hn, hm, hc⟩
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((hm none).2 (mem_univ _))
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hn
    obtain ⟨a, rfl⟩ := eq_map_some p hn.1.1
    obtain ⟨b, rfl⟩ := eq_map_some q hn.1.2
    refine ⟨a, b, ?_, fun v => ?_, (chain a b).1 hc⟩
    · rw [← List.map_append] at hn
      exact hn.2.of_map _
    · have := (hm (some v)).2 (mem_univ _)
      simpa using this
  · rintro ⟨a, b, hn, hm, h⟩
    refine ⟨a.map some ++ none :: b.map some, ?_, ?_, (chain a b).2 h⟩
    · rw [List.nodup_middle, List.nodup_cons, ← List.map_append]
      exact ⟨by simp, hn.map (Option.some_injective _)⟩
    · intro v
      cases v with
      | none => simp
      | some v => have := hm v; simpa using this

/-- The criterion for the extended digraph. -/
theorem no_path_iff [Nonempty V] (D : V → V → Prop) (I O : Finset V) :
    (¬ ∃ l, Path (extend D I O) univ l) ↔
      (∀ u ∈ I, u ∉ E D univ) ∧ ∀ w ∈ O, w ∉ S D univ ∧ ∀ u ∈ I, w ∉ T D u := by
  rw [split]
  constructor
  · intro h
    refine ⟨?_, fun w hw => ⟨?_, ?_⟩⟩
    · rintro u hu ⟨l, ⟨h1, h2, h3⟩, h4⟩
      exact h ⟨l, [], by simpa using h1, by simpa using h2, h3, by simp, by simpa [h4] using hu, by simp⟩
    · rintro ⟨l, ⟨h1, h2, h3⟩, h4⟩
      exact h ⟨[], l, by simpa using h1, by simpa using h2, by simp, h3, by simp, by simpa [h4] using hw⟩
    · rintro u hu ⟨X, _, ⟨a, ⟨a1, a2, a3⟩, a4⟩, ⟨b, ⟨b1, b2, b3⟩, b4⟩⟩
      refine h ⟨a, b, ?_, ?_, a3, b3, by simpa [a4] using hu, by simpa [b4] using hw⟩
      · refine List.nodup_append'.2 ⟨a1, b1, fun x hx hx' => ?_⟩
        exact mem_compl.1 ((b2 x).1 hx') ((a2 x).1 hx)
      · intro v
        rw [List.mem_append, a2, b2, mem_compl]
        exact em _
  · rintro ⟨h1, h2⟩ ⟨a, b, hn, hm, ha, hb, hI, hO⟩
    rw [List.nodup_append'] at hn
    rcases a.eq_nil_or_concat with rfl | ⟨a', u, rfl⟩
    · cases b with
      | nil => obtain ⟨v⟩ := ‹Nonempty V›; simpa using hm v
      | cons w b =>
        exact (h2 w (hO w (by simp))).1 ⟨w :: b, ⟨hn.2.1, by simpa using hm, hb⟩, rfl⟩
    · have hu : u ∈ I := hI u (by simp)
      cases b with
      | nil => exact h1 u hu ⟨_, ⟨hn.1, by simpa using hm, ha⟩, by simp⟩
      | cons w b =>
        refine (h2 w (hO w (by simp))).2 u hu ⟨(a'.concat u).toFinset, ?_, ⟨_, ⟨hn.1, by simp [or_comm], ha⟩, by simp⟩,
          ⟨_, ⟨hn.2.1, fun v => ?_, hb⟩, rfl⟩⟩
        · intro h
          have : w ∈ (a'.concat u).toFinset := h ▸ mem_univ _
          exact hn.2.2 (List.mem_toFinset.1 this) (by simp)
        · rw [mem_compl, List.mem_toFinset]
          constructor
          · exact fun hv hv' => hn.2.2 hv' hv
          · exact fun hv => (List.mem_append.1 (hm v)).resolve_left hv

/-- For given `D` and `I`, the admissible sets `O` are those that avoid a set of `m` vertices, and there are
`2 ^ (|V| - m)` of them. -/
theorem card_avoid (U : Finset V) :
    (univ.filter fun O : Finset V => ∀ w ∈ O, w ∉ U).card = 2 ^ (Fintype.card V - U.card) := by
  rw [← card_compl, ← card_powerset]
  congr 1
  ext O
  simp [subset_iff]

open Classical in
/-- The digraphs without a Hamiltonian path are the complement of those that have one. A digraph without loops
is its set of arcs. -/
theorem card_no_path :
    (univ.filter fun A : Finset {x : V × V // x.1 ≠ x.2} =>
        ¬ ∃ l, Path (fun u v => ∃ h : u ≠ v, ⟨(u, v), h⟩ ∈ A) univ l).card =
      2 ^ (Fintype.card V * (Fintype.card V - 1)) -
        (univ.filter fun A : Finset {x : V × V // x.1 ≠ x.2} =>
          ∃ l, Path (fun u v => ∃ h : u ≠ v, ⟨(u, v), h⟩ ∈ A) univ l).card := by
  have h : Fintype.card {x : V × V // x.1 ≠ x.2} = Fintype.card V * (Fintype.card V - 1) := by
    rw [Fintype.card_subtype, Nat.mul_sub_one]
    have := offDiag_card (univ : Finset V)
    rw [card_univ] at this
    rw [← this]
    congr 1
    ext x
    simp
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_finset, h]

end HamiltonianPaths
