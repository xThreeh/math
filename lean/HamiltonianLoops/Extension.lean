import HamiltonianLoops.Count
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-! # The number of Hamiltonian graphs, by adding one vertex -/

namespace HamiltonianLoops

open Finset

section

variable {V : Type*} [Fintype V]

/-- Some Hamiltonian path of `G` goes from `u` to `v`: an order of all the vertices that starts at `u` and ends at `v`,
in which consecutive vertices are adjacent. -/
def Joined (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p : Fin (Fintype.card V) ≃ V, (∀ i j : Fin (Fintype.card V), (j : ℕ) = i + 1 → G.Adj (p i) (p j)) ∧
    (∀ i : Fin (Fintype.card V), (i : ℕ) = 0 → p i = u) ∧ ∀ i : Fin (Fintype.card V), (i : ℕ) + 1 = Fintype.card V → p i = v

theorem Joined.symm {G : SimpleGraph V} {u v : V} : Joined G u v → Joined G v u := by
  rintro ⟨p, h, hu, hv⟩
  refine ⟨Fin.revPerm.trans p, fun i j hij => ?_, fun i hi => hv _ ?_, fun i hi => hu _ ?_⟩
  · refine (h _ _ ?_).symm
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  · simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  · simp only [Fin.revPerm_apply, Fin.val_rev]
    omega

/-- The graph `E(G)`: two vertices are adjacent if and only if some Hamiltonian path of `G` joins them. -/
def E (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ Joined G u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- The number of independent sets of a graph, including the empty set. -/
noncomputable def independentSets (G : SimpleGraph V) : ℕ :=
  (univ.filter fun S : Finset V => G.IsIndepSet (S : Set V)).card

/-- The order that starts at the new vertex and goes on with `p`. -/
def around (p : Fin (Fintype.card V) ≃ V) : Fin (Fintype.card V + 1) ≃ Option V :=
  (finSuccEquiv _).trans p.optionCongr

theorem around_zero (p : Fin (Fintype.card V) ≃ V) : around p 0 = none := by simp [around]

theorem around_succ (p : Fin (Fintype.card V) ≃ V) (i) : around p i.succ = some (p i) := by simp [around]

theorem eq_around (f : Fin (Fintype.card V + 1) ≃ Option V) (h : f 0 = none) : ∃ p, f = around p := by
  have h0 : ((finSuccEquiv _).symm.trans f) none = none := by simpa using h
  refine ⟨Equiv.removeNone ((finSuccEquiv _).symm.trans f), Equiv.ext fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [around_zero, h]
  · rw [around_succ, Equiv.removeNone_some _ ?_]
    · simp
    · refine Option.ne_none_iff_exists'.1 fun e => ?_
      simpa using ((finSuccEquiv _).symm.trans f).injective (e.trans h0.symm)

/-- A closed order through the new vertex is a path whose two ends are neighbors of the new vertex. -/
theorem around_cycle (h : 2 ≤ Fintype.card V) (H : SimpleGraph (Option V)) (p : Fin (Fintype.card V) ≃ V) :
    (∀ i, H.Adj (around p i) (around p (i + 1))) ↔
      (∀ i j : Fin (Fintype.card V), (j : ℕ) = i + 1 → H.Adj (some (p i)) (some (p j))) ∧
        (∀ i : Fin (Fintype.card V), (i : ℕ) = 0 → H.Adj none (some (p i))) ∧
        ∀ i : Fin (Fintype.card V), (i : ℕ) + 1 = Fintype.card V → H.Adj none (some (p i)) := by
  have next : ∀ (i : Fin (Fintype.card V + 1)), (i : ℕ) < Fintype.card V → ((i + 1 : Fin _) : ℕ) = i + 1 :=
    fun i hi => Fin.val_add_one_of_lt (Fin.lt_def.2 (by simpa using hi))
  have last : ∀ (i : Fin (Fintype.card V + 1)), (i : ℕ) = Fintype.card V → i + 1 = 0 := by
    intro i hi
    have : i = Fin.last _ := Fin.ext (by simpa using hi)
    rw [this, Fin.last_add_one]
  constructor
  · intro hc
    refine ⟨fun i j hij => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have := hc i.succ
      have e : i.succ + 1 = j.succ := Fin.ext (by rw [next _ (by simp; omega)]; simp; omega)
      rwa [e, around_succ, around_succ] at this
    · have := hc 0
      have e : (0 : Fin (Fintype.card V + 1)) + 1 = i.succ := Fin.ext (by rw [next _ (by simp; omega)]; simp; omega)
      rwa [e, around_succ, around_zero] at this
    · have := hc i.succ
      rw [last _ (by simpa using hi), around_succ, around_zero] at this
      exact this.symm
  · rintro ⟨h1, h2, h3⟩ i
    refine Fin.cases ?_ (fun i => ?_) i
    · have e : (0 : Fin (Fintype.card V + 1)) + 1 = (⟨0, by omega⟩ : Fin (Fintype.card V)).succ :=
        Fin.ext (by rw [next _ (by simp; omega)]; simp)
      rw [e, around_succ, around_zero]
      exact h2 _ rfl
    · by_cases hi : (i : ℕ) + 1 = Fintype.card V
      · rw [last _ (by simpa using hi), around_succ, around_zero]
        exact (h3 i hi).symm
      · have e : i.succ + 1 = (⟨i + 1, by omega⟩ : Fin (Fintype.card V)).succ :=
          Fin.ext (by rw [next _ (by simp; omega)]; simp)
        rw [e, around_succ, around_succ]
        exact h1 _ _ rfl

/-- With at least three vertices no edge of a closed order is used twice. -/
theorem edges_injective {n : ℕ} (h : 2 ≤ n) {W : Type*} (f : Fin (n + 1) ≃ W) :
    Function.Injective fun i => s(f i, f (i + 1)) := by
  intro i j hij
  simp only [Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    rw [h1, add_assoc] at h2
    have h3 : (1 + 1 : Fin (n + 1)) = 0 := by simpa using h2
    have h4 := congrArg Fin.val h3
    rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n + 1),
      Nat.mod_eq_of_lt (by omega)] at h4
    omega

/-- The graph with a new vertex is Hamiltonian if and only if a Hamiltonian path joins two neighbors of it. -/
theorem hamiltonian_iff (h : 2 ≤ Fintype.card V) (H : SimpleGraph (Option V)) :
    Hamiltonian H.Adj ↔ ∃ u v, H.Adj none (some u) ∧ H.Adj none (some v) ∧ Joined (H.comap some) u v := by
  unfold Hamiltonian
  rw [Fintype.card_option]
  change (∃ f : Fin (Fintype.card V + 1) ≃ Option V, (∀ i, H.Adj (f i) (f (i + 1))) ∧
    Function.Injective fun i => s(f i, f (i + 1))) ↔ _
  constructor
  · rintro ⟨f, hf, _⟩
    obtain ⟨p, hp⟩ := eq_around ((Equiv.addRight (f.symm none)).trans f) (by simp)
    have hc : ∀ i, H.Adj (around p i) (around p (i + 1)) := by
      intro i
      rw [← hp]
      have := hf (i + f.symm none)
      simpa [add_right_comm] using this
    obtain ⟨h1, h2, h3⟩ := (around_cycle h H p).1 hc
    refine ⟨p ⟨0, by omega⟩, p ⟨Fintype.card V - 1, by omega⟩, h2 _ rfl, h3 _ (by simp; omega), p, h1,
      fun i hi => ?_, fun i hi => ?_⟩
    · congr 1; exact Fin.ext hi
    · congr 1; exact Fin.ext (by simp; omega)
  · rintro ⟨u, v, hu, hv, p, h1, h2, h3⟩
    refine ⟨around p, (around_cycle h H p).2 ⟨h1, fun i hi => ?_, fun i hi => ?_⟩, edges_injective h _⟩
    · rwa [h2 i hi]
    · rwa [h3 i hi]

/-- A path between two vertices of a set is an edge of `E(G)` inside the set. -/
theorem joined_ne (h : 2 ≤ Fintype.card V) {G : SimpleGraph V} {u v : V} (hj : Joined G u v) : u ≠ v := by
  obtain ⟨p, _, h2, h3⟩ := hj
  rw [← h2 ⟨0, by omega⟩ rfl, ← h3 ⟨Fintype.card V - 1, by omega⟩ (by simp; omega)]
  intro e
  have := congrArg Fin.val (p.injective e)
  simp at this
  omega

open Classical in
/-- A graph with one more vertex is a graph and the set of neighbors of the new vertex. -/
noncomputable def extension : SimpleGraph (Option V) ≃ SimpleGraph V × Finset V where
  toFun H := (H.comap some, univ.filter fun v => H.Adj none (some v))
  invFun x :=
    { Adj := fun a b => match a, b with
        | some u, some v => x.1.Adj u v
        | some u, none => u ∈ x.2
        | none, some v => v ∈ x.2
        | none, none => False
      symm := ⟨by rintro (_ | u) (_ | v) h <;> first | exact h | exact h.symm⟩
      loopless := ⟨by rintro (_ | u) h; exacts [h, x.1.loopless.irrefl _ h]⟩ }
  left_inv H := by
    ext (_ | u) (_ | v)
    · simp
    · simp
    · simp [H.adj_comm]
    · simp
  right_inv x := by
    ext <;> simp

open Classical in
theorem card_extension (h : 2 ≤ Fintype.card V) :
    Fintype.card {H : SimpleGraph (Option V) // Hamiltonian H.Adj} =
      ∑ G : SimpleGraph V, (2 ^ Fintype.card V - independentSets (E G)) := by
  have key : ∀ H : SimpleGraph (Option V), Hamiltonian H.Adj ↔
      ¬ (E (extension H).1).IsIndepSet ((extension H).2 : Set V) := by
    intro H
    rw [hamiltonian_iff h]
    simp only [SimpleGraph.IsIndepSet, Set.Pairwise, not_forall, not_not, extension, Equiv.coe_fn_mk, coe_filter,
      mem_univ, true_and, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨u, v, hu, hv, hj⟩
      exact ⟨u, hu, v, hv, joined_ne h hj, joined_ne h hj, hj⟩
    · rintro ⟨u, hu, v, hv, _, _, hj⟩
      exact ⟨u, v, hu, hv, hj⟩
  rw [Fintype.card_congr (extension.subtypeEquiv
    (q := fun x => ¬ (E x.1).IsIndepSet (x.2 : Set V)) key), Fintype.card_subtype, card_filter,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun G _ => ?_
  rw [← card_filter, filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_finset,
    independentSets]

end

open Classical in
/-- The number of Hamiltonian simple graphs on `n` labeled vertices. -/
noncomputable def h (n : ℕ) : ℕ := Fintype.card {G : SimpleGraph (Fin n) // Hamiltonian G.Adj}

theorem hamiltonian_equiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) (G : SimpleGraph W) :
    Hamiltonian G.Adj ↔ Hamiltonian (G.comap e).Adj := by
  unfold Hamiltonian
  rw [← Fintype.card_congr e]
  constructor
  · rintro ⟨f, h1, h2⟩
    refine ⟨f.trans e.symm, by simpa using h1, fun i j hij => h2 ?_⟩
    have := congrArg (Sym2.map e) hij
    simpa using this
  · rintro ⟨f, h1, h2⟩
    refine ⟨f.trans e, by simpa using h1, fun i j hij => h2 ?_⟩
    have := congrArg (Sym2.map e.symm) hij
    simpa using this

open Classical in
theorem h_succ (m : ℕ) : h (m + 1) = Fintype.card {H : SimpleGraph (Option (Fin m)) // Hamiltonian H.Adj} :=
  Fintype.card_congr ((finSuccEquiv m).simpleGraph.subtypeEquiv (q := fun H => Hamiltonian H.Adj) fun G =>
    hamiltonian_equiv (finSuccEquiv m).symm G)

/-- The formula for `h(n)`: the sum is over the graphs `G` on `n - 1` labeled vertices. -/
theorem adding_a_vertex (n : ℕ) (hn : 3 ≤ n) :
    h n = ∑ G : SimpleGraph (Fin (n - 1)), (2 ^ (n - 1) - independentSets (E G)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = n - 1 := ⟨_, rfl⟩
  rw [← hm]
  obtain rfl : n = m + 1 := by omega
  have e := card_extension (V := Fin m) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at e
  rw [h_succ]
  convert e

end HamiltonianLoops
