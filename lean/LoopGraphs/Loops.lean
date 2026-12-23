import LoopGraphs.Connected
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Connected graphs with loops

A graph with at most one loop at each vertex and no multiple edges is given by a simple graph `G`
and the set `L` of the vertices that carry a loop. A loop adds two to the degree. The graph is
connected when `G` is. This file proves, with no hypothesis taken from the literature:

* `connLoopGraphical_iff`: for `n ≥ 1`, a partition of `2n` that is the list of degrees of such a
  graph is the list of degrees of a connected one if and only if it has at most `n + 1` parts and is
  not `2 + 2`;
* `card_loopGraphical`: for `n ≥ 3`, the partitions of `2n` that are degrees of such graphs are the
  ones that are degrees of connected graphs and `∑_{j < n - 1} p(j)` more.
-/

open Finset SimpleGraph

namespace LoopGraphs

open Classical in
/-- The degree of `v` in the graph `G` with loops at the vertices of `L`. -/
noncomputable def ldeg {V : Type} (G : SimpleGraph V) (L : Set V) (v : V) : ℕ :=
  (G.neighborSet v).ncard + if v ∈ L then 2 else 0

/-- The parts of `p` are the degrees of a graph with at most one loop at each vertex. -/
def LoopGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ (G : SimpleGraph (Fin p.parts.card)) (L : Set (Fin p.parts.card)),
    (univ : Finset (Fin p.parts.card)).val.map (ldeg G L) = p.parts

/-- The parts of `p` are the degrees of a connected graph with at most one loop at each vertex. -/
def ConnLoopGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ (G : SimpleGraph (Fin p.parts.card)) (L : Set (Fin p.parts.card)),
    (univ : Finset (Fin p.parts.card)).val.map (ldeg G L) = p.parts ∧ G.Connected

section absorb
variable {V : Type}

/-- Replace the edge `ab` by `za` and `zb`. -/
def absorb (G : SimpleGraph V) (z a b : V) (hza : z ≠ a) (hzb : z ≠ b) : SimpleGraph V where
  Adj c d := (G.Adj c d ∧ s(c, d) ≠ s(a, b)) ∨ s(c, d) = s(z, a) ∨ s(c, d) = s(z, b)
  symm := ⟨fun c d h => by rw [Sym2.eq_swap (a := d), G.adj_comm]; exact h⟩
  loopless := ⟨fun c h => by
    rcases h with h | h | h
    · exact h.1.ne rfl
    · simp only [Sym2.eq_iff] at h; grind
    · simp only [Sym2.eq_iff] at h; grind⟩

variable {G : SimpleGraph V} {L : Set V} {z a b : V}

/-- If `z` has a loop, trading it and the edge `ab` for `za` and `zb` keeps every degree. -/
theorem absorb_ldeg [Finite V] (hz : z ∈ L) (hab : G.Adj a b) (hn : ¬ G.Reachable z a)
    (hza : z ≠ a) (hzb : z ≠ b) (w : V) :
    ldeg (absorb G z a b hza hzb) (L \ {z}) w = ldeg G L w := by
  have n1 : ¬ G.Adj z a := fun h => hn h.reachable
  have n2 : ¬ G.Adj z b := fun h => hn (h.reachable.trans hab.symm.reachable)
  have n1' : ¬ G.Adj a z := fun h => n1 h.symm
  have n2' : ¬ G.Adj b z := fun h => n2 h.symm
  have hne := hab.ne
  have hba := hab.symm
  unfold ldeg
  by_cases h1 : w = z
  · subst h1
    have : (absorb G w a b hza hzb).neighborSet w = insert a (insert b (G.neighborSet w)) := by
      ext c; simp only [mem_neighborSet, absorb, Sym2.eq_iff, Set.mem_insert_iff]; grind
    rw [this, Set.ncard_insert_of_notMem (by simp [hne, n1]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simpa using n2) (Set.toFinite _)]
    simp [hz]
  suffices hs : ((absorb G z a b hza hzb).neighborSet w).ncard = (G.neighborSet w).ncard by
    rw [hs]
    by_cases hw : w ∈ L <;> simp [hw, h1]
  by_cases h2 : w = a
  · subst h2
    have : (absorb G z w b hza hzb).neighborSet w = insert z (G.neighborSet w \ {b}) := by
      ext c; simp only [mem_neighborSet, absorb, Sym2.eq_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]; grind
    rw [this, Set.ncard_exchange (by simpa using n1') (by simpa using hab)]
  by_cases h3 : w = b
  · subst h3
    have : (absorb G z a w hza hzb).neighborSet w = insert z (G.neighborSet w \ {a}) := by
      ext c; simp only [mem_neighborSet, absorb, Sym2.eq_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]; grind
    rw [this, Set.ncard_exchange (by simpa using n2') (by simpa using hba)]
  congr 1
  ext c; simp only [mem_neighborSet, absorb, Sym2.eq_iff]; grind

theorem absorb_reachable (hza : z ≠ a) (hzb : z ≠ b) :
    (∀ c d, G.Reachable c d → (absorb G z a b hza hzb).Reachable c d) ∧
      (absorb G z a b hza hzb).Reachable z a := by
  have h1 : (absorb G z a b hza hzb).Reachable z a := Adj.reachable (Or.inr (Or.inl rfl))
  have h2 : (absorb G z a b hza hzb).Reachable z b := Adj.reachable (Or.inr (Or.inr rfl))
  refine ⟨?_, h1⟩
  rintro c d ⟨w⟩
  induction w with
  | nil => exact Reachable.refl _
  | @cons c e d h _ ih =>
    refine Reachable.trans ?_ ih
    by_cases h3 : s(c, e) = s(a, b)
    · rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1.symm.trans h2
      · exact h2.symm.trans h1
    · exact Adj.reachable (Or.inl ⟨h, h3⟩)

/-- On three or more vertices there is a connected graph with all the degrees equal to two. -/
theorem exists_cycle [Fintype V] (h : 3 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V, H.Connected ∧ ∀ v, (H.neighborSet v).ncard = 2 := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨_, (Nat.sub_add_cancel h).symm⟩
  let e : V ≃ Fin (m + 3) := Fintype.equivFinOfCardEq hm
  let i : (cycleGraph (m + 3)).comap e ≃g cycleGraph (m + 3) := Iso.comap e _
  refine ⟨(cycleGraph (m + 3)).comap e, i.connected_iff.2 cycleGraph_connected, fun v => ?_⟩
  have h1 : ((cycleGraph (m + 3)).comap e).neighborSet v = e.symm '' (cycleGraph (m + 3)).neighborSet (e v) := by
    ext w
    simp only [mem_neighborSet, comap_adj, Set.mem_image]
    exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨x, h, rfl⟩; simpa using h⟩
  rw [h1, Set.ncard_image_of_injective _ e.symm.injective, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, card_neighborSet_eq_degree, cycleGraph_degree_three_le]

/-- A graph with loops, without isolated vertices and with at least `|V| - 1` edges, loops included,
can be replaced by a connected one with the same degrees, unless it is two vertices of degree two. -/
theorem exists_connected_loops [Fintype V] [Nonempty V] (G : SimpleGraph V) (L : Set V)
    (hpos : ∀ v, 0 < ldeg G L v)
    (he : ∀ (H : SimpleGraph V) (M : Set V), (∀ v, ldeg H M v = ldeg G L v) →
      Nat.card V ≤ Nat.card H.edgeSet + M.ncard + 1)
    (h2 : ¬ (Fintype.card V = 2 ∧ ∀ v, ldeg G L v = 2)) :
    ∃ (H : SimpleGraph V) (M : Set V), (∀ v, ldeg H M v = ldeg G L v) ∧ H.Connected := by
  let S : Set (SimpleGraph V × Set V) := {H | ∀ v, ldeg H.1 H.2 v = ldeg G L v}
  let R : SimpleGraph V → Set (V × V) := fun H => {p | H.Reachable p.1 p.2}
  obtain ⟨⟨H, M⟩, hHS, hmax⟩ := Set.exists_max_image S (fun H => (R H.1).ncard) (Set.toFinite _)
    ⟨(G, L), fun _ => rfl⟩
  have hHS' : ∀ v, ldeg H M v = ldeg G L v := hHS
  rcases M.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · have hd : ∀ (K : SimpleGraph V) v, ldeg K ∅ v = (K.neighborSet v).ncard := by simp [ldeg]
    obtain ⟨K, hK, hc⟩ := exists_connected H (fun v => by rw [← hd, hHS']; exact hpos v)
      (fun K hK => by simpa using he K ∅ fun v => by rw [hd, hK, ← hd, hHS'])
    exact ⟨K, ∅, fun v => by rw [hd, hK, ← hd, hHS'], hc⟩
  -- every edge lies in the component of every vertex with a loop
  have key : ∀ z ∈ M, ∀ a b, H.Adj a b → H.Reachable z a := by
    intro z hz a b hab
    by_contra hn
    have hza : z ≠ a := fun h => hn (h ▸ Reachable.refl _)
    have hzb : z ≠ b := fun h => hn (h ▸ hab.symm.reachable)
    obtain ⟨r1, r2⟩ := absorb_reachable (G := H) hza hzb
    have hlt : (R H).ncard < (R (absorb H z a b hza hzb)).ncard := by
      refine Set.ncard_lt_ncard ⟨fun p hp => r1 _ _ hp, fun hsub => hn ?_⟩ (Set.toFinite _)
      exact hsub (show (z, a) ∈ R (absorb H z a b hza hzb) from r2)
    have := hmax (absorb H z a b hza hzb, M \ {z})
      fun w => (absorb_ldeg hz hab hn hza hzb w).trans (hHS' w)
    exact absurd this (not_le.2 hlt)
  by_cases hc : H.Connected
  · exact ⟨H, M, hHS', hc⟩
  obtain ⟨w, hw⟩ : ∃ w, ¬ H.Reachable z w := by
    by_contra hall
    push Not at hall
    exact hc ⟨fun a b => (hall a).symm.trans (hall b)⟩
  have hwM : w ∈ M := by
    by_contra hwM
    have h0 : 0 < (H.neighborSet w).ncard := by
      have := hpos w
      rw [← hHS'] at this
      simpa [ldeg, hwM] using this
    obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).1 h0
    exact hw (key z hz w y hy)
  have hno : ∀ a b, ¬ H.Adj a b := fun a b hab =>
    hw ((key z hz a b hab).trans (key w hwM a b hab).symm)
  have hall : ∀ v, ldeg G L v = 2 := by
    intro v
    have h0 : (H.neighborSet v).ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      ext y; simpa using hno v y
    have h1 := hpos v
    rw [← hHS'] at h1 ⊢
    unfold ldeg at h1 ⊢
    rw [h0] at h1 ⊢
    split_ifs at h1 ⊢ <;> omega
  have hcard : 1 < Fintype.card V :=
    Fintype.one_lt_card_iff.2 ⟨z, w, fun h => hw (h ▸ Reachable.refl _)⟩
  obtain ⟨K, hK, hK2⟩ := exists_cycle (V := V) (by
    have : Fintype.card V ≠ 2 := fun h => h2 ⟨h, hall⟩
    omega)
  exact ⟨K, ∅, fun v => by rw [hall v]; simp [ldeg, hK2 v], hK⟩

end absorb

/-! ### Partitions -/

theorem sum_ldeg {V : Type} [Fintype V] (G : SimpleGraph V) (L : Set V) :
    ∑ v, ldeg G L v = 2 * (Nat.card G.edgeSet + L.ncard) := by
  classical
  have h1 : ∑ v, (G.neighborSet v).ncard = 2 * Nat.card G.edgeSet := sum_degs G
  have h2 : ∑ v, (if v ∈ L then 2 else 0) = 2 * L.ncard := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
    congr 2
    ext; simp
  unfold ldeg
  rw [sum_add_distrib, h1, mul_add, ← h2]

/-- For `n ≥ 1`, a partition of `2n` that is realized by a graph with loops is realized by a
connected one if and only if it has at most `n + 1` parts and is not `2 + 2`. -/
theorem connLoopGraphical_iff {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (2 * n))
    (hp : LoopGraphical p) :
    ConnLoopGraphical p ↔ p.parts.card ≤ n + 1 ∧ p.parts ≠ {2, 2} := by
  have edges : ∀ (G : SimpleGraph (Fin p.parts.card)) (L : Set (Fin p.parts.card)),
      (univ : Finset (Fin p.parts.card)).val.map (ldeg G L) = p.parts →
        Nat.card G.edgeSet + L.ncard = n := by
    intro G L hG
    have h1 := sum_ldeg G L
    have h2 : ∑ v, ldeg G L v = p.parts.sum := congrArg Multiset.sum hG
    rw [h2, p.parts_sum] at h1
    omega
  constructor
  · rintro ⟨G, L, hG, hc⟩
    refine ⟨?_, fun h22 => ?_⟩
    · have := hc.card_vert_le_card_edgeSet_add_one
      have := edges G L hG
      rw [Nat.card_fin] at *
      omega
    · have hk : p.parts.card = 2 := by rw [h22]; rfl
      have hdeg : ∀ v, ldeg G L v = 2 := by
        intro v
        have : ldeg G L v ∈ p.parts :=
          Multiset.mem_of_le hG.le (Multiset.mem_map.2 ⟨v, mem_univ v, rfl⟩)
        simpa using Multiset.mem_of_le h22.le this
      have hsmall : ∀ v, (G.neighborSet v).ncard ≤ 1 := by
        intro v
        have h1 : (G.neighborSet v) ⊆ {v}ᶜ := fun y hy => by simpa using (G.ne_of_adj hy).symm
        have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
        have h3 := Set.ncard_add_ncard_compl ({v} : Set (Fin p.parts.card))
        rw [Set.ncard_singleton, Nat.card_fin] at h3
        omega
      have hno : ∀ v y, ¬ G.Adj v y := by
        intro v y hy
        have h1 : 0 < (G.neighborSet v).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨y, hy⟩
        have h2 := hsmall v
        have h3 := hdeg v
        unfold ldeg at h3
        split_ifs at h3 <;> omega
      obtain ⟨w⟩ := hc.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
      cases w with
      | cons h _ => exact hno _ _ h
  · rintro ⟨hle, h22⟩
    obtain ⟨G, L, hG⟩ := hp
    have hne : p.parts.card ≠ 0 := by
      intro h0
      have := p.parts_sum
      rw [Multiset.card_eq_zero.1 h0, Multiset.sum_zero] at this
      omega
    have : Nonempty (Fin p.parts.card) := ⟨⟨0, by omega⟩⟩
    have same : ∀ (H : SimpleGraph (Fin p.parts.card)) (M : Set (Fin p.parts.card)),
        (∀ v, ldeg H M v = ldeg G L v) →
          (univ : Finset (Fin p.parts.card)).val.map (ldeg H M) = p.parts :=
      fun H M h => (Multiset.map_congr rfl fun v _ => h v).trans hG
    obtain ⟨H, M, hH, hc⟩ := exists_connected_loops G L
      (fun v => p.parts_pos (Multiset.mem_of_le hG.le (Multiset.mem_map.2 ⟨v, mem_univ v, rfl⟩)))
      (fun H M h => by have := edges H M (same H M h); rw [Nat.card_fin]; omega)
      (by
        rintro ⟨hk, hall⟩
        rw [Fintype.card_fin] at hk
        refine h22 ?_
        have h1 : ∀ i ∈ p.parts, i = 2 := by
          intro i hi
          rw [← hG] at hi
          obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hi
          exact hall v
        rw [Multiset.eq_replicate_card.2 h1, hk]; rfl)
    exact ⟨H, M, same H M hH, hc⟩

theorem Graphical.loopGraphical {N : ℕ} {p : Nat.Partition N} (h : Graphical p) :
    LoopGraphical p := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, ∅, Eq.trans (Multiset.map_congr rfl fun v _ => ?_) hG⟩
  simp [ldeg]

open Classical in
/-- For `n ≥ 3`, all but `p(0) + p(1) + ... + p(n-2)` of the partitions of `2n` that are realized by
a graph with loops are realized by a connected one. -/
theorem card_loopGraphical (n : ℕ) (hn : 3 ≤ n) :
    (univ.filter fun p : Nat.Partition (2 * n) => LoopGraphical p).card =
      (univ.filter fun p : Nat.Partition (2 * n) => ConnLoopGraphical p).card +
        ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) := by
  have h22 : ∀ p : Nat.Partition (2 * n), p.parts ≠ {2, 2} := by
    intro p h
    have := p.parts_sum
    rw [h] at this
    simp at this
    omega
  rw [← card_many_parts n, ← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hp
      rw [connLoopGraphical_iff (by omega) p hp]
      have := h22 p
      by_cases h : p.parts.card ≤ n + 1
      · exact Or.inl ⟨h, this⟩
      · right; omega
    · rintro (⟨G, L, hG, -⟩ | h)
      · exact ⟨G, L, hG⟩
      · exact (graphical_of_many_parts p (by omega)).loopGraphical
  · refine disjoint_left.2 fun p hp hq => ?_
    simp only [mem_filter, mem_univ, true_and] at hp hq
    have := ((connLoopGraphical_iff (by omega) p (let ⟨G, L, hG, _⟩ := hp; ⟨G, L, hG⟩)).1 hp).1
    omega

end LoopGraphs
