import Mathlib

/-!
# Connected graphical partitions

A partition of `2n` is graphical when its parts are the degrees of a simple graph, and connected
graphical when one of these graphs is connected. This file proves, with no hypothesis taken from
the literature, `connGraphical_iff`: for `n ≥ 1`, a graphical partition of `2n` is connected
graphical if and only if it has at most `n + 1` parts.
-/

open Finset SimpleGraph

namespace ConnectedGraphicalPartitions

/-- The multiset of the degrees of a graph. -/
noncomputable def degs {V : Type} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  (univ : Finset V).val.map fun v => (G.neighborSet v).ncard

/-- The parts of `p` are the degrees of a simple graph. -/
def Graphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ G : SimpleGraph (Fin p.parts.card), degs G = p.parts

/-- The parts of `p` are the degrees of a connected simple graph. -/
def ConnGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ G : SimpleGraph (Fin p.parts.card), degs G = p.parts ∧ G.Connected

/-! ### The switch that joins two components -/

section switch
variable {V : Type}

/-- Replace the edges `uv` and `xy` by `ux` and `vy`. -/
def switch (G : SimpleGraph V) (u v x y : V) (hux : u ≠ x) (hvy : v ≠ y) : SimpleGraph V where
  Adj a b := (G.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(x, y)) ∨ s(a, b) = s(u, x) ∨ s(a, b) = s(v, y)
  symm := ⟨fun a b h => by rw [Sym2.eq_swap (a := b), G.adj_comm]; exact h⟩
  loopless := ⟨fun a h => by
    rcases h with h | h | h
    · exact h.1.ne rfl
    · simp only [Sym2.eq_iff] at h; grind
    · simp only [Sym2.eq_iff] at h; grind⟩

variable {G : SimpleGraph V} {u v x y : V}

theorem switch_ncard [Finite V] (huv : G.Adj u v) (hxy : G.Adj x y) (hn : ¬ G.Reachable u x)
    (hux : u ≠ x) (hvy : v ≠ y) (w : V) :
    ((switch G u v x y hux hvy).neighborSet w).ncard = (G.neighborSet w).ncard := by
  have huy : ¬ G.Reachable u y := fun h => hn (h.trans hxy.symm.reachable)
  have hvx : ¬ G.Reachable v x := fun h => hn (huv.reachable.trans h)
  have hvy' : ¬ G.Reachable v y := fun h => hn ((huv.reachable.trans h).trans hxy.symm.reachable)
  have n1 : ¬ G.Adj u x := fun h => hn h.reachable
  have n2 : ¬ G.Adj v y := fun h => hvy' h.reachable
  have d1 : u ≠ y := fun h => huy (h ▸ Reachable.refl _)
  have d2 : v ≠ x := fun h => hvx (h ▸ Reachable.refl _)
  have d3 := huv.ne
  have d4 := hxy.ne
  have s1 := huv.symm
  have s2 := hxy.symm
  have n1' : ¬ G.Adj x u := fun h => n1 h.symm
  have n2' : ¬ G.Adj y v := fun h => n2 h.symm
  by_cases h1 : w = u
  · subst h1
    have : (switch G w v x y hux hvy).neighborSet w = insert x (G.neighborSet w \ {v}) := by
      ext z; simp only [mem_neighborSet, switch, Sym2.eq_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]; grind
    rw [this, Set.ncard_exchange (by simpa using n1) (by simpa using huv)]
  by_cases h2 : w = v
  · subst h2
    have : (switch G u w x y hux hvy).neighborSet w = insert y (G.neighborSet w \ {u}) := by
      ext z; simp only [mem_neighborSet, switch, Sym2.eq_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]; grind
    rw [this, Set.ncard_exchange (by simpa using n2) (by simpa using s1)]
  by_cases h3 : w = x
  · subst h3
    have : (switch G u v w y hux hvy).neighborSet w = insert u (G.neighborSet w \ {y}) := by
      ext z; simp only [mem_neighborSet, switch, Sym2.eq_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]; grind
    rw [this, Set.ncard_exchange (by simpa using n1') (by simpa using hxy)]
  by_cases h4 : w = y
  · subst h4
    have : (switch G u v x w hux hvy).neighborSet w = insert v (G.neighborSet w \ {x}) := by
      ext z; simp only [mem_neighborSet, switch, Sym2.eq_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]; grind
    rw [this, Set.ncard_exchange (by simpa using n2') (by simpa using s2)]
  congr 1
  ext z; simp only [mem_neighborSet, switch, Sym2.eq_iff]; grind

theorem switch_reachable (huv : G.Adj u v) (hxy : G.Adj x y) (hn : ¬ G.Reachable u x)
    (hb : ¬ G.IsBridge s(u, v)) (hux : u ≠ x) (hvy : v ≠ y) :
    (∀ a b, G.Reachable a b → (switch G u v x y hux hvy).Reachable a b) ∧
      (switch G u v x y hux hvy).Reachable u x := by
  set H := switch G u v x y hux hvy with hH
  have hux' : H.Reachable u x := Adj.reachable (Or.inr (Or.inl rfl))
  have hvy' : H.Reachable v y := Adj.reachable (Or.inr (Or.inr rfl))
  have key : ∀ a b, (G.deleteEdges {s(u, v)}).Walk a b → G.Reachable u a → H.Reachable a b := by
    intro a b w
    induction w with
    | nil => intro _; exact Reachable.refl _
    | @cons a c b h _ ih =>
      intro hr
      rw [deleteEdges_adj] at h
      have hc : G.Reachable u c := hr.trans h.1.reachable
      refine Reachable.trans (Adj.reachable (Or.inl ⟨h.1, by simpa using h.2, ?_⟩)) (ih hc)
      intro he
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn hr
      · exact hn hc
  have huv' : H.Reachable u v := by
    rw [isBridge_iff, not_not] at hb
    obtain ⟨w⟩ := hb
    exact key u v w (Reachable.refl _)
  have hxy' : H.Reachable x y := (hux'.symm.trans huv').trans hvy'
  refine ⟨?_, hux'⟩
  rintro a b ⟨w⟩
  induction w with
  | nil => exact Reachable.refl _
  | @cons a c b h _ ih =>
    refine Reachable.trans ?_ ih
    by_cases h1 : s(a, c) = s(u, v)
    · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv'
      · exact huv'.symm
    by_cases h2 : s(a, c) = s(x, y)
    · rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy'
      · exact hxy'.symm
    exact Adj.reachable (Or.inl ⟨h, h1, h2⟩)

/-- A disconnected graph with at least `|V| - 1` edges has an edge that is not a bridge. -/
theorem exists_not_bridge [Finite V] [Nonempty V] (hc : ¬ G.Connected)
    (he : Nat.card V ≤ Nat.card G.edgeSet + 1) : ∃ u v, G.Adj u v ∧ ¬ G.IsBridge s(u, v) := by
  by_contra hno
  push Not at hno
  have hac : G.IsAcyclic := isAcyclic_iff_forall_adj_isBridge.2 fun u v h => hno u v h
  obtain ⟨T, hGT, -, hT⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hac
  have h1 := (isTree_iff_connected_and_card.1 hT).2
  have h2 : G.edgeSet = T.edgeSet := by
    refine Set.eq_of_subset_of_ncard_le (edgeSet_mono hGT) ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    omega
  exact hc (edgeSet_injective h2 ▸ hT.connected)

/-- A graph without isolated vertices and with at least `|V| - 1` edges can be replaced by a
connected graph in which every vertex has the same degree. -/
theorem exists_connected [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hpos : ∀ v, 0 < (G.neighborSet v).ncard)
    (he : ∀ H : SimpleGraph V, (∀ v, (H.neighborSet v).ncard = (G.neighborSet v).ncard) →
      Nat.card V ≤ Nat.card H.edgeSet + 1) :
    ∃ H : SimpleGraph V, (∀ v, (H.neighborSet v).ncard = (G.neighborSet v).ncard) ∧ H.Connected := by
  let S : Set (SimpleGraph V) := {H | ∀ v, (H.neighborSet v).ncard = (G.neighborSet v).ncard}
  let R : SimpleGraph V → Set (V × V) := fun H => {p | H.Reachable p.1 p.2}
  obtain ⟨H, hHS, hmax⟩ := Set.exists_max_image S (fun H => (R H).ncard) (Set.toFinite _) ⟨G, fun _ => rfl⟩
  refine ⟨H, hHS, ?_⟩
  by_contra hc
  obtain ⟨u, v, huv, hb⟩ := exists_not_bridge hc (he H hHS)
  obtain ⟨x, hx⟩ : ∃ x, ¬ H.Reachable u x := by
    by_contra hall
    push Not at hall
    exact hc ⟨fun a b => (hall a).symm.trans (hall b)⟩
  obtain ⟨y, hxy⟩ : (H.neighborSet x).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), hHS x]; exact hpos x
  have hux : u ≠ x := fun h => hx (h ▸ Reachable.refl _)
  have hvy : v ≠ y := by
    rintro rfl
    exact hx (huv.reachable.trans (Adj.reachable hxy).symm)
  obtain ⟨h1, h2⟩ := switch_reachable huv hxy hx hb hux hvy
  have hlt : (R H).ncard < (R (switch H u v x y hux hvy)).ncard := by
    refine Set.ncard_lt_ncard ⟨fun p hp => h1 _ _ hp, fun hsub => hx ?_⟩ (Set.toFinite _)
    exact hsub (show (u, x) ∈ R (switch H u v x y hux hvy) from h2)
  have := hmax (switch H u v x y hux hvy) fun w => (switch_ncard huv hxy hx hux hvy w).trans (hHS w)
  exact absurd this (not_le.2 hlt)

end switch

/-! ### Partitions -/

theorem sum_degs {V : Type} [Fintype V] (G : SimpleGraph V) :
    (degs G).sum = 2 * Nat.card G.edgeSet := by
  classical
  have h := G.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← h]
  change ∑ v, (G.neighborSet v).ncard = _
  refine sum_congr rfl fun v _ => ?_
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- For `n ≥ 1`, a graphical partition of `2n` is connected graphical if and only if it has at most
`n + 1` parts. -/
theorem connGraphical_iff {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (2 * n)) (hp : Graphical p) :
    ConnGraphical p ↔ p.parts.card ≤ n + 1 := by
  have edges : ∀ G : SimpleGraph (Fin p.parts.card), degs G = p.parts → Nat.card G.edgeSet = n := by
    intro G hG
    have := sum_degs G
    rw [hG, p.parts_sum] at this
    omega
  constructor
  · rintro ⟨G, hG, hc⟩
    have := hc.card_vert_le_card_edgeSet_add_one
    rwa [edges G hG, Nat.card_fin] at this
  · intro hle
    obtain ⟨G, hG⟩ := hp
    have hne : p.parts.card ≠ 0 := by
      intro h0
      have := p.parts_sum
      rw [Multiset.card_eq_zero.1 h0, Multiset.sum_zero] at this
      omega
    have : Nonempty (Fin p.parts.card) := ⟨⟨0, by omega⟩⟩
    have same : ∀ H : SimpleGraph (Fin p.parts.card),
        (∀ v, (H.neighborSet v).ncard = (G.neighborSet v).ncard) → degs H = p.parts := by
      intro H hH
      exact (Multiset.map_congr rfl fun v _ => hH v).trans hG
    obtain ⟨H, hH, hc⟩ := exists_connected G
      (fun v => p.parts_pos (Multiset.mem_of_le hG.le (Multiset.mem_map.2 ⟨v, mem_univ v, rfl⟩)))
      (fun H hH => by rw [edges H (same H hH), Nat.card_fin]; exact hle)
    exact ⟨H, same H hH, hc⟩

end ConnectedGraphicalPartitions
