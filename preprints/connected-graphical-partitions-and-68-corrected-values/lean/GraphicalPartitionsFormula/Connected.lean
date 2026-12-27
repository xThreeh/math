import GraphicalPartitionsFormula.Basic

/-!
# Connected graphical partitions

A partition of `2n` is graphical when its parts are the degrees of a simple graph, and connected
graphical when one of these graphs is connected. This file proves, with no hypothesis taken from
the literature:

* `exists_forest`: positive integers with sum `2n`, at least `n + 1` of them, are the degrees of a
  forest;
* `connGraphical_iff`: for `n ≥ 1`, a graphical partition of `2n` is connected graphical if and only
  if it has at most `n + 1` parts;
* `card_graphical`: for `n ≥ 1`, the graphical partitions of `2n` are the connected graphical ones
  and `∑_{j < n - 1} p(j)` more.
-/

open Finset SimpleGraph

namespace GraphicalPartitionsFormula

/-- The multiset of the degrees of a graph. -/
noncomputable def degs {V : Type} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  (univ : Finset V).val.map fun v => (G.neighborSet v).ncard

/-- The parts of `p` are the degrees of a simple graph. -/
def Graphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ G : SimpleGraph (Fin p.parts.card), degs G = p.parts

/-- The parts of `p` are the degrees of a connected simple graph. -/
def ConnGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ G : SimpleGraph (Fin p.parts.card), degs G = p.parts ∧ G.Connected

theorem card_degs {V : Type} [Fintype V] (G : SimpleGraph V) :
    (degs G).card = Fintype.card V := by
  simp [degs]

/-! ### Many parts give a forest -/

section leaf
variable {V : Type}

/-- `G` with a new isolated vertex `none`. -/
def addIso (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := ∃ x y, a = some x ∧ b = some y ∧ G.Adj x y
  symm := ⟨by rintro _ _ ⟨x, y, rfl, rfl, h⟩; exact ⟨y, x, rfl, rfl, h.symm⟩⟩
  loopless := ⟨by rintro _ ⟨x, y, rfl, h2, h⟩; cases h2; exact h.ne rfl⟩

theorem not_reachable_none (G : SimpleGraph V) (v : V) : ¬ (addIso G).Reachable none (some v) := by
  rintro ⟨w⟩
  cases w with
  | cons h _ => obtain ⟨x, y, h1, _⟩ := h; simp at h1

theorem addIso_acyclic {G : SimpleGraph V} (hG : G.IsAcyclic) : (addIso G).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge] at hG ⊢
  rintro _ _ ⟨x, y, rfl, rfl, h⟩
  have := hG h
  rw [isBridge_iff] at this ⊢
  intro hr
  let f : (addIso G).deleteEdges {s(some x, some y)} →g G.deleteEdges {s(x, y)} :=
    { toFun := fun a => a.getD x
      map_rel' := by
        intro a b hab
        rw [deleteEdges_adj] at hab ⊢
        obtain ⟨⟨c, d, rfl, rfl, h1⟩, h2⟩ := hab
        refine ⟨h1, fun h3 => h2 ?_⟩
        simpa using h3 }
  exact this (hr.map f)

theorem ncard_addIso_some (G : SimpleGraph V) (v : V) :
    ((addIso G).neighborSet (some v)).ncard = (G.neighborSet v).ncard := by
  have : (addIso G).neighborSet (some v) = some '' G.neighborSet v := by
    ext a
    simp only [mem_neighborSet, addIso, Set.mem_image]
    constructor
    · rintro ⟨x, y, h1, rfl, h⟩; cases h1; exact ⟨y, h, rfl⟩
    · rintro ⟨y, h, rfl⟩; exact ⟨v, y, rfl, rfl, h⟩
  rw [this, Set.ncard_image_of_injective _ (Option.some_injective V)]

theorem ncard_addIso_none (G : SimpleGraph V) : ((addIso G).neighborSet none).ncard = 0 := by
  have : (addIso G).neighborSet none = ∅ := by
    ext a
    simp only [mem_neighborSet, addIso, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, y, h1, _⟩; simp at h1
  rw [this, Set.ncard_empty]

theorem degs_addIso [Fintype V] (G : SimpleGraph V) : degs (addIso G) = 0 ::ₘ degs G := by
  have : (univ : Finset (Option V)).val = none ::ₘ (univ : Finset V).val.map some := rfl
  rw [degs, this, Multiset.map_cons, ncard_addIso_none, Multiset.map_map]
  simp only [Function.comp_def, ncard_addIso_some, degs]

/-- Joining two unreachable vertices raises their two degrees by one. -/
theorem degs_sup_edge [Fintype V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hn : ¬ G.Reachable u v) {t : Multiset ℕ} {a b : ℕ} (ha : (G.neighborSet u).ncard = a)
    (hb : (G.neighborSet v).ncard = b) (h : degs G = a ::ₘ b ::ₘ t) :
    degs (G ⊔ edge u v) = (a + 1) ::ₘ (b + 1) ::ₘ t := by
  classical
  have hadj : ¬ G.Adj u v := fun h => hn h.reachable
  have e1 : (univ : Finset V).val = u ::ₘ v ::ₘ ((univ.erase u).erase v).val := by
    rw [← insert_val_of_notMem (notMem_erase v _), insert_erase (by simp [huv.symm]),
      ← insert_val_of_notMem (notMem_erase u _), insert_erase (mem_univ u)]
  have hu : ((G ⊔ edge u v).neighborSet u).ncard = a + 1 := by
    have : (G ⊔ edge u v).neighborSet u = insert v (G.neighborSet u) := by
      ext w
      simp only [mem_neighborSet, sup_adj, edge_adj, Set.mem_insert_iff]
      grind
    rw [this, Set.ncard_insert_of_notMem (by simpa using hadj) (Set.toFinite _), ha]
  have hv : ((G ⊔ edge u v).neighborSet v).ncard = b + 1 := by
    have : (G ⊔ edge u v).neighborSet v = insert u (G.neighborSet v) := by
      ext w
      simp only [mem_neighborSet, sup_adj, edge_adj, Set.mem_insert_iff]
      grind
    rw [this, Set.ncard_insert_of_notMem (by simpa using fun h => hadj h.symm) (Set.toFinite _), hb]
  rw [degs, e1, Multiset.map_cons, Multiset.map_cons, ha, hb, Multiset.cons_inj_right,
    Multiset.cons_inj_right] at h
  rw [degs, e1, Multiset.map_cons, Multiset.map_cons, hu, hv, Multiset.cons_inj_right,
    Multiset.cons_inj_right, ← h]
  refine Multiset.map_congr rfl fun w hw => ?_
  have hw' : w ≠ v ∧ w ≠ u := by
    have : w ∈ (univ.erase u).erase v := hw
    simpa using this
  congr 1
  ext z
  simp only [mem_neighborSet, sup_adj, edge_adj]
  grind

end leaf

/-- `s` is the multiset of degrees of a forest. -/
def ForestDegrees (s : Multiset ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), degs G = s ∧ G.IsAcyclic

/-- Join a new vertex to a vertex of degree `d`. -/
theorem ForestDegrees.leaf {d : ℕ} {t : Multiset ℕ} (h : ForestDegrees (d ::ₘ t)) :
    ForestDegrees (1 ::ₘ (d + 1) ::ₘ t) := by
  obtain ⟨V, _, G, hG, hac⟩ := h
  have : d ∈ degs G := by rw [hG]; exact Multiset.mem_cons_self _ _
  obtain ⟨v, _, hv⟩ := Multiset.mem_map.1 this
  refine ⟨Option V, inferInstance, addIso G ⊔ edge none (some v), ?_, ?_⟩
  · exact degs_sup_edge _ (by simp) (not_reachable_none G v) (ncard_addIso_none G)
      ((ncard_addIso_some G v).trans hv) (by rw [degs_addIso, hG])
  · exact (addIso_acyclic hac).sup_edge_of_not_reachable (not_reachable_none G v)

theorem ForestDegrees.iso {t : Multiset ℕ} (h : ForestDegrees t) : ForestDegrees (0 ::ₘ t) := by
  obtain ⟨V, _, G, hG, hac⟩ := h
  exact ⟨Option V, inferInstance, addIso G, by rw [degs_addIso, hG], addIso_acyclic hac⟩

theorem forest_ones (m : ℕ) : ForestDegrees (Multiset.replicate (2 * m) 1) := by
  induction m with
  | zero => exact ⟨Empty, inferInstance, ⊥, by simp [degs], isAcyclic_bot⟩
  | succ m ih =>
    have := ih.iso.leaf
    rwa [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Multiset.replicate_succ, Multiset.replicate_succ]

/-- Positive integers with sum `2n`, at least `n + 1` of them, are the degrees of a forest. -/
theorem exists_forest (n : ℕ) (s : Multiset ℕ) (hpos : ∀ i ∈ s, 0 < i) (hsum : s.sum = 2 * n)
    (hcard : n + 1 ≤ s.card) : ForestDegrees s := by
  induction n generalizing s with
  | zero => have := card_le_sum s hpos; omega
  | succ n ih =>
    by_cases hall : ∀ i ∈ s, i = 1
    · have h1 := Multiset.eq_replicate_card.2 hall
      have h2 : s.sum = s.card := by conv_lhs => rw [h1]
                                     simp
      rw [h1, ← h2, hsum]
      exact forest_ones _
    · push Not at hall
      obtain ⟨d, hd, hd1⟩ := hall
      have hd0 := hpos d hd
      have h1 : 1 ∈ s := by
        by_contra h1
        have key : ∀ t : Multiset ℕ, (∀ i ∈ t, 2 ≤ i) → 2 * t.card ≤ t.sum := by
          intro t ht
          have := Multiset.card_nsmul_le_sum ht
          simpa [mul_comm] using this
        have := key s fun i hi => by
          have := hpos i hi
          have : i ≠ 1 := fun h => h1 (h ▸ hi)
          omega
        omega
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem h1
      have hdr : d ∈ r := by simpa [hd1] using hd
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hdr
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      refine ForestDegrees.leaf (ih _ ?_ ?_ ?_)
      · intro i hi
        rcases Multiset.mem_cons.1 hi with rfl | hi
        · omega
        · exact hpos i (by simp [hi])
      · simp only [Multiset.sum_cons] at hsum ⊢; omega
      · simp only [Multiset.card_cons] at hcard ⊢; omega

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

theorem ForestDegrees.graphical {N : ℕ} {p : Nat.Partition N} (h : ForestDegrees p.parts) :
    Graphical p := by
  obtain ⟨V, _, G, hG, -⟩ := h
  have hc : Fintype.card V = p.parts.card := by rw [← card_degs G, hG]
  let e : V ≃ Fin p.parts.card := Fintype.equivFinOfCardEq hc
  refine ⟨G.comap e.symm, ?_⟩
  refine Eq.trans ?_ hG
  rw [degs, degs, ← Multiset.map_univ_val_equiv e, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => ?_
  have : (G.comap e.symm).neighborSet (e v) = e '' G.neighborSet v := by
    ext z
    simp only [mem_neighborSet, comap_adj, Equiv.symm_apply_apply, Set.mem_image]
    exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨a, h, rfl⟩; simpa using h⟩
  simp only [Function.comp_apply]
  rw [this, Set.ncard_image_of_injective _ e.injective]

theorem graphical_of_many_parts {n : ℕ} (p : Nat.Partition (2 * n)) (h : n + 1 ≤ p.parts.card) :
    Graphical p :=
  (exists_forest n p.parts (fun _ hi => p.parts_pos hi) p.parts_sum h).graphical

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

open Classical in
/-- For `n ≥ 1`, all but `p(0) + p(1) + ... + p(n-2)` of the graphical partitions of `2n` are
connected graphical. -/
theorem card_graphical (n : ℕ) (hn : 1 ≤ n) :
    (univ.filter fun p : Nat.Partition (2 * n) => Graphical p).card =
      (univ.filter fun p : Nat.Partition (2 * n) => ConnGraphical p).card +
        ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) := by
  rw [← card_many_parts n, ← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hp
      rw [connGraphical_iff hn p hp]
      omega
    · rintro (⟨G, hG, -⟩ | h)
      · exact ⟨G, hG⟩
      · exact graphical_of_many_parts p (by omega)
  · refine disjoint_left.2 fun p hp hq => ?_
    simp only [mem_filter, mem_univ, true_and] at hp hq
    have := (connGraphical_iff hn p (let ⟨G, hG, _⟩ := hp; ⟨G, hG⟩)).1 hp
    omega

end GraphicalPartitionsFormula
