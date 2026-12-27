import OneTriangle.Isolated
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype

/-! # Labeled graphs with exactly one triangle, by the vertices outside it -/

namespace OneTriangle

open Finset

open Classical in
/-- The number of ordered triples of pairwise disjoint independent sets of `K`; the sets may be empty. -/
noncomputable def d {W : Type*} [Fintype W] (K : SimpleGraph W) : ℕ :=
  (univ.filter fun X : Fin 3 → Finset W =>
    (∀ i, K.IsIndepSet (X i : Set W)) ∧ Pairwise fun i j => Disjoint (X i) (X j)).card

/-- The three new vertices. -/
def new (W : Type*) : Finset (W ⊕ Fin 3) := univ.map Function.Embedding.inr

theorem mem_new {W : Type*} (x : W ⊕ Fin 3) : x ∈ new W ↔ ∃ i, x = Sum.inr i := by
  simp [new, eq_comm]

/-- The graph `K` with a triangle whose vertices have the neighbors `X 0`, `X 1` and `X 2` in `K`. -/
def join {W : Type*} (K : SimpleGraph W) (X : Fin 3 → Finset W) : SimpleGraph (W ⊕ Fin 3) where
  Adj a b := match a, b with
    | .inl u, .inl v => K.Adj u v
    | .inl u, .inr i => u ∈ X i
    | .inr i, .inl u => u ∈ X i
    | .inr i, .inr j => i ≠ j
  symm := ⟨by rintro (u | i) (v | j) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (u | i) h; exacts [K.loopless.irrefl _ h, h rfl]⟩

/-- The only triangle is the new one. -/
theorem join_iff {W : Type*} (K : SimpleGraph W) (X : Fin 3 → Finset W) :
    (join K X).cliqueSet 3 = {new W} ↔ K.CliqueFree 3 ∧ (∀ i, K.IsIndepSet (X i : Set W)) ∧
      Pairwise fun i j => Disjoint (X i) (X j) := by
  classical
  have tri : ∀ a b c, (join K X).cliqueSet 3 = {new W} → (join K X).Adj a b → (join K X).Adj a c →
      (join K X).Adj b c → a ∈ new W ∧ b ∈ new W := by
    intro a b c h h1 h2 h3
    have : ({a, b, c} : Finset (W ⊕ Fin 3)) ∈ (join K X).cliqueSet 3 :=
      SimpleGraph.is3Clique_iff.2 ⟨a, b, c, h1, h2, h3, rfl⟩
    rw [h, Set.mem_singleton_iff] at this
    rw [← this]
    simp
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun i u hu v hv _ huv => ?_, fun i j hij => disjoint_left.2 fun u hu hv => ?_⟩
    · obtain ⟨a, b, c, h1, h2, h3, _⟩ := SimpleGraph.is3Clique_iff.1 hs
      simpa [mem_new] using (tri (.inl a) (.inl b) (.inl c) h h1 h2 h3).1
    · simpa [mem_new] using (tri (.inl u) (.inl v) (.inr i) h huv hu hv).1
    · simpa [mem_new] using (tri (.inl u) (.inr i) (.inr j) h hu hv hij).1
  · rintro ⟨hK, hI, hD⟩
    have no : ∀ u b c, (join K X).Adj (.inl u) b → (join K X).Adj (.inl u) c → ¬ (join K X).Adj b c := by
      rintro u (v | i) (w | j) h1 h2 h3
      · exact hK _ (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, h1, h2, h3, rfl⟩)
      · exact hI j h2 h3 (K.ne_of_adj h1) h1
      · exact hI i h1 h3 (K.ne_of_adj h2) h2
      · exact disjoint_left.1 (hD h3) h1 h2
    ext s
    rw [Set.mem_singleton_iff, SimpleGraph.mem_cliqueSet_iff, SimpleGraph.is3Clique_iff]
    constructor
    · rintro ⟨a, b, c, h1, h2, h3, rfl⟩
      rcases a with u | i
      · exact absurd h3 (no u _ _ h1 h2)
      rcases b with u | j
      · exact absurd h2 (no u _ _ h1.symm h3)
      rcases c with u | k
      · exact absurd h1 (no u _ _ h2.symm h3.symm)
      change i ≠ j at h1
      change i ≠ k at h2
      change j ≠ k at h3
      ext x
      rw [mem_new]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
      · rintro ⟨l, rfl⟩
        simp only [Sum.inr.injEq]
        omega
    · rintro rfl
      refine ⟨.inr 0, .inr 1, .inr 2, ?_, ?_, ?_, ?_⟩
      · change (0 : Fin 3) ≠ 1; decide
      · change (0 : Fin 3) ≠ 2; decide
      · change (1 : Fin 3) ≠ 2; decide
      · ext x
        rw [mem_new]
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro ⟨l, rfl⟩
          simp only [Sum.inr.injEq]
          omega
        · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

theorem join_injective {W : Type*} {K L : SimpleGraph W} {X Y : Fin 3 → Finset W} (h : join K X = join L Y) :
    K = L ∧ X = Y := by
  constructor
  · ext u v
    exact iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj h) (.inl u)) (.inl v))
  · funext i
    ext u
    exact iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj h) (.inl u)) (.inr i))

open Classical in
theorem eq_join {W : Type*} [Fintype W] (G : SimpleGraph (W ⊕ Fin 3)) (h : G.cliqueSet 3 = {new W}) :
    G = join (G.comap Sum.inl) fun i => univ.filter fun u => G.Adj (.inl u) (.inr i) := by
  have hc : G.IsClique (new W : Set (W ⊕ Fin 3)) := by
    have : new W ∈ G.cliqueSet 3 := by rw [h]; rfl
    exact (SimpleGraph.mem_cliqueSet_iff.1 this).isClique
  ext (u | i) (v | j)
  · rfl
  · simp [join]
  · simp [join, G.adj_comm]
  · change _ ↔ i ≠ j
    constructor
    · rintro h rfl; exact G.loopless.irrefl _ h
    · intro hij
      exact hc (mem_coe.2 ((mem_new _).2 ⟨i, rfl⟩)) (mem_coe.2 ((mem_new _).2 ⟨j, rfl⟩)) (by simpa using hij)

open Classical in
/-- The graphs whose only triangle is the new one. -/
theorem card_new (W : Type*) [Fintype W] :
    (univ.filter fun G : SimpleGraph (W ⊕ Fin 3) => G.cliqueSet 3 = {new W}).card =
      ∑ K : SimpleGraph W with K.CliqueFree 3, d K := by
  unfold d
  rw [← card_sigma]
  symm
  refine card_bij (fun x _ => join x.1 x.2) ?_ ?_ ?_
  · rintro ⟨K, X⟩ hx
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hx ⊢
    exact (join_iff K X).2 hx
  · rintro ⟨K, X⟩ _ ⟨L, Y⟩ _ h
    obtain ⟨rfl, rfl⟩ := join_injective h
    rfl
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    refine ⟨⟨G.comap Sum.inl, fun i => univ.filter fun u => G.Adj (.inl u) (.inr i)⟩, ?_, (eq_join G hG).symm⟩
    simp only [mem_sigma, mem_filter, mem_univ, true_and]
    exact (join_iff _ _).1 (eq_join G hG ▸ hG)

open Classical in
/-- The same number for any three vertices. -/
theorem card_at {V W : Type*} [Fintype V] [Fintype W] (h : Fintype.card V = Fintype.card W + 3) (t : Finset V)
    (ht : t.card = 3) :
    (univ.filter fun G : SimpleGraph V => G.cliqueSet 3 = {t}).card =
      (univ.filter fun G : SimpleGraph (W ⊕ Fin 3) => G.cliqueSet 3 = {new W}).card := by
  have e1 : {x // x ∈ t} ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using ht)
  have e2 : {x // ¬ x ∈ t} ≃ W := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega)
  let e : V ≃ W ⊕ Fin 3 := ((Equiv.sumCompl fun x => x ∈ t).symm.trans (e1.sumCongr e2)).trans (Equiv.sumComm _ _)
  have he : t.map e.toEmbedding = new W := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by simp [new, ht])
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
    exact (mem_new _).2 ⟨e1 ⟨v, hv⟩, by simp [e, Equiv.sumCompl_symm_apply_of_pos hv]⟩
  refine card_equiv e.simpleGraph fun G => ?_
  have h1 : e.simpleGraph G = G.map e.toEmbedding := by
    ext x y
    simp only [Equiv.simpleGraph_apply, SimpleGraph.comap_adj, SimpleGraph.map_adj]
    constructor
    · intro h; exact ⟨_, _, h, by simp, by simp⟩
    · rintro ⟨u, v, h, rfl, rfl⟩; simpa using h
  simp only [mem_filter, mem_univ, true_and]
  rw [h1, SimpleGraph.cliqueSet_map (by norm_num), ← he, ← Set.image_singleton]
  exact (Set.image_injective.2 (Finset.map_injective _)).eq_iff.symm

/-- The formula for `a(n)`: the sum is over the graphs without triangles on `n - 3` labeled vertices. -/
theorem outside (n : ℕ) (hn : 3 ≤ n) [DecidablePred fun K : SimpleGraph (Fin (n - 3)) => K.CliqueFree 3] :
    a 1 (Fin n) = n.choose 3 * ∑ K : SimpleGraph (Fin (n - 3)) with K.CliqueFree 3, d K := by
  classical
  have h1 : (univ.filter fun G : SimpleGraph (Fin n) => triangles G = 1) =
      (powersetCard 3 univ).biUnion fun t => univ.filter fun G : SimpleGraph (Fin n) => G.cliqueSet 3 = {t} := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ, triangles,
      Set.ncard_eq_one]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_, ht⟩
      have : t ∈ G.cliqueSet 3 := by rw [ht]; rfl
      exact (SimpleGraph.mem_cliqueSet_iff.1 this).card_eq
    · rintro ⟨t, _, ht⟩
      exact ⟨t, ht⟩
  refine Eq.trans (b := (univ.filter fun G : SimpleGraph (Fin n) => triangles G = 1).card) (by rw [a]; congr!) ?_
  rw [h1, card_biUnion]
  · have h2 : ∀ t ∈ powersetCard 3 (univ : Finset (Fin n)),
        (univ.filter fun G : SimpleGraph (Fin n) => G.cliqueSet 3 = {t}).card =
          ∑ K : SimpleGraph (Fin (n - 3)) with K.CliqueFree 3, d K := fun t ht => by
      refine Eq.trans ?_ ((card_at (W := Fin (n - 3)) (by simp only [Fintype.card_fin]; omega) t
        (mem_powersetCard.1 ht).2).trans ((card_new _).trans ?_)) <;> congr!
    refine Eq.trans ?_ ((sum_congr rfl h2).trans ?_)
    · refine sum_congr rfl fun t _ => ?_
      congr!
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro s _ t _ hst
    refine disjoint_left.2 fun G h1 h2 => hst ?_
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact Set.singleton_injective (h1.symm.trans h2)

end OneTriangle
