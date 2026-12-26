import ForciblyBiconnected.ErdosGallai

/-!
# Realizations that are not connected or not biconnected

A graphical partition has a disconnected realization if and only if its parts split into two nonempty
graphical multisets, and a realization with a cut vertex if and only if some part `a + b` can be cut
so that `A ∪ {a}` and `B ∪ {b}` are graphical, where `A` and `B` are nonempty and hold the other parts.
-/

open Finset

namespace Forcibly

variable {V W : Type}

/-- Degree of a vertex. -/
noncomputable def dg (G : SimpleGraph V) (v : V) : ℕ := (G.neighborSet v).ncard

/-- A connected graph with at least three vertices and no cut vertex. -/
def Biconn (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ G.Connected ∧ ∀ v, (G.induce {v}ᶜ).Connected

/-- Every simple graph with degree sequence `μ` is biconnected. -/
def ForciblyBiconnected (μ : YoungDiagram) : Prop := ∀ G, Realizes μ G → Biconn G

/-- `s` is the multiset of the degrees of a simple graph. -/
def GrM (s : Multiset ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), univ.val.map (dg G) = s

/-- The multiset of the parts. -/
def parts (μ : YoungDiagram) : Multiset ℕ :=
  (univ : Finset (Fin (μ.colLen 0))).val.map fun v : Fin (μ.colLen 0) => μ.rowLen v

theorem parts_def (μ : YoungDiagram) : parts μ =
    (univ : Finset (Fin (μ.colLen 0))).val.map fun v : Fin (μ.colLen 0) => μ.rowLen v := rfl

/-! ### Relabeling -/

theorem dg_comap (e : V ≃ W) (G : SimpleGraph V) (w : W) :
    dg (G.comap e.symm) w = dg G (e.symm w) := by
  unfold dg
  have : (G.comap e.symm).neighborSet w = e '' G.neighborSet (e.symm w) := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
    constructor
    · intro h; exact ⟨e.symm x, h, by simp⟩
    · rintro ⟨y, h, rfl⟩; simpa using h
  rw [this, Set.ncard_image_of_injective _ e.injective]

theorem exists_equiv [Fintype V] [Fintype W] (f : V → ℕ) (g : W → ℕ)
    (h : univ.val.map f = univ.val.map g) : ∃ e : V ≃ W, ∀ v, g (e v) = f v := by
  classical
  have hc : ∀ c, Fintype.card {v // f v = c} = Fintype.card {w // g w = c} := by
    intro c
    have h1 := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype, card_def, card_def, filter_val, filter_val]
    simpa only [eq_comm] using h1
  refine ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun v => ?_⟩
  exact Equiv.ofFiberEquiv_map _ v

/-- A graph can be moved to any labeling with the same multiset of degrees. -/
theorem transfer [Fintype V] [Fintype W] (G : SimpleGraph V) (g : W → ℕ)
    (h : univ.val.map (dg G) = univ.val.map g) :
    ∃ e : V ≃ W, ∀ w, dg (G.comap e.symm) w = g w := by
  obtain ⟨e, he⟩ := exists_equiv _ g h
  exact ⟨e, fun w => by rw [dg_comap, ← he, Equiv.apply_symm_apply]⟩

theorem grM_of [Fintype V] (G : SimpleGraph V) : GrM (univ.val.map (dg G)) := by
  have e := Fintype.equivFin V
  refine ⟨_, G.comap e.symm, ?_⟩
  have : dg (G.comap e.symm) = dg G ∘ e.symm := funext fun w => dg_comap e G w
  rw [this, ← Multiset.map_map]
  congr 1
  have := congrArg Finset.val (Finset.map_univ_equiv e.symm)
  rwa [Finset.map_val] at this

theorem grM_parts {μ : YoungDiagram} : GrM (parts μ) ↔ Graphical μ := by
  constructor
  · rintro ⟨n, G, h⟩
    obtain ⟨e, he⟩ := transfer G (fun v : Fin (μ.colLen 0) => μ.rowLen v) (h.trans (parts_def μ))
    exact ⟨_, he⟩
  · rintro ⟨G, hG⟩
    have : dg G = fun v : Fin (μ.colLen 0) => μ.rowLen v := funext hG
    rw [parts, ← this]
    exact grM_of G

theorem grM_even {s : Multiset ℕ} (h : GrM s) : Even s.sum := by
  classical
  obtain ⟨n, G, rfl⟩ := h
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, dg G v = G.degree v := by
    intro v
    rw [dg, ← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card',
      Set.toFinset_card]
  change Even (∑ v, dg G v)
  rw [sum_congr rfl fun v _ => h2 v, h1]
  exact even_two_mul _

/-! ### Cutting a graph -/

theorem grM_sub [Fintype V] (G : SimpleGraph V) (S : Finset V) (f : V → ℕ)
    (h : ∀ v ∈ S, (G.neighborSet v ∩ S).ncard = f v) : GrM (S.val.map f) := by
  have h1 := grM_of (G.comap (Subtype.val : {x // x ∈ S} → V))
  have h2 : ∀ v : {x // x ∈ S}, dg (G.comap (Subtype.val : {x // x ∈ S} → V)) v = f v := by
    intro v
    rw [← h v v.2, dg, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_inter_iff,
      mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
    · rintro ⟨a, b⟩; exact ⟨⟨x, b⟩, a, rfl⟩
  rw [show dg (G.comap (Subtype.val : {x // x ∈ S} → V)) = f ∘ Subtype.val from funext h2,
    ← Multiset.map_map] at h1
  have h3 : (univ : Finset {x // x ∈ S}).val.map Subtype.val = S.val := by
    rw [univ_eq_attach, attach_val, Multiset.attach_map_val]
  rwa [h3] at h1

theorem closed_reach {G : SimpleGraph V} {S : Set V} (hS : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S)
    {u w : V} (h : G.Reachable u w) (hu : u ∈ S) : w ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hS _ hu _ hadj)

theorem split_of_not_connected [Fintype V] [Nonempty V] (G : SimpleGraph V) (h : ¬ G.Connected) :
    ∃ A B : Multiset ℕ, A ≠ 0 ∧ B ≠ 0 ∧ A + B = univ.val.map (dg G) ∧ GrM A ∧ GrM B := by
  classical
  have h1 : ¬ G.Preconnected := fun hp => h ⟨hp⟩
  unfold SimpleGraph.Preconnected at h1
  push Not at h1
  obtain ⟨u, w, huw⟩ := h1
  have hadj : ∀ x y, G.Adj x y → (G.Reachable u x ↔ G.Reachable u y) := fun x y hxy =>
    ⟨fun a => a.trans hxy.reachable, fun a => a.trans hxy.symm.reachable⟩
  refine ⟨(univ.filter fun x => G.Reachable u x).val.map (dg G),
    (univ.filter fun x => ¬ G.Reachable u x).val.map (dg G), ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have : u ∈ (univ.filter fun x => G.Reachable u x).val :=
      Finset.mem_val.mpr (mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩)
    rw [Multiset.map_eq_zero.1 h0] at this
    exact Multiset.notMem_zero _ this
  · intro h0
    have : w ∈ (univ.filter fun x => ¬ G.Reachable u x).val :=
      Finset.mem_val.mpr (mem_filter.2 ⟨mem_univ _, huw⟩)
    rw [Multiset.map_eq_zero.1 h0] at this
    exact Multiset.notMem_zero _ this
  · rw [← Multiset.map_add, filter_val, filter_val, Multiset.filter_add_not]
  all_goals
    refine grM_sub G _ _ fun v hv => ?_
    unfold dg
    congr 1
    refine Set.inter_eq_left.2 fun x hx => ?_
    have := hadj v x hx
    simp only [mem_filter, mem_univ, true_and, mem_coe] at hv ⊢
    tauto

theorem split_of_cut [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (v : V)
    (h3 : 3 ≤ Fintype.card V) (h : ¬ (G.induce {v}ᶜ).Connected) :
    ∃ (a b : ℕ) (A B : Multiset ℕ), 1 ≤ a ∧ 1 ≤ b ∧ A ≠ 0 ∧ B ≠ 0 ∧
      (a + b) ::ₘ (A + B) = univ.val.map (dg G) ∧ GrM (a ::ₘ A) ∧ GrM (b ::ₘ B) := by
  classical
  have hne : Nonempty (({v}ᶜ : Set V)) := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    exact ⟨⟨w, hw⟩⟩
  have h1 : ¬ (G.induce {v}ᶜ).Preconnected := fun hp => h ⟨hp⟩
  unfold SimpleGraph.Preconnected at h1
  push Not at h1
  obtain ⟨u, w, huw⟩ := h1
  set R : V → Prop := fun x => ∃ hx : x ∈ ({v}ᶜ : Set V), (G.induce {v}ᶜ).Reachable u ⟨x, hx⟩ with hR
  have hRv : ¬ R v := fun ⟨hx, _⟩ => hx rfl
  have hadj : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → (R x ↔ R y) := by
    intro x y hx hy hxy
    have : (G.induce {v}ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    exact ⟨fun ⟨_, a⟩ => ⟨hy, a.trans this.reachable⟩, fun ⟨_, a⟩ => ⟨hx, a.trans this.symm.reachable⟩⟩
  have key : ∀ (P : V → Prop) (z : V), ¬ P v → P z → (∀ x y, y ≠ v → P x → G.Adj x y → P y) →
      1 ≤ (G.neighborSet v ∩ {x | P x}).ncard ∧ (univ.filter P).val.map (dg G) ≠ 0 ∧
      GrM ((G.neighborSet v ∩ {x | P x}).ncard ::ₘ (univ.filter P).val.map (dg G)) := by
    intro P z hPv hPz hP
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero (Set.toFinite _)]
      intro h0
      refine hPv (closed_reach (S := {x | P x}) (fun x hx y hxy => ?_) (hG.preconnected z v) hPz)
      by_cases hy : y = v
      · subst hy
        have : x ∈ G.neighborSet y ∩ {x | P x} := ⟨hxy.symm, hx⟩
        rw [h0] at this
        exact this.elim
      · exact hP x y hy hx hxy
    · intro h0
      have : z ∈ (univ.filter P).val := Finset.mem_val.mpr (mem_filter.2 ⟨mem_univ _, hPz⟩)
      rw [Multiset.map_eq_zero.1 h0] at this
      exact Multiset.notMem_zero _ this
    · have hv : v ∉ univ.filter P := by simp [hPv]
      have := grM_sub G (insert v (univ.filter P))
        (fun x => if x = v then (G.neighborSet v ∩ {x | P x}).ncard else dg G x) (fun x hx => ?_)
      · rw [insert_val_of_notMem hv, Multiset.map_cons, if_pos rfl] at this
        convert this using 2
        refine Multiset.map_congr rfl fun x hx => ?_
        rw [if_neg]
        rintro rfl
        exact hv (Finset.mem_val.mp hx)
      · by_cases hxv : x = v
        · subst hxv
          rw [if_pos rfl]
          congr 1
          ext y
          simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, coe_insert, coe_filter, mem_univ,
            true_and, Set.mem_insert_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨a, rfl | b⟩
            · exact (G.irrefl a).elim
            · exact ⟨a, b⟩
          · exact fun ⟨a, b⟩ => ⟨a, Or.inr b⟩
        · rw [if_neg hxv, dg]
          congr 1
          refine Set.inter_eq_left.2 fun y hy => ?_
          have hx' : P x := by simpa [hxv] using hx
          simp only [coe_insert, coe_filter, mem_univ, true_and, Set.mem_insert_iff, Set.mem_ofPred_eq]
          by_cases hyv : y = v
          · exact Or.inl hyv
          · exact Or.inr (hP x y hyv hx' hy)
  obtain ⟨a1, a2, a3⟩ := key R u hRv ⟨u.2, SimpleGraph.Reachable.refl _⟩ fun x y hy hx hxy =>
    (hadj x y (fun e => hRv (e ▸ hx)) hy hxy).1 hx
  obtain ⟨b1, b2, b3⟩ := key (fun x => x ≠ v ∧ ¬ R x) w (fun h => h.1 rfl)
    ⟨w.2, fun ⟨_, a⟩ => huw a⟩ fun x y hy hx hxy => ⟨hy, fun hc => hx.2 ((hadj x y hx.1 hy hxy).2 hc)⟩
  refine ⟨_, _, _, _, a1, b1, a2, b2, ?_, a3, b3⟩
  have hdeg : (G.neighborSet v ∩ {x | R x}).ncard + (G.neighborSet v ∩ {x | x ≠ v ∧ ¬ R x}).ncard
      = dg G v := by
    rw [dg, ← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
    · congr 1
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_ofPred_eq]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        by_cases hx : R x
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, h.ne', hx⟩
    · exact Set.disjoint_left.2 fun x hx hx' => hx'.2.2 hx.2
  have huniv : (univ : Finset V) = insert v ((univ.filter R).disjUnion
      (univ.filter fun x => x ≠ v ∧ ¬ R x)
      (disjoint_left.2 fun x hx hx' => (mem_filter.1 hx').2.2 (mem_filter.1 hx).2)) := by
    ext x
    simp only [mem_univ, mem_insert, mem_disjUnion, mem_filter, true_and, true_iff]
    tauto
  refine Eq.trans ?_ (congrArg (fun s : Finset V => s.val.map (dg G)) huniv).symm
  rw [hdeg]
  rw [insert_val_of_notMem, Multiset.map_cons, disjUnion_val, Multiset.map_add]
  rotate_left
  · intro h
    rcases mem_disjUnion.1 h with h | h
    · exact hRv (mem_filter.1 h).2
    · exact (mem_filter.1 h).2.1 rfl
  · first | rfl | congr!

/-! ### Gluing two graphs -/

theorem exists_disconnected {A B : Multiset ℕ} (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hA : GrM A) (hB : GrM B) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), univ.val.map (dg G) = A + B ∧ ¬ G.Connected := by
  obtain ⟨n, G, rfl⟩ := hA
  obtain ⟨m, H, rfl⟩ := hB
  have e1 : ∀ v, dg (G ⊕g H) (.inl v) = dg G v := by
    intro v
    rw [dg, dg, ← Set.ncard_image_of_injective (G.neighborSet v) (Sum.inl_injective (β := Fin m))]
    refine congrArg Set.ncard (Set.ext ?_)
    rintro (x | x) <;> simp
  have e2 : ∀ v, dg (G ⊕g H) (.inr v) = dg H v := by
    intro v
    rw [dg, dg, ← Set.ncard_image_of_injective (H.neighborSet v) (Sum.inr_injective (α := Fin n))]
    refine congrArg Set.ncard (Set.ext ?_)
    rintro (x | x) <;> simp
  refine ⟨Fin n ⊕ Fin m, inferInstance, G ⊕g H, ?_, ?_⟩
  · rw [← univ_disjSum_univ, val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map,
      Multiset.map_map]
    exact congrArg₂ _ (Multiset.map_congr rfl fun v _ => e1 v) (Multiset.map_congr rfl fun v _ => e2 v)
  · have : Nonempty (Fin n) := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      exact hA0 (by simp [univ_eq_empty])
    have : Nonempty (Fin m) := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      exact hB0 (by simp [univ_eq_empty])
    exact SimpleGraph.not_connected_sum

theorem exists_option {a : ℕ} {A : Multiset ℕ} (h : GrM (a ::ₘ A)) :
    ∃ (k : ℕ) (G : SimpleGraph (Option (Fin k))), dg G none = a ∧
      (univ : Finset (Fin k)).val.map (fun i => dg G (some i)) = A := by
  obtain ⟨n, G, hG⟩ := h
  have hA : (univ : Finset (Fin A.toList.length)).val.map (fun i => A.toList[i]) = A := by
    rw [Fin.univ_val_map]
    exact (congrArg _ (List.ofFn_getElem (xs := A.toList))).trans A.coe_toList
  let g : Option (Fin A.toList.length) → ℕ := fun o => o.elim a fun i => A.toList[i]
  have hg : univ.val.map g = a ::ₘ A := by
    have : (univ : Finset (Option (Fin A.toList.length))).val
        = none ::ₘ (univ : Finset (Fin A.toList.length)).val.map some := rfl
    rw [this, Multiset.map_cons, Multiset.map_map]
    exact congrArg₂ _ rfl hA
  obtain ⟨e, he⟩ := transfer G g (hG.trans hg.symm)
  refine ⟨_, _, he none, ?_⟩
  exact (Multiset.map_congr rfl fun i _ => he (some i)).trans hA

theorem exists_cut {a b : ℕ} {A B : Multiset ℕ} (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hA : GrM (a ::ₘ A))
    (hB : GrM (b ::ₘ B)) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (v : V),
      univ.val.map (dg G) = (a + b) ::ₘ (A + B) ∧ ¬ (G.induce {v}ᶜ).Connected := by
  obtain ⟨n, G, hG0, hG⟩ := exists_option hA
  obtain ⟨m, H, hH0, hH⟩ := exists_option hB
  let e1 : Option (Fin n) ↪ Option (Fin n ⊕ Fin m) := Function.Embedding.inl.optionMap
  let e2 : Option (Fin m) ↪ Option (Fin n ⊕ Fin m) := Function.Embedding.inr.optionMap
  let K : SimpleGraph (Option (Fin n ⊕ Fin m)) := G.map e1 ⊔ H.map e2
  have hK : ∀ x y, K.Adj x y ↔ (∃ p q, G.Adj p q ∧ e1 p = x ∧ e1 q = y) ∨
      ∃ p q, H.Adj p q ∧ e2 p = x ∧ e2 q = y := by
    intro x y
    simp only [K, SimpleGraph.sup_adj, SimpleGraph.map_adj]
  have a1 : ∀ i : Fin n, e1 (some i) = some (.inl i) := fun _ => rfl
  have a0 : e1 none = none := rfl
  have b1 : ∀ i : Fin m, e2 (some i) = some (.inr i) := fun _ => rfl
  have b0 : e2 none = none := rfl
  have d1 : ∀ i, dg K (some (.inl i)) = dg G (some i) := by
    intro i
    rw [dg, dg, ← Set.ncard_image_of_injective _ e1.injective]
    congr 1
    ext y
    simp only [SimpleGraph.mem_neighborSet, hK, Set.mem_image]
    constructor
    · rintro (⟨p, q, h, h1, h2⟩ | ⟨p, q, h, h1, h2⟩)
      · rw [← a1] at h1
        exact ⟨q, e1.injective h1 ▸ h, h2⟩
      · rcases p with _ | p <;> simp [b0, b1] at h1
    · rintro ⟨q, h, h2⟩
      exact Or.inl ⟨_, q, h, rfl, h2⟩
  have d2 : ∀ i, dg K (some (.inr i)) = dg H (some i) := by
    intro i
    rw [dg, dg, ← Set.ncard_image_of_injective _ e2.injective]
    congr 1
    ext y
    simp only [SimpleGraph.mem_neighborSet, hK, Set.mem_image]
    constructor
    · rintro (⟨p, q, h, h1, h2⟩ | ⟨p, q, h, h1, h2⟩)
      · rcases p with _ | p <;> simp [a0, a1] at h1
      · rw [← b1] at h1
        exact ⟨q, e2.injective h1 ▸ h, h2⟩
    · rintro ⟨q, h, h2⟩
      exact Or.inr ⟨_, q, h, rfl, h2⟩
  have d0 : dg K none = a + b := by
    rw [← hG0, ← hH0, dg, dg, dg, ← Set.ncard_image_of_injective (G.neighborSet none) e1.injective,
      ← Set.ncard_image_of_injective (H.neighborSet none) e2.injective,
      ← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
    · congr 1
      ext y
      simp only [SimpleGraph.mem_neighborSet, hK, Set.mem_image, Set.mem_union]
      constructor
      · rintro (⟨p, q, h, h1, h2⟩ | ⟨p, q, h, h1, h2⟩)
        · rw [← a0] at h1
          exact Or.inl ⟨q, e1.injective h1 ▸ h, h2⟩
        · rw [← b0] at h1
          exact Or.inr ⟨q, e2.injective h1 ▸ h, h2⟩
      · rintro (⟨q, h, h2⟩ | ⟨q, h, h2⟩)
        · exact Or.inl ⟨_, q, h, rfl, h2⟩
        · exact Or.inr ⟨_, q, h, rfl, h2⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
      rcases p with _ | p
      · exact G.irrefl hp
      · rcases q with _ | q <;> simp [a1, b0, b1] at h
  refine ⟨_, inferInstance, K, none, ?_, ?_⟩
  · have : (univ : Finset (Option (Fin n ⊕ Fin m))).val
        = none ::ₘ (univ : Finset (Fin n ⊕ Fin m)).val.map some := rfl
    rw [this, Multiset.map_cons, Multiset.map_map, d0, ← hG, ← hH, ← univ_disjSum_univ, val_disjSum,
      Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (congrArg₂ _ (Multiset.map_congr rfl fun v _ => d1 v)
      (Multiset.map_congr rfl fun v _ => d2 v))
  · intro hc
    obtain ⟨i⟩ : Nonempty (Fin n) := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      exact hA0 (by rw [← hG]; simp [univ_eq_empty])
    obtain ⟨j⟩ : Nonempty (Fin m) := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      exact hB0 (by rw [← hH]; simp [univ_eq_empty])
    have hr := hc.preconnected ⟨some (.inl i), by simp⟩ ⟨some (.inr j), by simp⟩
    have := closed_reach (S := {x | ∃ i, x.1 = some (.inl i)}) (fun x hx y hxy => ?_) hr ⟨i, rfl⟩
    · obtain ⟨_, h⟩ := this
      simp at h
    · obtain ⟨i, hi⟩ := hx
      have hxy' : K.Adj x.1 y.1 := hxy
      have hy : y.1 ≠ none := y.2
      rcases (hK _ _).1 hxy' with ⟨p, q, h, h1, h2⟩ | ⟨p, q, h, h1, h2⟩
      · rcases q with _ | q
        · exact (hy (h2.symm.trans a0)).elim
        · exact ⟨q, h2.symm.trans (a1 q)⟩
      · rw [hi] at h1
        rcases p with _ | p <;> simp [b0, b1] at h1

/-! ### The two criteria -/

theorem realizes_degs {μ : YoungDiagram} {G : SimpleGraph (Fin (μ.colLen 0))} (h : Realizes μ G) :
    univ.val.map (dg G) = parts μ := by
  have : dg G = fun v : Fin (μ.colLen 0) => μ.rowLen v := funext h
  rw [this, parts]

theorem forciblyConnected_iff {μ : YoungDiagram} (h0 : 0 < μ.colLen 0) :
    ForciblyConnected μ ↔
      ¬ ∃ A B : Multiset ℕ, A ≠ 0 ∧ B ≠ 0 ∧ A + B = parts μ ∧ GrM A ∧ GrM B := by
  constructor
  · rintro h ⟨A, B, hA0, hB0, hs, hA, hB⟩
    obtain ⟨V, _, G, hG, hc⟩ := exists_disconnected hA0 hB0 hA hB
    obtain ⟨e, he⟩ := transfer G (fun v : Fin (μ.colLen 0) => μ.rowLen v) (hG.trans (hs.trans (parts_def μ)))
    exact hc ((SimpleGraph.Iso.comap e.symm G).connected_iff.1 (h _ he))
  · intro h G hG
    by_contra hc
    have : Nonempty (Fin (μ.colLen 0)) := ⟨⟨0, h0⟩⟩
    obtain ⟨A, B, h1, h2, h3, h4⟩ := split_of_not_connected G hc
    exact h ⟨A, B, h1, h2, h3.trans (realizes_degs hG), h4⟩

theorem forciblyBiconnected_iff {μ : YoungDiagram} (h3 : 3 ≤ μ.colLen 0) :
    ForciblyBiconnected μ ↔ ForciblyConnected μ ∧
      ¬ ∃ (a b : ℕ) (A B : Multiset ℕ), 1 ≤ a ∧ 1 ≤ b ∧ A ≠ 0 ∧ B ≠ 0 ∧
        (a + b) ::ₘ (A + B) = parts μ ∧ GrM (a ::ₘ A) ∧ GrM (b ::ₘ B) := by
  constructor
  · refine fun h => ⟨fun G hG => (h G hG).2.1, ?_⟩
    rintro ⟨a, b, A, B, _, _, hA0, hB0, hs, hA, hB⟩
    obtain ⟨V, _, G, v, hG, hc⟩ := exists_cut hA0 hB0 hA hB
    obtain ⟨e, he⟩ := transfer G (fun v : Fin (μ.colLen 0) => μ.rowLen v) (hG.trans (hs.trans (parts_def μ)))
    have h1 := (h _ he).2.2 (e v)
    refine hc ?_
    let φ : G.induce ({v}ᶜ : Set V) ≃g (G.comap e.symm).induce ({e v}ᶜ : Set _) :=
      { toEquiv := e.subtypeEquiv fun x => by simp
        map_rel_iff' := by
          intro x y
          simp [SimpleGraph.comap_adj] }
    exact φ.connected_iff.2 h1
  · rintro ⟨h1, h2⟩ G hG
    refine ⟨by simpa using h3, h1 G hG, fun v => ?_⟩
    by_contra hc
    obtain ⟨a, b, A, B, x1, x2, x3, x4, x5, x6⟩ := split_of_cut G (h1 G hG) v (by simpa using h3) hc
    exact h2 ⟨a, b, A, B, x1, x2, x3, x4, x5.trans (realizes_degs hG), x6⟩

end Forcibly
