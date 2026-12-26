import ForcedFormula.Basic

/-!
# Removing two leaves

A graph that is not connected, has no isolated vertex and has two leaves can lose both leaves while every
other vertex keeps its degree.
-/

namespace Forcibly

variable {V : Type*} {G : SimpleGraph V}

/-- One neighbour is replaced by another: the degree does not change. -/
theorem ncard_swap [Finite V] {s t : Set V} {p q : V} (hp : p ∈ s) (hq : q ∉ s) (h : ∀ z, z ∈ t ↔ (z ∈ s ∧ z ≠ p) ∨ z = q) :
    t.ncard = s.ncard := by
  have : t = insert q (s \ {p}) := by
    ext z
    rw [h, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, or_comm]
  rw [this, Set.ncard_exchange hq hp]

theorem remove_leaves [Finite V] (hc : ¬ G.Connected) (h0 : ∀ w, ∃ z, G.Adj w z) {u v a b : V} (huv : u ≠ v)
    (hu : ∀ z, G.Adj u z ↔ z = a) (hv : ∀ z, G.Adj v z ↔ z = b) :
    ∃ H : SimpleGraph V, (∀ z, ¬ H.Adj z u) ∧ (∀ z, ¬ H.Adj z v) ∧
      ∀ w, w ≠ u → w ≠ v → (H.neighborSet w).ncard = (G.neighborSet w).ncard := by
  classical
  have hua : G.Adj u a := (hu a).2 rfl
  have hvb : G.Adj v b := (hv b).2 rfl
  have hu' : ∀ z, G.Adj z u ↔ z = a := fun z => by rw [G.adj_comm, hu]
  have hv' : ∀ z, G.Adj z v ↔ z = b := fun z => by rw [G.adj_comm, hv]
  by_cases hav : a = v
  · -- the two leaves are joined to each other
    have hbu : b = u := ((hv u).1 (hav ▸ hua.symm)).symm
    refine ⟨SimpleGraph.mk (fun p q => G.Adj p q ∧ p ≠ u ∧ q ≠ u ∧ p ≠ v ∧ q ≠ v)
      ⟨fun p q h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩ ⟨fun p h => G.loopless.irrefl p h.1⟩, ?_, ?_, ?_⟩
    · exact fun z h => h.2.2.1 rfl
    · exact fun z h => h.2.2.2.2 rfl
    · intro w h1 h2
      congr 1
      ext z
      simp only [SimpleGraph.mem_neighborSet]
      grind
  have hbu : b ≠ u := fun h => hav ((hu v).1 (h ▸ hvb).symm).symm
  have hau : a ≠ u := hua.ne'
  have hbv : b ≠ v := hvb.ne'
  by_cases hab : a ≠ b ∧ ¬ G.Adj a b
  · -- the two neighbours can be joined
    obtain ⟨h1, h2⟩ := hab
    have h2' : ¬ G.Adj b a := fun h => h2 h.symm
    refine ⟨SimpleGraph.mk (fun p q => (G.Adj p q ∧ p ≠ u ∧ q ≠ u ∧ p ≠ v ∧ q ≠ v) ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a))
      ⟨fun p q h => by have := G.adj_comm p q; grind⟩ ⟨fun p h => by have := G.loopless.irrefl p; grind⟩, ?_, ?_, ?_⟩
    · intro z h; dsimp only at h; grind
    · intro z h; dsimp only at h; grind
    · intro w hwu hwv
      by_cases hwa : w = a
      · subst hwa
        exact ncard_swap (p := u) (q := b) hua.symm h2 fun z => by
          simp only [SimpleGraph.mem_neighborSet]; grind
      by_cases hwb : w = b
      · subst hwb
        exact ncard_swap (p := v) (q := a) hvb.symm h2' fun z => by
          simp only [SimpleGraph.mem_neighborSet]; grind
      · congr 1
        ext z
        simp only [SimpleGraph.mem_neighborSet]
        grind
  · -- the neighbours are equal or adjacent: an edge of another component is opened
    have hreach : G.Reachable a b := by
      by_cases h : a = b
      · exact h ▸ SimpleGraph.Reachable.refl a
      · by_contra hn
        exact hab ⟨h, fun h' => hn h'.reachable⟩
    obtain ⟨x, hx⟩ : ∃ x, ¬ G.Reachable a x := by
      by_contra hn
      push Not at hn
      have : Nonempty V := ⟨a⟩
      exact hc ⟨fun p q => (hn p).symm.trans (hn q)⟩
    obtain ⟨y, hxy⟩ := h0 x
    have hy : ¬ G.Reachable a y := fun h => hx (h.trans hxy.symm.reachable)
    have off : ∀ p q, G.Reachable a p → ¬ G.Reachable a q → p ≠ q ∧ ¬ G.Adj p q ∧ ¬ G.Adj q p := fun p q hp hq =>
      ⟨fun h => hq (h ▸ hp), fun h => hq (hp.trans h.reachable), fun h => hq (hp.trans h.symm.reachable)⟩
    have ra := SimpleGraph.Reachable.refl (G := G) a
    have ru : G.Reachable a u := hua.symm.reachable
    have rv : G.Reachable a v := hreach.trans hvb.symm.reachable
    obtain ⟨ax, ax1, ax2⟩ := off a x ra hx
    obtain ⟨ay, ay1, ay2⟩ := off a y ra hy
    obtain ⟨bx, bx1, bx2⟩ := off b x hreach hx
    obtain ⟨by', by1, by2⟩ := off b y hreach hy
    obtain ⟨ux, -, -⟩ := off u x ru hx
    obtain ⟨uy, -, -⟩ := off u y ru hy
    obtain ⟨vx, -, -⟩ := off v x rv hx
    obtain ⟨vy, -, -⟩ := off v y rv hy
    have hne : x ≠ y := hxy.ne
    have hyx := hxy.symm
    clear off hx hy ra ru rv hreach hc h0
    refine ⟨SimpleGraph.mk (fun p q => (G.Adj p q ∧ p ≠ u ∧ q ≠ u ∧ p ≠ v ∧ q ≠ v ∧ ¬ (p = x ∧ q = y) ∧ ¬ (p = y ∧ q = x))
        ∨ (p = a ∧ q = x) ∨ (p = x ∧ q = a) ∨ (p = b ∧ q = y) ∨ (p = y ∧ q = b))
      ⟨fun p q h => by have := G.adj_comm p q; grind⟩ ⟨fun p h => by have := G.loopless.irrefl p; grind⟩, ?_, ?_, ?_⟩
    · intro z h; dsimp only at h; grind
    · intro z h; dsimp only at h; grind
    · intro w hwu hwv
      by_cases hwx : w = x
      · subst hwx
        exact ncard_swap (p := y) (q := a) hxy ax2 fun z => by
          simp only [SimpleGraph.mem_neighborSet]; grind
      by_cases hwy : w = y
      · subst hwy
        exact ncard_swap (p := x) (q := b) hyx by2 fun z => by
          simp only [SimpleGraph.mem_neighborSet]; grind
      by_cases hwa : w = a
      · subst hwa
        by_cases hwb : w = b
        · subst hwb
          refine (ncard_swap (s := insert x (G.neighborSet w \ {u})) (p := v) (q := y) ?_ ?_ fun z => ?_).trans
            (ncard_swap (p := u) (q := x) hua.symm ax1 fun z => ?_) <;>
          simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] <;> grind
        · exact ncard_swap (p := u) (q := x) hua.symm ax1 fun z => by
            simp only [SimpleGraph.mem_neighborSet]; grind
      by_cases hwb : w = b
      · subst hwb
        exact ncard_swap (p := v) (q := y) hvb.symm by1 fun z => by
          simp only [SimpleGraph.mem_neighborSet]; grind
      · congr 1
        ext z
        simp only [SimpleGraph.mem_neighborSet]
        grind

end Forcibly
