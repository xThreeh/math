import BanLinial.Sets

/-!
# Replacing every vertex by a clique

If no nonconstant set of vertices of a `d`-regular graph `G` is fixed by the threshold `θ`, then the graph
in which every vertex of `G` becomes a clique of size `t` has no `s`-internal partition for `s / t + 1 = θ`.
-/

namespace BanLinial

/-- The vertices with at least `θ` members of `p` in the closed neighbourhood are those of `p` only when `p`
is constant. -/
def Rigid {n} (G : Graph n) (θ : Nat) : Prop :=
  ∀ p, (∀ x, p x = true ↔ θ ≤ G.deg p x + (if p x = true then 1 else 0)) → ∀ x y, p x = p y

/-- Equal or adjacent. -/
def Graph.near {n} (G : Graph n) (x y : Fin n) : Bool := decide (x = y) || G.adj x y

theorem closed_deg {n} (G : Graph n) (p : Fin n → Bool) (x : Fin n) :
    G.deg p x + (if p x = true then 1 else 0) = cnt (lift fun y => G.near x y && p y) n := by
  unfold Graph.deg
  rw [countP_finRange, cnt_remove (lift fun y => G.near x y && p y) (lift fun y => G.adj x y && p y) x.val
    (by simp [lift, G.irrefl]) ?_ n]
  · simp [lift, Graph.near]
  · intro i hi
    by_cases c : i < n
    · have : x ≠ ⟨i, c⟩ := by intro e; apply hi; rw [e]
      simp [lift, c, Graph.near, this]
    · simp [lift, c]

theorem block_lt {t m : Nat} (x : Fin (t * m)) : x.val / t < m := Nat.div_lt_of_lt_mul x.isLt

def block {t m : Nat} (x : Fin (t * m)) : Fin m := ⟨x.val / t, block_lt x⟩

/-- Every vertex becomes a clique of size `t`. -/
def Graph.blow {m} (G : Graph m) (t : Nat) : Graph (t * m) where
  adj x y := decide (x ≠ y) && G.near (block x) (block y)
  symm x y := by
    simp only [Graph.near, G.symm (block x)]
    congr 1
    · simp [eq_comm]
    · simp [eq_comm]
  irrefl x := by simp

theorem blow_near {m} (G : Graph m) (t : Nat) (x y : Fin (t * m)) : (G.blow t).near x y = G.near (block x) (block y) := by
  by_cases h : x = y
  · simp [h, Graph.near]
  · simp [Graph.near, Graph.blow, h]

/-- The closed count in the large graph is `t` times the closed count in the small one. -/
theorem blow_count {m} (G : Graph m) {t : Nat} (ht : 1 ≤ t) (q : Fin m → Bool) (x : Fin (t * m)) :
    (G.blow t).deg (fun y => q (block y)) x + (if q (block x) = true then 1 else 0)
      = t * (G.deg q (block x) + (if q (block x) = true then 1 else 0)) := by
  rw [closed_deg (G.blow t) (fun y => q (block y)) x, closed_deg, ← cnt_blocks _ t ht]
  apply cnt_congr
  intro i hi
  have : i / t < m := Nat.div_lt_of_lt_mul hi
  simp [lift, hi, this, blow_near, block]

theorem blow_regular {m d} {G : Graph m} {t : Nat} (ht : 1 ≤ t) (h : G.Regular d) : (G.blow t).Regular (t * (d + 1) - 1) := by
  intro x
  have := blow_count G ht (fun _ => true) x
  rw [h (block x)] at this
  simp at this; omega

theorem blow_connected {m} {G : Graph m} {t : Nat} (ht : 1 ≤ t) (h : G.Connected) : (G.blow t).Connected := by
  have key : ∀ u v, G.Reach u v → ∀ x y : Fin (t * m), block x = u → block y = v → (G.blow t).Reach x y := by
    intro u v r
    induction r with
    | refl =>
      intro x y hx hy
      by_cases e : x = y
      · rw [e]; exact .refl _
      · exact .step (.refl _) (by simp [Graph.blow, Graph.near, e, hx, hy])
    | @step v w _ a ih =>
      intro x y hx hy
      have hv : t * v.val < t * m := Nat.mul_lt_mul_of_pos_left v.isLt (by omega)
      have bv : block (⟨t * v.val, hv⟩ : Fin (t * m)) = v := by
        apply Fin.ext; simp [block, Nat.mul_div_cancel_left _ (show 0 < t by omega)]
      refine .step (ih x ⟨t * v.val, hv⟩ hx bv) ?_
      have ne : (⟨t * v.val, hv⟩ : Fin (t * m)) ≠ y := by
        intro e
        rw [← e, bv] at hy
        rw [hy, G.irrefl] at a; cases a
      simp [Graph.blow, Graph.near, ne, bv, hy, a]
  intro x y
  exact key _ _ (h _ _) x y rfl rfl

theorem blow_no_partition {m d s θ} {G : Graph m} {t : Nat} (ht : 1 ≤ t) (h : G.Regular d) (r : Rigid G θ)
    (hs : s / t + 1 = θ) (p) : ¬ (G.blow t).Internal (t * (d + 1) - 1) s p := by
  rintro ⟨⟨x1, h1⟩, ⟨x0, h0⟩, hin, hout⟩
  have reg := blow_regular ht h
  have rule : ∀ x, p x = true ↔ s + 1 ≤ (G.blow t).deg p x + (if p x = true then 1 else 0) := by
    intro x
    cases hx : p x
    · have a := hout x hx; have b := deg_compl (G.blow t) p x; rw [reg x] at b
      simp; omega
    · have a := hin x hx; simp; exact a
  have twin : ∀ x y, block x = block y → p x = p y := by
    intro x y e
    have a := rule x
    have b := rule y
    rw [closed_deg] at a b
    simp only [blow_near, e] at a b
    have := a.trans b.symm
    cases hx : p x <;> cases hy : p y <;> simp [hx, hy] at this ⊢
  have rep : ∀ u : Fin m, t * u.val < t * m := fun u => Nat.mul_lt_mul_of_pos_left u.isLt (by omega)
  have brep : ∀ u : Fin m, block (⟨t * u.val, rep u⟩ : Fin (t * m)) = u := by
    intro u; apply Fin.ext; simp [block, Nat.mul_div_cancel_left _ (show 0 < t by omega)]
  let q : Fin m → Bool := fun u => p ⟨t * u.val, rep u⟩
  have pq : p = fun x => q (block x) := by
    funext x; exact twin _ _ (brep _).symm
  have fx : ∀ u, q u = true ↔ θ ≤ G.deg q u + (if q u = true then 1 else 0) := by
    intro u
    have a := rule ⟨t * u.val, rep u⟩
    have c := blow_count G ht q ⟨t * u.val, rep u⟩
    rw [← pq] at c
    simp only [brep] at c
    refine a.trans ?_
    show s + 1 ≤ _ + (if q u = true then 1 else 0) ↔ _
    rw [c, ← hs, Nat.succ_le_iff, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
  have := r q fx (block x1) (block x0)
  rw [pq] at h1 h0
  simp only at h1 h0
  rw [h1, h0] at this; cases this

theorem arc_rigid {P W θ : Nat} {f : Nat → Nat} {T : List (List Nat)} (hP : 0 < P) (g : Good P W f)
    (hT : Table P W f T) {q : Nat} (hN : 2 * W ≤ P * q) (hpos : 0 < P * q)
    (hc : ∀ (b : Nat → Bool) n, 0 < n → Rule P W θ T b → (∀ i, b (i + n) = b i) → ∀ x y, b x = b y) :
    Rigid (arcGraph P W f (P * q)) θ := by
  intro p rule x y
  have R : Rule P W θ T (ext hpos p) := by
    intro x hx e he
    obtain ⟨a, b⟩ := hT (x % P) (Nat.mod_lt _ hP) e he
    rw [Nat.mod_add_mod] at b
    refine ⟨a, ?_⟩
    have h := arc_count hP g hN hpos p (x + e) (by omega) ⟨(x + e) % (P * q), Nat.mod_lt _ hpos⟩ rfl
    have ru := rule ⟨(x + e) % (P * q), Nat.mod_lt _ hpos⟩
    rw [b, Nat.add_sub_cancel] at h
    show p _ = true ↔ _
    rw [ru]; omega
  have cst := hc _ _ hpos R (fun i => by simp [ext])
  have val : ∀ x : Fin (P * q), p x = ext hpos p x.val := by
    intro x; simp [ext, Nat.mod_eq_of_lt x.isLt]
  rw [val, val y]; exact cst _ _

/-- What the computer checks for a pattern of `W` arcs of length `W` and a threshold `θ`. -/
def Checked (W θ : Nat) (T : List (List Nat)) (k : Nat) : Prop :=
  dies W ((many θ W).getD θ 0) T k 0 (mask.full W) = true ∧
  stays W ((many θ W).getD θ 0) T (grow W ((many θ W).getD θ 0) T (3 * W) 0 0) W 0
    (grow W ((many θ W).getD θ 0) T (3 * W) 0 0) = true

/-- The graphs of a pattern whose rule only allows constant periodic words. -/
theorem large_graphs_of {W θ s d t : Nat} {f : Nat → Nat} {T : List (List Nat)} (hW : 0 < W) (g : Good W W f)
    (hT : Table W W f T) 
    (hc : ∀ (b : Nat → Bool) n, 0 < n → Rule W W θ T b → (∀ i, b (i + n) = b i) → ∀ x y, b x = b y)
    (ht : 1 ≤ t) (hd : d + 1 = t * W) (hs : s / t + 1 = θ) (hsd : s ≤ d) (N : Nat) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ (¬ ∃ p, G.Internal d s p) ∧ ¬ ∃ p, G.Internal d (d - s) p := by
  have hN : 2 * W ≤ W * (N + 2) := by rw [Nat.mul_add, Nat.mul_comm W 2]; omega
  have hpos : 0 < W * (N + 2) := Nat.mul_pos hW (by omega)
  have ri := arc_rigid hW g hT hN hpos (θ := θ) hc
  have reg := arc_regular hW g hN hpos
  have e : d = t * (W - 1 + 1) - 1 := by rw [Nat.sub_add_cancel hW]; omega
  have key := fun p => blow_no_partition ht reg ri hs p
  have rb := blow_regular ht reg
  rw [← e] at key rb
  refine ⟨t * (W * (N + 2)), ?_, _, rb, blow_connected ht (arc_connected hW g hN hpos), fun ⟨p, h⟩ => key p h, fun ⟨p, h⟩ => ?_⟩
  · have a : N + 2 ≤ W * (N + 2) := Nat.le_mul_of_pos_left _ hW
    have b : W * (N + 2) ≤ t * (W * (N + 2)) := Nat.le_mul_of_pos_left _ ht
    omega
  · have := h.swap (by omega)
    rw [show d - (d - s) = s by omega] at this
    exact key _ this

theorem large_graphs {W θ s d t k : Nat} {f : Nat → Nat} {T : List (List Nat)} (hW : 0 < W) (g : Good W W f)
    (hT : Table W W f T) (hc : Checked W θ T k) (ht : 1 ≤ t) (hd : d + 1 = t * W) (hs : s / t + 1 = θ) (hsd : s ≤ d) (N : Nat) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ (¬ ∃ p, G.Internal d s p) ∧ ¬ ∃ p, G.Internal d (d - s) p :=
  large_graphs_of hW g hT (fun _ _ hn r per => rigid hW (level_many θ W) hc.1 hc.2 r hn per) ht hd hs hsd N

end BanLinial
