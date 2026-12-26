import Kneser94.Strategy
/-!
# The pebbling number of K(9,4) is at most 131
-/
namespace Kneser94
set_option maxRecDepth 20000

/-! ## Hanging vertices -/

/-- A vertex `v` hung from `p` with at most half its weight keeps the inequality valid. -/
theorem hang {L : List (Nat × Nat)} {K v w p : Nat} (hvp : Adj v p) (h0 : cf L v = 0)
    (hw : 2 * w ≤ cf L p) (h : ∀ C, ¬ Solvable 15 C → ws L C ≤ K) :
    ∀ C, ¬ Solvable 15 C → ws ((v, w) :: L) C ≤ K + w := by
  have key : ∀ n (C : Config), C v ≤ n → ¬ Solvable 15 C → ws ((v, w) :: L) C ≤ K + w := by
    intro n
    induction n with
    | zero =>
      intro C hn hC
      have := h C hC
      have e : C v = 0 := by omega
      simp only [ws, e]; omega
    | succ n ih =>
      intro C hn hC
      by_cases h2 : 2 ≤ C v
      · have h1 := mv_src C hvp.ne
        have := ih (move C v p) (by omega) (fun s => hC (.step C _ _ hvp h2 s))
        have hm := ws_move L C hvp.ne h2
        have e : w * (C v - 2) + 2 * w = w * C v := by
          rw [Nat.mul_comm 2 w, ← Nat.mul_add]; congr 1; omega
        simp only [ws, h1] at this ⊢
        omega
      · have := h C hC
        have : w * C v ≤ w * 1 := Nat.mul_le_mul_left w (by omega)
        simp only [ws]; omega
  exact fun C => key _ C (Nat.le_refl _)

/-- Add hanging vertices `(v, w, p)` one after another. -/
def build : List (Nat × Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], L => L
  | (v, w, _) :: H, L => build H ((v, w) :: L)
def good : List (Nat × Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | (v, w, p) :: H, L =>
    decide (Adj v p) && (Nat.beq (cf L v) 0 && (Nat.ble (2 * w) (cf L p) && good H ((v, w) :: L)))
def tot : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, w, _) :: H => w + tot H

theorem build_valid (H : List (Nat × Nat × Nat)) : ∀ (L : List (Nat × Nat)) (K : Nat),
    good H L = true → (∀ C, ¬ Solvable 15 C → ws L C ≤ K) →
    ∀ C, ¬ Solvable 15 C → ws (build H L) C ≤ K + tot H := by
  induction H with
  | nil => intro L K _ h C hC; exact h C hC
  | cons q H ih =>
    obtain ⟨v, w, p⟩ := q
    intro L K hg h C hC
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨g1, g2, g3, g4⟩ := hg
    have := ih _ _ g4 (hang g1 (Nat.eq_of_beq_eq_true g2) (Nat.le_of_ble_eq_true g3) h) C hC
    simp only [build, tot]; omega

/-- The core: tree vertices and the six raised vertices with weight 14. -/
def base : List (Nat × Nat) := (Y.map fun p => (p.1, 14)) ++ T

theorem base_valid (C : Config) (hC : ¬ Solvable 15 C) : ws base C ≤ 564 := by
  have := core_all _ C (Nat.le_refl _) hC
  unfold base
  rw [ws_append]
  simp only [Y, hs, ws, List.map_cons, List.map_nil] at this ⊢
  omega

def hung : List (Nat × Nat × Nat) :=
  [(225, 20, 30), (226, 20, 29), (228, 20, 27), (232, 20, 23), (83, 10, 420), (147, 10, 356), (275, 10, 228), (53, 10, 450), (149, 10, 354), (277, 10, 226), (57, 10, 450), (89, 10, 418), (281, 10, 226), (54, 10, 449), (86, 10, 417), (278, 10, 225), (58, 10, 449),
   (154, 10, 353), (282, 10, 225), (92, 10, 417), (156, 10, 353), (284, 10, 225), (108, 5, 147), (172, 5, 83), (300, 5, 83), (204, 7, 51), (332, 7, 51), (396, 7, 51), (106, 5, 149), (170, 7, 85), (298, 7, 85), (202, 5, 53), (330, 5, 53), (394, 7, 85), (102, 7, 153), (166, 5, 89), (294, 7, 153), (198, 5, 57), (326, 7, 153), (390, 5, 57), (105, 7, 150), (169, 5, 86), (297, 7, 150), (201, 5, 54), (329, 7, 150), (393, 5, 54), (101, 5, 154), (165, 7, 90), (293, 7, 90), (197, 5, 58), (325, 5, 58), (389, 7, 90), (99, 5, 156),
   (163, 5, 92), (291, 5, 92), (195, 7, 60), (323, 7, 60), (387, 7, 60)]

/-- All 81 weighted vertices; the weights add up to 1040. -/
def full : List (Nat × Nat) := build hung base

theorem full_valid (C : Config) (hC : ¬ Solvable 15 C) : ws full C ≤ 1040 := by
  have h := build_valid hung base 564 (by decide +kernel) base_valid C hC
  have e : tot hung = 476 := by decide +kernel
  rw [e] at h; exact h

/-! ## Symmetries -/

/-- Exchange the points `i` and `i + 1`. -/
def sw (i x : Nat) : Nat :=
  if x / 2 ^ i % 2 = x / 2 ^ (i + 1) % 2 then x else x ^^^ (3 * 2 ^ i)

/-- Apply a list of exchanges, last one first. -/
def act : List Nat → Nat → Nat
  | [], x => x
  | i :: l, x => sw i (act l x)

theorem sw_check : (List.range 8).all (fun i => verts.all fun a =>
    isV (sw i a) && Nat.beq (sw i (sw i a)) a &&
      verts.all fun b => Nat.beq (a &&& b) 0 == Nat.beq (sw i a &&& sw i b) 0) = true := by
  decide +kernel

theorem sw_facts {i a : Nat} (hi : i < 8) (ha : isV a = true) :
    isV (sw i a) = true ∧ sw i (sw i a) = a ∧
      ∀ b, isV b = true → a &&& b = 0 → sw i a &&& sw i b = 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp sw_check i (List.mem_range.mpr hi)) a
    (mem_verts.mpr ha)
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1, Nat.eq_of_beq_eq_true h.1.2, fun b hb hab => ?_⟩
  have := List.all_eq_true.mp h.2 b (mem_verts.mpr hb)
  rw [hab] at this
  exact Nat.eq_of_beq_eq_true (by simpa using this)

theorem sw_auto {i : Nat} (hi : i < 8) : Auto (sw i) where
  adj := fun _ _ h => ⟨(sw_facts hi h.1).1, (sw_facts hi h.2.1).1, (sw_facts hi h.1).2.2 _ h.2.1 h.2.2⟩
  inj := fun a b ha hb h => by rw [← (sw_facts hi ha).2.1, h, (sw_facts hi hb).2.1]

theorem act_isV (l : List Nat) (hl : ∀ i ∈ l, i < 8) {x : Nat} (hx : isV x = true) :
    isV (act l x) = true := by
  induction l with
  | nil => exact hx
  | cons i l ih =>
    exact (sw_facts (hl i (List.mem_cons_self ..)) (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))).1

theorem act_auto (l : List Nat) (hl : ∀ i ∈ l, i < 8) : Auto (act l) := by
  induction l with
  | nil => exact ⟨fun _ _ h => h, fun _ _ _ _ h => h⟩
  | cons i l ih =>
    have hl' : ∀ j ∈ l, j < 8 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have h1 := ih hl'
    have h2 := sw_auto (hl i (List.mem_cons_self ..))
    exact ⟨fun a b h => h2.adj _ _ (h1.adj a b h),
      fun a b ha hb h => h1.inj a b ha hb (h2.inj _ _ (act_isV l hl' ha) (act_isV l hl' hb) h)⟩

theorem ws_comp (l : List (Nat × Nat)) (g : Nat → Nat) (C : Config) :
    ws l (fun v => C (g v)) = ws (l.map fun p => (g p.1, p.2)) C := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, ws, ih]

/-! ## The average over ten symmetries -/

def rot : List Nat := [4, 5, 6, 7]
def dbl : List Nat := [5, 7, 6]
/-- Ten permutations of the points 4,...,8. -/
def ten : List (List Nat) :=
  [[], rot, rot ++ rot, rot ++ rot ++ rot, rot ++ rot ++ rot ++ rot,
   dbl, rot ++ dbl, rot ++ rot ++ dbl, rot ++ rot ++ rot ++ dbl, rot ++ rot ++ rot ++ rot ++ dbl]

def image (g : List Nat) : List (Nat × Nat) := full.map fun p => (act g p.1, p.2)
def avg : List (List Nat) → List (Nat × Nat)
  | [] => []
  | g :: G => image g ++ avg G

theorem ten_ok : ∀ g ∈ ten, (∀ i ∈ g, i < 8) ∧ act g 15 = 15 := by decide +kernel

theorem avg_valid (G : List (List Nat)) (hG : ∀ g ∈ G, (∀ i ∈ g, i < 8) ∧ act g 15 = 15)
    (C : Config) (hC : ¬ Solvable 15 C) : ws (avg G) C ≤ 1040 * G.length := by
  induction G with
  | nil => exact Nat.le_refl _
  | cons g G ih =>
    obtain ⟨h1, h2⟩ := hG g (List.mem_cons_self ..)
    have ih := ih fun k hk => hG k (List.mem_cons_of_mem _ hk)
    have : ¬ Solvable 15 (fun v => C (act g v)) := by
      intro s
      have := (act_auto g h1).solvable (by decide) (by rw [h2]; decide) s C fun v _ => Nat.le_refl _
      rw [h2] at this
      exact hC this
    have := full_valid _ this
    rw [ws_comp] at this
    simp only [avg, ws_append, image, List.length_cons]
    omega

theorem avg_check : (avg ten).all (fun p => isV p.1) = true ∧
    verts.all (fun v => Nat.beq v 15 || Nat.ble 80 (cf (avg ten) v)) = true := by
  decide +kernel

theorem at_root (C : Config) (h : 131 ≤ size C) : Solvable 15 C := by
  apply Classical.byContradiction
  intro hC
  have h1 := avg_valid ten ten_ok C hC
  have h0 : C 15 = 0 := by
    have : ¬ 1 ≤ C 15 := fun h => hC (.here C h)
    omega
  rw [ws_regroup (avg ten) C verts verts_nodup
    (fun p hp => mem_verts.mpr (List.all_eq_true.mp avg_check.1 p hp))] at h1
  have h2 := ws_le verts (fun _ => 80) (cf (avg ten)) C (by
    intro v hv
    have := List.all_eq_true.mp avg_check.2 v hv
    simp only [Bool.or_eq_true] at this
    rcases this with e | e
    · rw [Nat.eq_of_beq_eq_true e, h0]; exact Nat.le_refl _
    · exact Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true e))
  rw [ws_const] at h2
  have e : ten.length = 10 := rfl
  rw [e] at h1
  unfold size at h
  omega

/-! ## Every root -/

theorem size_check : (List.range 8).all (fun i =>
    verts.all fun v => Nat.beq (cf (verts.map fun x => (sw i x, 1)) v) 1) = true := by
  decide +kernel

theorem ws_perm (V : List Nat) (hV : V.Nodup) (g : Nat → Nat) (hg : ∀ v ∈ V, g v ∈ V)
    (hc : ∀ v ∈ V, cf (V.map fun x => (g x, 1)) v = 1) (C : Config) :
    ws (V.map fun v => (v, 1)) (fun v => C (g v)) = ws (V.map fun v => (v, 1)) C := by
  rw [ws_comp, List.map_map]
  have h := ws_regroup (V.map fun x => (g x, 1)) C V hV (by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact hg x hx)
  refine Eq.trans h ?_
  have e : (V.map fun v => (v, cf (V.map fun x => (g x, 1)) v)) = V.map fun v => (v, 1) :=
    List.map_congr_left fun v hv => by rw [hc v hv]
  rw [e]

theorem size_sw {i : Nat} (hi : i < 8) (C : Config) : size (fun v => C (sw i v)) = size C :=
  ws_perm verts verts_nodup (sw i)
    (fun _ hv => mem_verts.mpr (sw_facts hi (mem_verts.mp hv)).1)
    (fun v hv => Nat.eq_of_beq_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp size_check i (List.mem_range.mpr hi)) v hv)) C

theorem transport (l : List Nat) (hl : ∀ i ∈ l, i < 8) :
    ∀ C : Config, 131 ≤ size C → Solvable (act l 15) C := by
  induction l with
  | nil => exact at_root
  | cons i l ih =>
    intro C h
    have hi := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 8 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have hv := act_isV l hl' (x := 15) (by decide)
    exact (sw_auto hi).solvable hv (sw_facts hi hv).1
      (ih hl' (fun v => C (sw i v)) (by rw [size_sw hi]; exact h)) C fun v _ => Nat.le_refl _

/-- Exchanges that carry the point `from` up to `to`. -/
def carry (a b : Nat) : List Nat := ((List.range (b - a)).map fun k => a + k).reverse
/-- Exchanges that carry `{0,1,2,3}` to `{a,b,c,d}` with `a < b < c < d`. -/
def word (a b c d : Nat) : List Nat := carry 0 a ++ (carry 1 b ++ (carry 2 c ++ carry 3 d))

def words : List (List Nat) :=
  (List.range 9).flatMap fun a => (List.range 9).flatMap fun b => (List.range 9).flatMap fun c =>
    (List.range 9).filterMap fun d => if a < b ∧ b < c ∧ c < d then some (word a b c d) else none

theorem words_check : words.all (fun l => l.all fun i => Nat.blt i 8) = true ∧
    verts.all (fun r => words.any fun l => Nat.beq (act l 15) r) = true := by
  decide +kernel

/-- **π(K(9,4)) ≤ 131.** From any placement of at least 131 pebbles on the 126 vertices of the
Kneser graph K(9,4), a pebble can be moved to any chosen vertex. -/
theorem pebbling_le_131 (r : Nat) (hr : isV r = true) (C : Config) (h : 131 ≤ size C) :
    Solvable r C := by
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp words_check.2 r (mem_verts.mpr hr))
  rw [← Nat.eq_of_beq_eq_true e]
  refine transport l (fun i hi => ?_) C h
  exact Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp words_check.1 l hl) i hi)

theorem number_of_vertices : verts.length = 126 := by decide +kernel

end Kneser94
