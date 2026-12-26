import ForciblyConnectedOrder.LowerStep

/-!
# Partitions as a side and two finitely supported families

A partition is a triple `(D, m, g)`: the side `D` of its square, the number `m k` of parts equal to
`k` below the square and the number `g k` of columns of height `k` to its right, `1 ≤ k ≤ D`. This is
the content of `Walk`, written with finitely supported functions on `ℕ` so that ranges of sizes can
be cut and glued. `Cs N` are the triples of size `N`, `UL L n` those of size `2 n` that satisfy the
inequalities `V i ≥ i` for `L ≤ i ≤ D`, and `U n = UL 1 n` are the graphical ones.
-/

open Finset

namespace Forcibly

abbrev Cf : Type := ℕ × (ℕ →₀ ℕ) × (ℕ →₀ ℕ)

/-- `∑_{k ≤ j} k m_k`. -/
def mom (j : ℕ) (m : ℕ →₀ ℕ) : ℕ := ∑ k ∈ Icc 1 j, k * m k

/-- The multiplicities live in `1, …, D`. -/
def Fits (t : Cf) : Prop := t.2.1.support ⊆ Icc 1 t.1 ∧ t.2.2.support ⊆ Icc 1 t.1

def size (t : Cf) : ℕ := t.1 ^ 2 + mom t.1 t.2.1 + mom t.1 t.2.2

def V (t : Cf) (i : ℕ) : ℤ := ∑ k ∈ Icc 1 t.1, ((min i k : ℕ) : ℤ) * ((t.2.1 k : ℤ) - t.2.2 k)

theorem sum_Icc_fin {M : Type*} [AddCommMonoid M] (D : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 D, f k = ∑ j : Fin D, f (j + 1) := by
  induction D with
  | zero => simp
  | succ D ih => rw [sum_Icc_succ_top (by omega), ih, Fin.sum_univ_castSucc]; rfl

theorem zero_of_supp {D k : ℕ} {m : ℕ →₀ ℕ} (h : m.support ⊆ Icc 1 D) (hk : k ∉ Icc 1 D) :
    m k = 0 := by
  by_contra h0
  exact hk (h (Finsupp.mem_support_iff.2 h0))

def toWalk (t : Cf) : WalkData :=
  ⟨t.1, fun j => (t.2.1 (j + 1) : ℤ) - t.2.2 (j + 1), fun j => min (t.2.1 (j + 1)) (t.2.2 (j + 1))⟩

theorem wsize_toWalk (t : Cf) : wsize (toWalk t) = size t := by
  rw [toWalk, wsize_mk, size, mom, mom, sum_Icc_fin, sum_Icc_fin, add_assoc, add_assoc, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have : ((t.2.1 (j + 1) : ℤ) - t.2.2 (j + 1)).natAbs + 2 * min (t.2.1 (j + 1)) (t.2.2 (j + 1)) =
    t.2.1 (j + 1) + t.2.2 (j + 1) := by omega
  rw [← mul_add, ← this]; ring

theorem walk_toWalk (t : Cf) (i : ℕ) : walk (toWalk t).2.1 i = V t (i + 1) := by
  rw [V, sum_Icc_fin]; rfl

theorem toWalk_inj {s t : Cf} (hs : Fits s) (ht : Fits t) (h : toWalk s = toWalk t) : s = t := by
  obtain ⟨D, m, g⟩ := s
  obtain ⟨D', m', g'⟩ := t
  obtain rfl : D = D' := congrArg Sigma.fst h
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  have h3 := (Prod.mk.inj h2).1
  have h4 := (Prod.mk.inj h2).2
  have key : ∀ k, m k = m' k ∧ g k = g' k := by
    intro k
    by_cases hk : k ∈ Icc 1 D
    · obtain ⟨a, b⟩ := mem_Icc.1 hk
      have e3 := congrFun h3 ⟨k - 1, by omega⟩
      have e4 := congrFun h4 ⟨k - 1, by omega⟩
      simp only [Nat.sub_add_cancel a] at e3 e4
      omega
    · exact ⟨(zero_of_supp hs.1 hk).trans (zero_of_supp ht.1 hk).symm,
        (zero_of_supp hs.2 hk).trans (zero_of_supp ht.2 hk).symm⟩
  have e1 : m = m' := Finsupp.ext fun k => (key k).1
  have e2 : g = g' := Finsupp.ext fun k => (key k).2
  rw [e1, e2]

/-- A family on `Fin D` as a finitely supported function. -/
noncomputable def lift {D : ℕ} (f : Fin D → ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Icc 1 D) (fun k => if h : 1 ≤ k ∧ k ≤ D then f ⟨k - 1, by omega⟩ else 0)
    fun k hk => by
      by_contra h
      rw [mem_Icc] at h
      exact hk (dif_neg h)

theorem lift_apply {D : ℕ} (f : Fin D → ℕ) (j : Fin D) : lift f (j + 1) = f j := by
  have : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ D := ⟨by omega, j.2⟩
  simp [lift, Finsupp.onFinset_apply, this]

theorem lift_supp {D : ℕ} (f : Fin D → ℕ) : (lift f).support ⊆ Icc 1 D :=
  Finsupp.support_onFinset_subset

theorem toWalk_surj (w : WalkData) : ∃ t, Fits t ∧ toWalk t = w := by
  obtain ⟨D, ξ, h⟩ := w
  refine ⟨(D, lift fun j => h j + (ξ j).toNat, lift fun j => h j + (-ξ j).toNat),
    ⟨lift_supp _, lift_supp _⟩, ?_⟩
  unfold toWalk
  congr 1
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp only [lift_apply]; push_cast; omega
  · simp only [lift_apply]; omega

open Classical in
/-- The triples of size `N`. -/
noncomputable def Cs (N : ℕ) : Finset Cf :=
  ((Parts N).map (Equiv.ofBijective ofWalk ofWalk_bijective).symm.toEmbedding).image
    fun w => (toWalk_surj w).choose

theorem mem_Cs {N : ℕ} {t : Cf} : t ∈ Cs N ↔ Fits t ∧ size t = N := by
  classical
  have key : ∀ w, Fits (toWalk_surj w).choose ∧ toWalk (toWalk_surj w).choose = w := fun w =>
    (toWalk_surj w).choose_spec
  have hw : ∀ w, w ∈ (Parts N).map (Equiv.ofBijective ofWalk ofWalk_bijective).symm.toEmbedding ↔
      wsize w = N := by
    intro w
    rw [mem_map_equiv, Equiv.symm_symm, Equiv.ofBijective_apply, mem_Parts, card_ofWalk]
  constructor
  · intro h
    obtain ⟨w, h1, rfl⟩ := mem_image.1 h
    refine ⟨(key w).1, ?_⟩
    rw [← wsize_toWalk, (key w).2]
    exact (hw w).1 h1
  · rintro ⟨h1, h2⟩
    refine mem_image.2 ⟨toWalk t, (hw _).2 ((wsize_toWalk t).trans h2), ?_⟩
    exact toWalk_inj (key _).1 h1 (key _).2

theorem card_Cs (N : ℕ) : (Cs N).card = p N := by
  classical
  rw [Cs, card_image_of_injective, card_map, p]
  intro a b h
  have := congrArg toWalk h
  rwa [(toWalk_surj a).choose_spec.2, (toWalk_surj b).choose_spec.2] at this

open Classical in
noncomputable def UL (L n : ℕ) : Finset Cf :=
  (Cs (2 * n)).filter fun t => ∀ i, L ≤ i → i ≤ t.1 → (i : ℤ) ≤ V t i

theorem mem_UL {L n : ℕ} {t : Cf} : t ∈ UL L n ↔
    Fits t ∧ size t = 2 * n ∧ ∀ i, L ≤ i → i ≤ t.1 → (i : ℤ) ≤ V t i := by
  rw [UL, mem_filter, mem_Cs, and_assoc]

noncomputable abbrev U (n : ℕ) : Finset Cf := UL 1 n

theorem toWalk_mem {n : ℕ} {t : Cf} (ht : Fits t) : toWalk t ∈ walks n ↔ t ∈ U n := by
  rw [mem_walks, mem_UL, wsize_toWalk]
  have : Above (toWalk t) ↔ ∀ i, 1 ≤ i → i ≤ t.1 → (i : ℤ) ≤ V t i := by
    constructor
    · intro h i h1 h2
      have := h (i - 1) (show i - 1 < t.1 by omega)
      rw [walk_toWalk, Nat.sub_add_cancel h1] at this
      push_cast [h1] at this
      linarith
    · intro h i hi
      rw [walk_toWalk]
      exact_mod_cast h (i + 1) (by omega) hi
  rw [this]
  exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩

theorem card_U (n : ℕ) : (U n).card = A n := by
  rw [← card_walks]
  refine card_bij (fun t _ => toWalk t) (fun t ht => (toWalk_mem (mem_UL.1 ht).1).2 ht)
    (fun s hs t ht h => toWalk_inj (mem_UL.1 hs).1 (mem_UL.1 ht).1 h) fun w hw => ?_
  obtain ⟨t, h1, rfl⟩ := toWalk_surj w
  exact ⟨t, (toWalk_mem h1).1 hw, rfl⟩

theorem UL_mono {L L' n : ℕ} (h : L ≤ L') : UL L n ⊆ UL L' n := fun _ ht =>
  mem_UL.2 ⟨(mem_UL.1 ht).1, (mem_UL.1 ht).2.1, fun i h1 h2 => (mem_UL.1 ht).2.2 i (h.trans h1) h2⟩

/-! ### Moments -/

theorem mom_add (j : ℕ) (a b : ℕ →₀ ℕ) : mom j (a + b) = mom j a + mom j b := by
  simp only [mom, Finsupp.add_apply, mul_add, sum_add_distrib]

theorem mom_single {j k : ℕ} (a : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ j) :
    mom j (Finsupp.single k a) = k * a := by
  rw [mom, sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (mem_Icc.2 ⟨h1, h2⟩) h

theorem mom_of_supp {D j : ℕ} {m : ℕ →₀ ℕ} (h : m.support ⊆ Icc 1 D) (hj : D ≤ j) :
    mom j m = mom D m := by
  refine (sum_subset (Icc_subset_Icc le_rfl hj) fun k _ hk => ?_).symm
  rw [zero_of_supp h hk, mul_zero]

theorem mom_mono {i j : ℕ} (h : i ≤ j) (m : ℕ →₀ ℕ) : mom i m ≤ mom j m :=
  sum_le_sum_of_subset (Icc_subset_Icc le_rfl h)

theorem mom_le_size {t : Cf} (h : Fits t) (j : ℕ) : mom j t.2.1 + mom j t.2.2 ≤ size t := by
  have e1 : mom j t.2.1 ≤ mom t.1 t.2.1 := by
    rcases le_total j t.1 with hj | hj
    · exact mom_mono hj _
    · exact (mom_of_supp h.1 hj).le
  have e2 : mom j t.2.2 ≤ mom t.1 t.2.2 := by
    rcases le_total j t.1 with hj | hj
    · exact mom_mono hj _
    · exact (mom_of_supp h.2 hj).le
  unfold size; omega

/-! ### Adding and removing parts -/

theorem Fits.add {D k : ℕ} {m g : ℕ →₀ ℕ} (h : Fits (D, m, g)) (h1 : 1 ≤ k) (h2 : k ≤ D) (a b : ℕ) :
    Fits (D, m + Finsupp.single k a, g + Finsupp.single k b) := by
  have : ∀ c : ℕ, (Finsupp.single k c).support ⊆ Icc 1 D := fun c =>
    Finsupp.support_single_subset.trans (singleton_subset_iff.2 (mem_Icc.2 ⟨h1, h2⟩))
  exact ⟨Finsupp.support_add.trans (union_subset h.1 (this a)),
    Finsupp.support_add.trans (union_subset h.2 (this b))⟩

theorem size_add {D k : ℕ} (m g : ℕ →₀ ℕ) (h1 : 1 ≤ k) (h2 : k ≤ D) (a b : ℕ) :
    size (D, m + Finsupp.single k a, g + Finsupp.single k b) = size (D, m, g) + k * (a + b) := by
  simp only [size, mom_add, mom_single _ h1 h2]; ring

theorem V_add {D k : ℕ} (m g : ℕ →₀ ℕ) (h1 : 1 ≤ k) (h2 : k ≤ D) (a b i : ℕ) :
    V (D, m + Finsupp.single k a, g + Finsupp.single k b) i =
      V (D, m, g) i + (min i k : ℕ) * ((a : ℤ) - b) := by
  have : ((min i k : ℕ) : ℤ) * ((a : ℤ) - b) = ∑ l ∈ Icc 1 D, ((min i l : ℕ) : ℤ) *
      (((Finsupp.single k a) l : ℤ) - (Finsupp.single k b) l) := by
    rw [sum_eq_single k]
    · simp
    · intro c _ hc; simp [hc.symm]
    · intro h; exact absurd (mem_Icc.2 ⟨h1, h2⟩) h
  rw [this, V, V, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [Finsupp.add_apply]; push_cast; ring

theorem Fits.sub {D k : ℕ} {m g : ℕ →₀ ℕ} (h : Fits (D, m, g)) (a b : ℕ) :
    Fits (D, m - Finsupp.single k a, g - Finsupp.single k b) :=
  ⟨(Finsupp.support_mono tsub_le_self).trans h.1, (Finsupp.support_mono tsub_le_self).trans h.2⟩

theorem sub_single_add {m : ℕ →₀ ℕ} {k a : ℕ} (h : a ≤ m k) :
    m - Finsupp.single k a + Finsupp.single k a = m :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h)

end Forcibly
