import ConvexPentagons.Five
import ConvexPentagons.Words

/-!
What the program keeps of a set of points, and what it does when a point is added.
-/
open Finset
namespace ConvexPentagons

theorem tab_get {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) : (tab n f).getD i d = if i < n then f i else d := by
  unfold tab
  by_cases h : i < n <;> simp [Array.getD, h]

theorem bit_eq (m i : ℕ) : bit m i = (m.testBit i).toNat := by
  rw [bit, Nat.testBit, Nat.and_comm]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h | h <;> simp [Nat.one_and_eq_mod_two, Nat.and_one_is_mod, h]

theorem testBit_without (a b i : ℕ) : (without a b).testBit i = (a.testBit i && !b.testBit i) := by
  rw [without, Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl

theorem testBit_all (n i : ℕ) : (2 ^ n - 1).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i

theorem testBit_pow (n i : ℕ) : (2 ^ n).testBit i = decide (n = i) := Nat.testBit_two_pow

theorem testBit_top {a n : ℕ} (h : a < 2 ^ n) (b : Bool) (i : ℕ) :
    (a + b.toNat * 2 ^ n).testBit i = if i = n then b else a.testBit i := by
  rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ h]
  by_cases h1 : i < n
  · rw [if_pos h1, if_neg (by omega)]
  · rw [if_neg h1]
    by_cases h2 : i = n
    · subst h2; cases b <;> simp
    · rw [if_neg h2, Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      obtain ⟨k, hk⟩ : ∃ k, i - n = k + 1 := ⟨i - n - 1, by omega⟩
      rw [hk]; cases b <;> simp [Nat.testBit_succ]

/-! ### Quadruples -/

theorem mem_filter_any {α : Type*} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p i s ↔ a ∈ s ∧ p a := mem_filter

theorem subs_eq {α : Type} : ∀ (k : ℕ) (l : List α), subs k l = List.sublistsLen k l
  | 0, l => by simp [subs]
  | k + 1, [] => by simp [subs]
  | k + 1, a :: l => by rw [subs, List.sublistsLen_succ_cons, subs_eq (k + 1) l, subs_eq k l]

theorem countP_filterMap_filter {α β : Type} (g : α → Option β) (r h : β → Bool) : ∀ L : List α,
    ((L.filterMap g).filter r).countP h = L.countP fun l => (g l).any fun x => r x && h x
  | [] => rfl
  | a :: L => by
    rw [List.countP_cons, ← countP_filterMap_filter g r h L]
    cases e : g a with
    | none => simp [List.filterMap_cons_none e]
    | some b =>
      rw [List.filterMap_cons_some e]
      by_cases h1 : r b = true
      · rw [List.filter_cons_of_pos h1, List.countP_cons]; simp [h1]
      · rw [List.filter_cons_of_neg h1]; simp [h1]

/-- The number of `k`-subsets of `0, …, n - 1` with a property, counted on the lists. -/
theorem countP_subs (k n : ℕ) (Q : Finset ℕ → Prop) [DecidablePred Q] :
    (subs k (List.range n)).countP (fun l => decide (Q l.toFinset)) = (((range n).powersetCard k).filter Q).card := by
  have e0 : (((range n).powersetCard k).filter Q).card = ((range n).powersetCard k).val.countP Q := by
    rw [Multiset.countP_eq_card_filter]; rfl
  rw [subs_eq, e0]
  have e : ((range n).powersetCard k).val.map Finset.val = (range n).val.powersetCard k := map_val_val_powersetCard _ _
  have e2 : (range n).val.powersetCard k = Multiset.ofList (((List.range n).sublistsLen k).map Multiset.ofList) := by
    rw [show (range n).val = ((List.range n : List ℕ) : Multiset ℕ) from rfl, Multiset.powersetCard_coe]
  have h1 : ((range n).powersetCard k).val.countP Q = (((range n).powersetCard k).val.map Finset.val).countP fun m => Q m.toFinset := by
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    congr 1
    refine Multiset.filter_congr fun S _ => ?_
    rw [Finset.val_toFinset]
  rw [h1, e, e2, Multiset.coe_countP, List.countP_map]
  exact List.countP_congr fun l _ => Iff.rfl

theorem mem_subs {k n : ℕ} {l : List ℕ} (h : l ∈ subs k (List.range n)) : l.Pairwise (· < ·) ∧ l.length = k ∧ ∀ x ∈ l, x < n := by
  rw [subs_eq, List.mem_sublistsLen] at h
  exact ⟨List.pairwise_lt_range.sublist h.1, h.2, fun x hx => List.mem_range.mp (h.1.subset hx)⟩

/-! ### The configuration of a set of points -/

variable {ι : Type*} [DecidableEq ι]

/-- The configuration `c` describes the points `f 0, …, f (n - 1)`. -/
structure Rep (s : ι → ι → ι → Bool) (c : Conf) (F : Finset ι) (f : ℕ → ι) : Prop where
  inj : ∀ i < c.n, ∀ j < c.n, f i = f j → i = j
  img : (range c.n).image f = F
  pos : ∀ a < c.n, ∀ b < c.n, a ≠ b → ∀ x, (c.P a b).testBit x = (decide (x < c.n ∧ x ≠ a ∧ x ≠ b) && s (f a) (f b) (f x))
  deg : ∀ i < c.n, c.deg.getD i 0 = degree s F (f i)
  tot : c.tot = total s F

variable {s : ι → ι → ι → Bool} {c : Conf} {F : Finset ι} {f : ℕ → ι}

theorem Rep.mem (R : Rep s c F f) {i : ℕ} (hi : i < c.n) : f i ∈ F := by
  rw [← R.img]; exact mem_image_of_mem f (mem_range.mpr hi)

theorem Rep.ex (R : Rep s c F f) {x : ι} (hx : x ∈ F) : ∃ i < c.n, f i = x := by
  rw [← R.img] at hx; simpa using hx

theorem Rep.card (R : Rep s c F f) : F.card = c.n := by
  rw [← R.img, card_image_of_injOn, card_range]
  intro i hi j hj e
  exact R.inj i (by simpa using hi) j (by simpa using hj) e

theorem Rep.ne (R : Rep s c F f) {i j : ℕ} (hi : i < c.n) (hj : j < c.n) (h : i ≠ j) : f i ≠ f j := fun e => h (R.inj i hi j hj e)

theorem Rep.lt (R : Rep s c F f) {a b : ℕ} (ha : a < c.n) (hb : b < c.n) (h : a ≠ b) : c.P a b < 2 ^ c.n := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [R.pos a ha b hb h]; simp [show ¬ i < c.n by omega]

/-- The masks `o` are the positions of the new point `p`. -/
def Seen (s : ι → ι → ι → Bool) (c : Conf) (f : ℕ → ι) (p : ι) (o : ℕ → ℕ) : Prop :=
  ∀ a < c.n, ∀ x, (o a).testBit x = (decide (x < c.n ∧ x ≠ a) && s (f a) (f x) p)

theorem Seen.lt {p : ι} {o : ℕ → ℕ} (S : Seen s c f p o) {a : ℕ} (ha : a < c.n) : o a < 2 ^ c.n := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [S a ha]; simp [show ¬ i < c.n by omega]

/-- The options contain the position of every new point. -/
theorem Rep.option (R : Rep s c F f) (O : Orient s) {p : ι} (hp : p ∉ F) {a : ℕ} (ha : a < c.n) (hn : 2 ≤ c.n) :
    ∃ i < 2 * (c.n - 1), ∀ x, ((c.options a).getD i 0).testBit x = (decide (x < c.n ∧ x ≠ a) && s (f a) (f x) p) := by
  have hX : (F.erase (f a)).Nonempty := card_pos.mp (by rw [card_erase_of_mem (R.mem ha), R.card]; omega)
  have hap : f a ≠ p := fun e => hp (e ▸ R.mem ha)
  obtain ⟨y, hy, h⟩ := O.gap (f a) p _ hX (notMem_erase _ _) (fun g => hp (mem_of_mem_erase g)) hap
  rw [mem_erase] at hy
  obtain ⟨g, hg, rfl⟩ := R.ex hy.2
  have hga : g ≠ a := fun e => hy.1 (by rw [e])
  have key : ∀ x < c.n, x ≠ a → x ≠ g → (s (f a) (f g) (f x) = !(s (f a) (f x) p == s (f a) (f g) p)) := by
    intro x hx hxa hxg
    have h1 := h (f x) (mem_erase.mpr ⟨R.ne hx ha hxa, R.mem hx⟩) (R.ne hx hg hxg)
    have h2 : s (f a) (f x) (f g) = (s (f a) (f x) p == s (f a) (f g) p) := by
      rw [Bool.eq_iff_iff, h1, beq_iff_eq]
    rw [← h2, ← O.swap (f a) (f x) (f g) (R.ne ha hx (Ne.symm hxa)) (R.ne ha hg (Ne.symm hga)) (R.ne hx hg hxg)]
    exact O.rot _ _ _
  set k := if g < a then g else g - 1 with hk
  have hk' : (if k < a then k else k + 1) = g := by rw [hk]; split_ifs <;> omega
  have hkn : k < c.n - 1 := by rw [hk]; split_ifs <;> omega
  have hP := R.pos a ha g hg (Ne.symm hga)
  rcases hs : s (f a) (f g) p with _ | _
  · refine ⟨2 * k + 1, by omega, fun x => ?_⟩
    rw [Conf.options, tab_get, if_pos (by omega)]
    simp only [show (2 * k + 1) / 2 = k by omega, hk', show (2 * k + 1) % 2 = 1 by omega]
    simp only [Nat.succ_ne_self, one_ne_zero, beq_iff_eq, if_false]
    rw [hP]
    by_cases h1 : x < c.n
    · by_cases h2 : x = a
      · simp [h2]
      · by_cases h3 : x = g
        · subst h3; simp [hs]
        · rw [key x h1 h2 h3, hs]; simp [h1, h2, h3]
    · simp [h1]
  · refine ⟨2 * k, by omega, fun x => ?_⟩
    rw [Conf.options, tab_get, if_pos (by omega)]
    simp only [show (2 * k) / 2 = k by omega, hk', show (2 * k) % 2 = 0 by omega]
    simp only [beq_self_eq_true, if_true]
    rw [testBit_without, testBit_without, testBit_all, testBit_pow, hP]
    by_cases h1 : x < c.n
    · by_cases h2 : x = a
      · simp [h2]
      · by_cases h3 : x = g
        · subst h3; simp [hs, h1, h2, Ne.symm h2]
        · rw [key x h1 h2 h3, hs]; simp [h1, h2, h3, Ne.symm h2]
    · simp [h1]

/-! ### The convex pentagons with the new point -/

theorem pentTable_get {m : ℕ} (h : m < 1024) : pentTable.getD m false = isPent m := by rw [pentTable, tab_get, if_pos h]

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp

/-- The five points of a quadruple and the new one. -/
def quint (f : ℕ → ι) (p : ι) (x y z t : ℕ) : ℕ → ι := fun i => match i with | 0 => f x | 1 => f y | 2 => f z | 3 => f t | _ => p

theorem Rep.quint_inj (R : Rep s c F f) {p : ι} (hp : p ∉ F) {x y z t : ℕ} (h1 : x < y) (h2 : y < z) (h3 : z < t) (h4 : t < c.n) :
    ∀ i < 5, ∀ j < 5, quint f p x y z t i = quint f p x y z t j → i = j := by
  have hq : ∀ {i}, i < c.n → f i ≠ p := fun hi e => hp (e ▸ R.mem hi)
  have hne : ∀ {i j}, i < c.n → j < c.n → f i = f j → i = j := fun hi hj e => R.inj _ hi _ hj e
  have hxn : x < c.n := by omega
  have hyn : y < c.n := by omega
  have hzn : z < c.n := by omega
  intro i hi j hj e
  interval_cases i <;> interval_cases j <;> first
    | rfl
    | (exfalso
       first
        | exact hq hxn e | exact hq hyn e | exact hq hzn e | exact hq h4 e
        | exact hq hxn e.symm | exact hq hyn e.symm | exact hq hzn e.symm | exact hq h4 e.symm
        | (have := hne hxn hyn e; omega) | (have := hne hxn hzn e; omega) | (have := hne hxn h4 e; omega)
        | (have := hne hyn hxn e; omega) | (have := hne hyn hzn e; omega) | (have := hne hyn h4 e; omega)
        | (have := hne hzn hxn e; omega) | (have := hne hzn hyn e; omega) | (have := hne hzn h4 e; omega)
        | (have := hne h4 hxn e; omega) | (have := hne h4 hyn e; omega) | (have := hne h4 hzn e; omega))

theorem Rep.quad (R : Rep s c F f) (O : Orient s) {p : ι} (hp : p ∉ F) {o : Array ℕ} (S : Seen s c f p fun a => o.getD a 0)
    {x y z t : ℕ} (h1 : x < y) (h2 : y < z) (h3 : z < t) (h4 : t < c.n) : ∃ v, ∀ h : Quad → Bool,
    (((c.quad [x, y, z, t]).any fun q => q.pent o && h q) = true ↔ Pent s {f x, f y, f z, f t, p} ∧ h ⟨x, y, z, t, v⟩ = true) := by
  have hq := R.quint_inj hp h1 h2 h3 h4
  have hP : ∀ {a b e}, a < b → b < e → e < c.n → (c.P a b).testBit e = s (f a) (f b) (f e) := fun {a b e} g g' g'' => by
    rw [R.pos a (by omega) b (by omega) (by omega)]; simp [g'', show e ≠ a by omega, show e ≠ b by omega]
  have hO : ∀ {a b}, a < b → b < c.n → (o.getD a 0).testBit b = s (f a) (f b) p := fun {a b} g g' => by
    rw [S a (by omega)]; simp [g', show b ≠ a by omega]
  set v := bit (c.P x y) z + 2 * bit (c.P x y) t + 4 * bit (c.P x z) t + 8 * bit (c.P y z) t with hv
  set w := bit (o.getD x 0) y + 2 * bit (o.getD x 0) z + 4 * bit (o.getD y 0) z + 8 * bit (o.getD x 0) t +
    16 * bit (o.getD y 0) t + 32 * bit (o.getD z 0) t with hw
  have hm : v + 16 * w = code s (quint f p x y z t) := by
    rw [hv, hw]
    simp only [bit_eq]
    rw [hP h1 h2 (by omega), hP h1 (by omega) h4, hP (show x < z by omega) h3 h4, hP h2 h3 h4, hO h1 (by omega), hO (show x < z by omega) (by omega),
      hO h2 (by omega), hO (show x < t by omega) h4, hO (show y < t by omega) h4, hO h3 h4]
    rfl
  have hb : ∀ m i, bit m i ≤ 1 := fun m i => by rw [bit_eq]; exact toNat_le_one _
  have hv16 : v < 16 := by
    have := hb (c.P x y) z; have := hb (c.P x y) t; have := hb (c.P x z) t; have := hb (c.P y z) t; omega
  have hw64 : w < 64 := by
    have := hb (o.getD x 0) y; have := hb (o.getD x 0) z; have := hb (o.getD y 0) z; have := hb (o.getD x 0) t
    have := hb (o.getD y 0) t; have := hb (o.getD z 0) t; omega
  have hpent : pentTable.getD (v + 16 * w) false = true ↔ Pent s {f x, f y, f z, f t, p} := by
    rw [pentTable_get (by omega), hm]; exact code_pent O hq
  refine ⟨v, fun h => ?_⟩
  simp only [Conf.quad, ← hv]
  by_cases g : quadTable.getD v false = true
  · rw [if_pos g]
    simp only [Option.any_some, Bool.and_eq_true]
    rw [← hpent]; rfl
  · rw [if_neg g]
    simp only [Option.any_none, Bool.false_eq_true, false_iff, not_and]
    intro h'
    exfalso; apply g
    rw [quadTable, tab_get, if_pos hv16, isQuad, List.any_eq_true]
    exact ⟨w, List.mem_range.mpr hw64, hpent.mpr h'⟩

theorem degree_insert {p : ι} (hp : p ∉ F) (q : ι) : degree s (insert p F) q =
    degree s F q + (letI := Classical.decPred fun T => Pent s T ∧ p ∈ T ∧ q ∈ T
      ((insert p F).powersetCard 5).filter fun T => Pent s T ∧ p ∈ T ∧ q ∈ T).card := by
  classical
  unfold degree
  rw [← card_union_of_disjoint]
  · congr 1
    ext T
    simp only [mem_filter, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      by_cases h : p ∈ T
      · exact Or.inr ⟨⟨h1, h2⟩, h3, h, h4⟩
      · exact Or.inl ⟨⟨(subset_insert_iff_of_notMem h).mp h1, h2⟩, h3, h4⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3, _, h4⟩)
      · exact ⟨⟨h1.trans (subset_insert _ _), h2⟩, h3⟩
      · exact ⟨⟨h1, h2⟩, h3, h4⟩
  · rw [disjoint_left]
    intro T h1 h2
    simp only [mem_filter, mem_powersetCard] at h1 h2
    exact hp (h1.1.1 h2.2.2.1)

/-- The quadruples that make a pentagon with the new point, counted by the program. -/
theorem Rep.count (R : Rep s c F f) (O : Orient s) {p : ι} (hp : p ∉ F) {o : Array ℕ} (S : Seen s c f p fun a => o.getD a 0)
    (h : Quad → Bool) (H : Finset ℕ → Prop) (K : Finset ι → Prop)
    (hh : ∀ x y z t v, h ⟨x, y, z, t, v⟩ = true ↔ H {x, y, z, t})
    (hK : ∀ A ⊆ range c.n, H A ↔ K (insert p (A.image f))) :
    (c.quads.filter (Quad.pent o)).countP h = (letI := Classical.decPred fun T => Pent s T ∧ p ∈ T ∧ K T
      ((insert p F).powersetCard 5).filter fun T => Pent s T ∧ p ∈ T ∧ K T).card := by
  classical
  have e1 : (c.quads.filter (Quad.pent o)).countP h =
      (subs 4 (List.range c.n)).countP fun l => decide (Pent s (insert p (l.toFinset.image f)) ∧ H l.toFinset) := by
    rw [Conf.quads, countP_filterMap_filter]
    refine List.countP_congr fun l hl => ?_
    obtain ⟨g1, g2, g3⟩ := mem_subs hl
    match l, g2 with
    | [x, y, z, t], _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at g1 g3
      obtain ⟨v, hv⟩ := R.quad O hp S g1.1.1 g1.2.1.1 g1.2.2.1 g3.2.2.2
      rw [hv h, decide_eq_true_iff, hh]
      have e : insert p (([x, y, z, t] : List ℕ).toFinset.image f) = {f x, f y, f z, f t, p} := by
        ext u; simp only [List.toFinset_cons, List.toFinset_nil, image_insert, image_empty, mem_insert, mem_singleton, notMem_empty]; tauto
      have e' : ([x, y, z, t] : List ℕ).toFinset = {x, y, z, t} := by simp
      rw [e, e']
  rw [e1, countP_subs 4 c.n fun A => Pent s (insert p (A.image f)) ∧ H A]
  have hmem : ∀ A ⊆ range c.n, ∀ i, i ∈ A ↔ i < c.n ∧ f i ∈ insert p (A.image f) := by
    intro A hA i
    constructor
    · intro hi; exact ⟨mem_range.mp (hA hi), mem_insert_of_mem (mem_image_of_mem f hi)⟩
    · rintro ⟨hi, h'⟩
      rw [mem_insert, mem_image] at h'
      rcases h' with h' | ⟨j, hj, h'⟩
      · exact absurd (h' ▸ R.mem hi) hp
      · rwa [← R.inj j (mem_range.mp (hA hj)) i hi h']
  have hpA : ∀ A ⊆ range c.n, p ∉ A.image f := by
    intro A hA h'
    obtain ⟨j, hj, h'⟩ := mem_image.mp h'
    exact hp (h' ▸ R.mem (mem_range.mp (hA hj)))
  have hcA : ∀ A ⊆ range c.n, (A.image f).card = A.card := fun A hA => card_image_of_injOn fun i hi j hj e =>
    R.inj i (mem_range.mp (hA hi)) j (mem_range.mp (hA hj)) e
  refine card_bij (fun A _ => insert p (A.image f)) ?_ ?_ ?_
  · intro A hA
    rw [mem_filter_any, mem_powersetCard] at hA ⊢
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hA
    refine ⟨⟨insert_subset_insert _ ?_, ?_⟩, a3, mem_insert_self _ _, (hK A a1).mp a4⟩
    · rw [← R.img]; exact image_subset_image a1
    · rw [card_insert_of_notMem (hpA A a1), hcA A a1, a2]
  · intro A hA B hB e
    rw [mem_filter_any, mem_powersetCard] at hA hB
    ext i
    rw [hmem A hA.1.1, hmem B hB.1.1]
    rw [e]
  · intro T hT
    rw [mem_filter_any, mem_powersetCard] at hT
    obtain ⟨⟨t1, t2⟩, t3, t4, t5⟩ := hT
    have hA : (range c.n).filter (fun i => f i ∈ T) ⊆ range c.n := filter_subset _ _
    have e : ((range c.n).filter fun i => f i ∈ T).image f = T.erase p := by
      ext u
      simp only [mem_image, mem_filter, mem_range, mem_erase]
      constructor
      · rintro ⟨i, ⟨hi, h1⟩, rfl⟩
        exact ⟨fun e => hp (e ▸ R.mem hi), h1⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi, rfl⟩ := R.ex (mem_of_mem_insert_of_ne (t1 h2) h1)
        exact ⟨i, ⟨hi, h2⟩, rfl⟩
    have e' : insert p (((range c.n).filter fun i => f i ∈ T).image f) = T := by rw [e, insert_erase t4]
    refine ⟨(range c.n).filter fun i => f i ∈ T, ?_, e'⟩
    rw [mem_filter_any, mem_powersetCard]
    refine ⟨⟨hA, ?_⟩, by rw [e']; exact t3, (hK _ hA).mpr (by rw [e']; exact t5)⟩
    rw [← hcA _ hA, e, card_erase_of_mem t4, t2]

/-- Adding a point. -/
theorem Rep.extend (R : Rep s c F f) (O : Orient s) {p : ι} (hp : p ∉ F) {o : Array ℕ} (S : Seen s c f p fun a => o.getD a 0) :
    Rep s (c.extend o (c.quads.filter (Quad.pent o))) (insert p F) fun i => if i = c.n then p else f i := by
  classical
  have hlen : (c.quads.filter (Quad.pent o)).length = degree s (insert p F) p := by
    have := R.count O hp S (fun _ => true) (fun _ => True) (fun _ => True) (by simp) (by simp)
    rw [List.countP_true] at this
    rw [this]
    unfold degree
    congr 1; ext T; simp
  have hhas : ∀ i < c.n, (c.quads.filter (Quad.pent o)).countP (Quad.has i) + degree s F (f i) = degree s (insert p F) (f i) := by
    intro i hi
    rw [degree_insert hp, add_comm]
    congr 1
    refine R.count O hp S (Quad.has i) (fun A => i ∈ A) (fun T => f i ∈ T) ?_ ?_
    · intro x y z t v
      simp only [Quad.has, Bool.or_eq_true, beq_iff_eq, mem_insert, mem_singleton]
      constructor
      · rintro (((h | h) | h) | h) <;> simp [h]
      · rintro (h | h | h | h) <;> simp [h]
    · intro A hA
      constructor
      · intro h; exact mem_insert_of_mem (mem_image_of_mem f h)
      · intro h
        rw [mem_insert, mem_image] at h
        rcases h with h | ⟨j, hj, h⟩
        · exact absurd (h ▸ R.mem hi) hp
        · rwa [← R.inj j (mem_range.mp (hA hj)) i hi h]
  have hq : ∀ {i}, i < c.n → f i ≠ p := fun hi e => hp (e ▸ R.mem hi)
  have hn : (c.extend o (c.quads.filter (Quad.pent o))).n = c.n + 1 := rfl
  have hP : ∀ a < c.n + 1, ∀ b < c.n + 1, (c.extend o (c.quads.filter (Quad.pent o))).P a b =
      if a = b then 0 else if a = c.n then o.getD b 0 else if b = c.n then without (without (2 ^ c.n - 1) (2 ^ a)) (o.getD a 0) else
        c.P a b + bit (o.getD a 0) b * 2 ^ c.n := by
    intro a ha b hb
    unfold Conf.P Conf.extend
    simp only [tab_get, if_pos ha, if_pos hb, beq_iff_eq]
    rfl
  constructor
  · rw [hn]
    intro i hi j hj e
    by_cases h1 : i = c.n <;> by_cases h2 : j = c.n
    · omega
    · simp only [if_pos h1, if_neg h2] at e; exact absurd e.symm (hq (by omega))
    · simp only [if_neg h1, if_pos h2] at e; exact absurd e (hq (by omega))
    · simp only [if_neg h1, if_neg h2] at e; exact R.inj i (by omega) j (by omega) e
  · rw [hn, range_add_one, image_insert, if_pos rfl, ← R.img]
    congr 1
    refine image_congr fun i hi => ?_
    have : i < c.n := by simpa using hi
    simp [show i ≠ c.n by omega]
  · rw [hn]
    intro a ha b hb hab x
    rw [hP a ha b hb, if_neg hab]
    by_cases h1 : a = c.n
    · subst h1
      have hb' : b < c.n := by omega
      rw [if_pos rfl, S b hb', if_pos rfl, if_neg (by omega)]
      by_cases hx : x < c.n
      · rw [if_neg (by omega), O.rot p (f b) (f x)]
        by_cases hxb : x = b <;> simp [hx, hxb, show x < c.n + 1 by omega, show x ≠ c.n by omega]
        all_goals (intro h; omega)
      · by_cases h : x = c.n <;> simp [hx, h]
        all_goals (intro h; omega)
    · rw [if_neg h1]
      have ha' : a < c.n := by omega
      by_cases h2 : b = c.n
      · subst h2
        rw [if_pos rfl, testBit_without, testBit_without, testBit_all, testBit_pow, S a ha', if_neg h1, if_pos rfl]
        by_cases hx : x < c.n
        · by_cases hxa : x = a
          · subst hxa; simp
          · have e : s (f a) p (f x) = !s (f a) (f x) p := by
              rw [← O.swap (f a) (f x) p (R.ne ha' hx (Ne.symm hxa)) (hq ha') (hq hx)]
              exact O.rot _ _ _
            rw [if_neg (by omega), e]
            simp [hx, hxa, Ne.symm hxa, show x < c.n + 1 by omega, show x ≠ c.n by omega]
        · by_cases h : x = c.n
          · simp [h]
          · simp [hx, show ¬ x < c.n + 1 by omega]
      · have hb' : b < c.n := by omega
        rw [if_neg h2, if_neg h1, if_neg h2, bit_eq, testBit_top (R.lt ha' hb' hab), S a ha', R.pos a ha' b hb' hab]
        by_cases h : x = c.n
        · subst h; simp [hb', Ne.symm hab, Ne.symm h1, Ne.symm h2]
        · simp only [if_neg h]
          by_cases hx : x < c.n
          · simp [hx, show x < c.n + 1 by omega]
          · simp [hx, show ¬ x < c.n + 1 by omega]
  · rw [hn]
    intro i hi
    have e : (c.extend o (c.quads.filter (Quad.pent o))).deg.getD i 0 = if i = c.n then (c.quads.filter (Quad.pent o)).length else
        c.deg.getD i 0 + (c.quads.filter (Quad.pent o)).countP (Quad.has i) := by
      unfold Conf.extend
      simp only [tab_get, if_pos hi, beq_iff_eq]
    rw [e]
    by_cases h : i = c.n
    · rw [if_pos h, if_pos h, hlen]
    · rw [if_neg h, if_neg h, R.deg i (by omega), add_comm]; exact hhas i (by omega)
  · rw [total_insert hp, ← hlen, ← R.tot]; rfl

/-! ### The point to remove -/

theorem sumTo_eq (g : ℕ → ℕ) : ∀ n, sumTo g n = ∑ i ∈ range n, g i
  | 0 => rfl
  | n + 1 => by rw [sumTo, sumTo_eq g n, sum_range_succ]

theorem toUInt64_toNat {a : ℕ} (h : a < 2 ^ 64) : a.toUInt64.toNat = a := by
  change (UInt64.ofNat a).toNat = a
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem Rep.left (R : Rep s c F f) (hn : c.n ≤ 64) {i q : ℕ} (hi : i < c.n) (hq : q < c.n) (h : i ≠ q) :
    (pop (c.P i q).toUInt64).toNat = left s F (f i) (f q) := by
  have hlt : c.P i q < 2 ^ 64 := lt_of_lt_of_le (R.lt hi hq h) (Nat.pow_le_pow_right (by norm_num) hn)
  rw [pop_card, toUInt64_toNat hlt, ConvexPentagons.left]
  have e : (F.filter fun x => x ≠ f i ∧ x ≠ f q ∧ s (f i) (f q) x = true) = ((range 64).filter fun j => (c.P i q).testBit j = true).image f := by
    ext x
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨j, hj, rfl⟩ := R.ex h1
      refine ⟨j, ⟨by omega, ?_⟩, rfl⟩
      rw [R.pos i hi q hq h, h4]
      simp only [Bool.and_true, decide_eq_true_eq]
      exact ⟨hj, fun e => h2 (by rw [e]), fun e => h3 (by rw [e])⟩
    · rintro ⟨j, ⟨_, h2⟩, rfl⟩
      rw [R.pos i hi q hq h] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨R.mem h2.1.1, R.ne h2.1.1 hi h2.1.2.1, R.ne h2.1.1 hq h2.1.2.2, h2.2⟩
  rw [e, card_image_of_injOn]
  intro a ha b hb e
  simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
  rw [R.pos i hi q hq h] at ha hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
  exact R.inj a ha.2.1.1 b hb.2.1.1 e

theorem Rep.tie (R : Rep s c F f) (hn : c.n ≤ 64) {i : ℕ} (hi : i < c.n) : c.tie i = tie s F (f i) := by
  rw [Conf.tie, sumTo_eq, ConvexPentagons.tie, ← R.img, sum_image (fun a ha b hb e => R.inj a (by simpa using ha) b (by simpa using hb) e), R.img]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  by_cases h : q = i
  · simp [h]
  · simp only [beq_iff_eq, if_neg h, if_neg (R.ne hq hi h)]
    rw [R.left hn hi hq (Ne.symm h), R.deg q hq, R.card, sq]

theorem Rep.last (R : Rep s c F f) (hn : c.n ≤ 64) (h0 : 0 < c.n) : c.last = true ↔ Top s F (f (c.n - 1)) := by
  have hp : c.n - 1 < c.n := by omega
  simp only [Conf.last, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h q hq
    obtain ⟨i, hi, rfl⟩ := R.ex hq
    have := h i hi
    rwa [R.deg i hi, R.deg _ hp, R.tie hn hi, R.tie hn hp] at this
  · intro h i hi
    rw [R.deg i hi, R.deg _ hp, R.tie hn hi, R.tie hn hp]
    exact h _ (R.mem hi)

end ConvexPentagons
