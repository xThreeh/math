namespace Erdos677

/-!
Self-contained pure Lean 4 library for primality, Euler's criterion,
Gauss's Lemma, Eisenstein's Lemma, the Legendre symbol, the Jacobi symbol,
and Quadratic Reciprocity. Zero Mathlib dependencies.
-/

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

instance instDecidableIsPrime (p : Nat) : Decidable (IsPrime p) := by
  unfold IsPrime
  by_cases hp : p = 0
  · subst hp
    exact isFalse (fun ⟨h2, _⟩ => by omega)
  · exact decidable_of_iff
      (2 ≤ p ∧ ∀ d ∈ List.range (p + 1), d ∣ p → d = 1 ∨ d = p)
      ⟨fun ⟨h2, h⟩ => ⟨h2, fun d hd => h d (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd))) hd⟩,
       fun ⟨h2, h⟩ => ⟨h2, fun d _ hd => h d hd⟩⟩

/-- Smallest divisor `≥ d` of `n` (fuel-based). -/
def minFacAux (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | r + 1 =>
    if n % d = 0 then d else minFacAux n (d + 1) r

def minFac (n : Nat) : Nat :=
  if n ≤ 1 then n else minFacAux n 2 n

theorem minFacAux_dvd (n d fuel : Nat) (hge : d ≤ n) (hpos : 1 ≤ d) :
    minFacAux n d fuel ∣ n := by
  induction fuel generalizing d with
  | zero => exact Nat.dvd_refl n
  | succ r ih =>
    unfold minFacAux
    by_cases hd : n % d = 0
    · simp [hd]
      exact Nat.dvd_of_mod_eq_zero hd
    · simp [hd]
      by_cases hlt : d + 1 ≤ n
      · exact ih (d + 1) hlt (by omega)
      · have heq : d = n := by omega
        subst heq
        simp [Nat.mod_self] at hd

theorem minFacAux_ge (n d fuel : Nat) (hge : d ≤ n) :
    d ≤ minFacAux n d fuel := by
  induction fuel generalizing d with
  | zero => exact hge
  | succ r ih =>
    unfold minFacAux
    by_cases hd : n % d = 0
    · simp [hd]
    · simp [hd]
      by_cases hlt : d + 1 ≤ n
      · exact Nat.le_trans (by omega) (ih (d + 1) hlt)
      · have heq : d = n := by omega
        subst heq
        simp [Nat.mod_self] at hd

theorem minFacAux_min (n d fuel : Nat) (hge : d ≤ n) (hpos : 1 ≤ d)
    (hno : ∀ k : Nat, 2 ≤ k → k < d → ¬ k ∣ n)
    (hreach : n ≤ d + fuel) :
    ∀ k : Nat, 2 ≤ k → k < minFacAux n d fuel → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    have heq : d = n := by omega
    subst heq
    exact hno
  | succ r ih =>
    unfold minFacAux
    by_cases hd : n % d = 0
    · simp [hd]; exact hno
    · simp [hd]
      have hnd : ¬ d ∣ n := fun h => hd (Nat.mod_eq_zero_of_dvd h)
      have hlt : d + 1 ≤ n := by
        by_cases h1 : d = n
        · subst h1; simp [Nat.mod_self] at hd
        · omega
      apply ih (d + 1) hlt (by omega)
      · intro k hk2 hklt
        by_cases hkd : k = d
        · subst hkd; exact hnd
        · exact hno k hk2 (by omega)
      · omega

theorem minFac_dvd (n : Nat) : minFac n ∣ n := by
  unfold minFac
  by_cases h : n ≤ 1
  · simp [h]
  · simp [h]
    exact minFacAux_dvd n 2 n (by omega) (by omega)

theorem minFac_ge_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ minFac n := by
  unfold minFac
  have h : ¬ n ≤ 1 := by omega
  simp [h]
  exact minFacAux_ge n 2 n hn

theorem minFac_le {n : Nat} (hn : 1 ≤ n) : minFac n ≤ n := by
  exact Nat.le_of_dvd hn (minFac_dvd n)

theorem minFac_prime {n : Nat} (hn : 2 ≤ n) : IsPrime (minFac n) := by
  have hge : 2 ≤ minFac n := minFac_ge_two hn
  refine ⟨hge, fun d hd => ?_⟩
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h0 : d = 0
    · subst h0
      have : minFac n = 0 := by rcases hd with ⟨k, hk⟩; simp at hk; exact hk
      omega
    · have hd2 : 2 ≤ d := by omega
      have hle : d ≤ minFac n := Nat.le_of_dvd (by omega) hd
      by_cases heq : d = minFac n
      · exact Or.inr heq
      · exfalso
        have hlt : d < minFac n := by omega
        have hdvd_n : d ∣ n := Nat.dvd_trans hd (minFac_dvd n)
        have hno : ∀ k : Nat, 2 ≤ k → k < minFac n → ¬ k ∣ n := by
          unfold minFac
          have hns : ¬ n ≤ 1 := by omega
          simp [hns]
          exact minFacAux_min n 2 n hn (by omega) (fun _ h2 hl => by omega) (by omega)
        exact hno d hd2 hlt hdvd_n

theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by
  have := hp.1; omega

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem IsPrime.dvd_of_gcd_ne_one {p a : Nat} (hp : IsPrime p) (h : Nat.gcd p a ≠ 1) : p ∣ a := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | heq
  · exact absurd h1 h
  · rw [← heq]; exact Nat.gcd_dvd_right p a

theorem IsPrime.gcd_eq_one_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
  · exact h1
  · exfalso; apply h; rw [← heq]; exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := hp.gcd_eq_one_of_not_dvd ha
    have hcop' : Nat.Coprime p a := hcop
    exact hcop'.dvd_of_dvd_mul_left h

theorem int_dvd_of_natAbs_dvd {p : Nat} {x : Int} (h : p ∣ x.natAbs) : (p : Int) ∣ x := by
  have h1 : (p : Int) ∣ (x.natAbs : Int) := Int.natCast_dvd_natCast.mpr h
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx]; exact h1
  · rw [hx]; exact Int.dvd_neg.mpr h1

theorem int_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (c * a) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_assoc]
  rw [← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d]
  rw [← Int.mul_assoc a c (b * d), Int.mul_comm a c, Int.mul_assoc c a (b * d)]

theorem int_mul4_mid (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d]

theorem IsPrime.dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrime p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hab : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  rcases hp.dvd_mul hab with ha | hb
  · left; exact int_dvd_of_natAbs_dvd ha
  · right; exact int_dvd_of_natAbs_dvd hb

theorem dvd_of_prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    have := hp.1
    omega
  | succ r ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem dvd_sub_of_mod_eq_int {m : Int} {a b : Int} (h : a % m = b % m) : m ∣ a - b := by
  have : (a - b) % m = 0 := by
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  exact Int.dvd_of_emod_eq_zero this

theorem mod_eq_of_dvd_sub_int {m : Int} {a b : Int} (h : m ∣ a - b) : a % m = b % m := by
  have hsub : (a - b) % m = 0 := Int.emod_eq_zero_of_dvd h
  have : a = b + (a - b) := by omega
  rw [this, Int.add_emod, hsub, Int.add_zero, Int.emod_emod]

/-! ### List helpers for Gauss's Lemma and Eisenstein's Lemma -/

theorem nodup_map_of_injOn {α β : Type} [DecidableEq β]
    {l : List α} {f : α → β}
    (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have heq : y = a := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
    subst heq
    exact hnd.1 hy

theorem subset_of_nodup_same_len {α : Type} [DecidableEq α]
    {l1 l2 : List α}
    (hnd1 : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2)
    (hlen : l1.length = l2.length) :
    ∀ x ∈ l2, x ∈ l1 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => intro x hx; cases hx
    | cons _ _ => simp at hlen
  | cons a t ih =>
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd1.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_t : t.length = (l2.erase a).length := by
      have her := List.length_erase_of_mem ha2
      simp at hlen
      omega
    have hrev := ih hnd1.2 hsub_t hlen_t
    intro x hx
    by_cases hxa : x = a
    · subst hxa; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (hrev x ((List.mem_erase_of_ne hxa).mpr hx))

theorem perm_of_nodup_same_len {α : Type} [DecidableEq α]
    {l1 l2 : List α}
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2)
    (hlen : l1.length = l2.length) :
    l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons a t ih =>
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hperm_l2 : l2.Perm (a :: l2.erase a) := List.perm_cons_erase ha2
    have hnd_er : (l2.erase a).Nodup := hnd2.erase a
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd1.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_t : t.length = (l2.erase a).length := by
      have her := List.length_erase_of_mem ha2
      simp at hlen
      omega
    exact (List.Perm.cons a (ih hnd1.2 hnd_er hsub_t hlen_t)).trans hperm_l2.symm

theorem list_prod_perm_int {l1 l2 : List Int} (hp : l1.Perm l2) : l1.prod = l2.prod := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l =>
    simp only [List.prod_cons]
    rw [← Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_sum_perm_int {l1 l2 : List Int} (hp : l1.Perm l2) : l1.sum = l2.sum := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_prod_perm_nat {l1 l2 : List Nat} (hp : l1.Perm l2) : l1.prod = l2.prod := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l =>
    simp only [List.prod_cons]
    rw [← Nat.mul_assoc, Nat.mul_comm b a, Nat.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_prod_map_mul_int (l : List Nat) (f g : Nat → Int) :
    (l.map (fun k => f k * g k)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [← Int.mul_assoc (g a), Int.mul_comm (g a), Int.mul_assoc]

theorem list_prod_map_const_int (l : List Nat) (c : Int) :
    (l.map (fun _ => c)).prod = c ^ l.length := by
  induction l with
  | nil => simp
  | cons _ t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Int.pow_succ]
    rw [Int.mul_comm]

theorem list_prod_map_congr_mod {l : List Nat} {m : Int} {f g : Nat → Int}
    (h : ∀ x ∈ l, f x % m = g x % m) :
    (l.map f).prod % m = (l.map g).prod % m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Int.mul_emod, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx)), ← Int.mul_emod]

theorem list_sum_map_add_int (l : List Nat) (f g : Nat → Int) :
    (l.map (fun k => f k + g k)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem list_sum_map_mul_const_int (l : List Nat) (c : Int) (f : Nat → Int) :
    (l.map (fun k => c * f k)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Int.mul_add]

theorem list_sum_map_sub_int (l : List Nat) (f g : Nat → Int) :
    (l.map (fun k => f k - g k)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem range'_nodup (start len : Nat) : (List.range' start len).Nodup := by
  induction len generalizing start with
  | zero => simp
  | succ r ih =>
    rw [List.range'_succ, List.nodup_cons]
    refine ⟨?_, ih (start + 1)⟩
    intro hmem
    have := List.mem_range'.mp hmem
    omega

theorem mem_range'_one {k n : Nat} : k ∈ List.range' 1 n ↔ 1 ≤ k ∧ k ≤ n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩

theorem not_dvd_list_prod_nat {p : Nat} (hp : IsPrime p) {l : List Nat}
    (h : ∀ x ∈ l, ¬ p ∣ x) : ¬ p ∣ l.prod := by
  induction l with
  | nil =>
    simp; have := hp.1; omega
  | cons a t ih =>
    simp only [List.prod_cons]
    intro hd
    rcases hp.dvd_mul hd with ha | ht
    · exact h a (List.mem_cons_self ..) ha
    · exact ih (fun x hx => h x (List.mem_cons_of_mem a hx)) ht

/-! ### Fermat's Little Theorem and Euler's Criterion -/

theorem fermat_little {p a : Nat} (hp : IsPrime p) (ha : ¬ p ∣ a) :
    (a ^ (p - 1)) % p = 1 := by
  let l := List.range' 1 (p - 1)
  have hnd : l.Nodup := range'_nodup 1 (p - 1)
  let f : Nat → Nat := fun k => (a * k) % p
  have hf_mem : ∀ k ∈ l, f k ∈ l := by
    intro k hk
    have ⟨hk1, hk2⟩ := mem_range'_one.mp hk
    apply mem_range'_one.mpr
    have hpos : 0 < (a * k) % p := by
      by_cases h0 : (a * k) % p = 0
      · exfalso
        have hd : p ∣ a * k := Nat.dvd_of_mod_eq_zero h0
        rcases hp.dvd_mul hd with hda | hdk
        · exact ha hda
        · have := Nat.le_of_dvd (by omega) hdk; omega
      · omega
    have hlt : (a * k) % p < p := Nat.mod_lt _ hp.pos
    exact ⟨hpos, Nat.le_sub_one_of_lt hlt⟩
  have hf_inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
    intro x hx y hy hxy
    have ⟨hx1, hx2⟩ := mem_range'_one.mp hx
    have ⟨hy1, hy2⟩ := mem_range'_one.mp hy
    have hd : (p : Int) ∣ (a : Int) * ((x : Int) - (y : Int)) := by
      have h1 : ((a * x : Nat) : Int) % (p : Int) = ((a * y : Nat) : Int) % (p : Int) := by
        exact_mod_cast hxy
      have h2 := dvd_sub_of_mod_eq_int h1
      have : ((a * x : Nat) : Int) - ((a * y : Nat) : Int) = (a : Int) * ((x : Int) - (y : Int)) := by
        push_cast; rw [Int.mul_sub]
      rw [← this]; exact h2
    rcases hp.dvd_mul_int hd with hda | hdiff
    · exfalso; exact ha (Int.natCast_dvd_natCast.mp hda)
    · have : (p : Int) ∣ ((x : Int) - (y : Int)) := hdiff
      have hnat : p ∣ ((x : Int) - (y : Int)).natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr this)
      by_cases hxy' : x = y
      · exact hxy'
      · exfalso
        have hpos' : 0 < ((x : Int) - (y : Int)).natAbs := by omega
        have hle := Nat.le_of_dvd hpos' hnat
        omega
  have hnd_map : (l.map f).Nodup := nodup_map_of_injOn hnd hf_inj
  have hf_sub : ∀ x ∈ l.map f, x ∈ l := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact hf_mem k hk
  have hperm : (l.map f).Perm l := perm_of_nodup_same_len hnd_map hnd hf_sub (by simp)
  have hprod_eq : (l.map (fun k : Nat => (a : Int) * (k : Int))).prod % (p : Int) =
      (l.map (fun k : Nat => (k : Int))).prod % (p : Int) := by
    have h1 : (l.map (fun k : Nat => (a : Int) * (k : Int))).prod % (p : Int) =
        (l.map (fun k : Nat => ((f k : Nat) : Int))).prod % (p : Int) := by
      apply list_prod_map_congr_mod
      intro k _
      simp only [f]
      rw [Int.natCast_emod, Int.natCast_mul, Int.emod_emod]
    have h2 : (l.map (fun k : Nat => ((f k : Nat) : Int))).prod =
        (l.map (fun k : Nat => (k : Int))).prod := by
      have hp' : ((l.map f).map (fun k : Nat => (k : Int))).Perm (l.map (fun k : Nat => (k : Int))) :=
        hperm.map _
      rw [List.map_map] at hp'
      exact list_prod_perm_int hp'
    rw [h1, h2]
  have hsplit : (l.map (fun k : Nat => (a : Int) * (k : Int))).prod =
      (a : Int) ^ (p - 1) * (l.map (fun k : Nat => (k : Int))).prod := by
    rw [list_prod_map_mul_int, list_prod_map_const_int]
    simp [l]
  rw [hsplit] at hprod_eq
  have hdvd : (p : Int) ∣ ((a : Int) ^ (p - 1) - 1) * (l.map (fun k : Nat => (k : Int))).prod := by
    have hsub := dvd_sub_of_mod_eq_int hprod_eq
    have : (a : Int) ^ (p - 1) * (l.map (fun k : Nat => (k : Int))).prod -
        (l.map (fun k : Nat => (k : Int))).prod =
        ((a : Int) ^ (p - 1) - 1) * (l.map (fun k : Nat => (k : Int))).prod := by
      rw [Int.sub_mul, Int.one_mul]
    rw [← this]; exact hsub
  have hprod_cast : ∀ xs : List Nat, (xs.map (fun k : Nat => (k : Int))).prod = (xs.prod : Int) := by
    intro xs
    induction xs with
    | nil => simp
    | cons b t ih => simp [ih]
  have hndvd_prod : ¬ (p : Int) ∣ (l.map (fun k : Nat => (k : Int))).prod := by
    rw [hprod_cast l]
    intro h
    have hnat : p ∣ l.prod := Int.natCast_dvd_natCast.mp h
    apply not_dvd_list_prod_nat hp (l := l) _ hnat
    intro x hx hdx
    have ⟨hx1, hx2⟩ := mem_range'_one.mp hx
    have := Nat.le_of_dvd (by omega) hdx
    omega
  rcases hp.dvd_mul_int hdvd with hpow | hbad
  · have hmod := mod_eq_of_dvd_sub_int hpow
    have h1 : ((a ^ (p - 1) : Nat) : Int) % (p : Int) = 1 % (p : Int) := by
      simpa [Int.natCast_pow] using hmod
    have hp2 : 2 ≤ p := hp.1
    have hmod_nat : (a ^ (p - 1)) % p = 1 % p := by exact_mod_cast h1
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod_nat
    exact hmod_nat
  · exact absurd hbad hndvd_prod

/-! ### Legendre Symbol -/

def legendre (a : Int) (p : Nat) : Int :=
  if p ≤ 1 then 0
  else
    let r := (a % (p : Int)).toNat
    if r = 0 then 0
    else if (r ^ ((p - 1) / 2)) % p = 1 then 1
    else -1

theorem legendre_mod (a : Int) (p : Nat) : legendre (a % (p : Int)) p = legendre a p := by
  unfold legendre
  simp

theorem legendre_congr {a b : Int} {p : Nat} (h : a % (p : Int) = b % (p : Int)) :
    legendre a p = legendre b p := by
  rw [← legendre_mod a p, ← legendre_mod b p, h]

theorem legendre_val_cases (a : Int) (p : Nat) :
    legendre a p = 0 ∨ legendre a p = 1 ∨ legendre a p = -1 := by
  unfold legendre
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

theorem euler_criterion_pm1 {p a : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (ha : ¬ p ∣ a) :
    (a ^ ((p - 1) / 2)) % p = 1 ∨ (a ^ ((p - 1) / 2)) % p = p - 1 := by
  let x := (a ^ ((p - 1) / 2)) % p
  have hsq : (x * x) % p = 1 := by
    have h1 : (x * x) % p = ((a ^ ((p - 1) / 2)) * (a ^ ((p - 1) / 2))) % p := by
      simp [x, Nat.mul_mod]
    rw [h1, ← Nat.pow_add]
    have hexp : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by omega
    rw [hexp]
    exact fermat_little hp ha
  have hd : (p : Int) ∣ ((x : Int) - 1) * ((x : Int) + 1) := by
    have : ((x : Int) - 1) * ((x : Int) + 1) = (x : Int) * (x : Int) - 1 := by
      rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.mul_one, Int.one_mul, Int.one_mul]; omega
    rw [this]
    apply dvd_sub_of_mod_eq_int
    have h1 : ((x * x : Nat) : Int) % (p : Int) = (1 : Int) % (p : Int) := by
      have : (x * x) % p = 1 % p := by rw [hsq, Nat.mod_eq_of_lt (by have := hp.1; omega)]
      exact_mod_cast this
    simpa [Int.natCast_mul] using h1
  have hxlt : x < p := Nat.mod_lt _ hp.pos
  rcases hp.dvd_mul_int hd with h1 | h2
  · left
    have hm := mod_eq_of_dvd_sub_int h1
    have hxmod : x % p = 1 % p := by exact_mod_cast hm
    rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt (by have := hp.1; omega)] at hxmod
    exact hxmod
  · right
    have h2' : (p : Int) ∣ (x : Int) - (-(1 : Int)) := by
      simpa [Int.sub_neg] using h2
    have hm := mod_eq_of_dvd_sub_int h2'
    have hxmod : ((x + 1 : Nat) : Int) % (p : Int) = 0 := by
      have : (x : Int) + 1 = (x : Int) - (-(1 : Int)) := by omega
      push_cast; rw [this]
      exact Int.emod_eq_zero_of_dvd h2
    have hxmod_nat : (x + 1) % p = 0 := by exact_mod_cast hxmod
    have hd_nat : p ∣ (x + 1) := Nat.dvd_of_mod_eq_zero hxmod_nat
    have hle : p ≤ x + 1 := Nat.le_of_dvd (by omega) hd_nat
    omega

theorem legendre_mod_eq_pow {a : Int} {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) :
    legendre a p % (p : Int) = (a ^ ((p - 1) / 2)) % (p : Int) := by
  have hp2 : 2 ≤ p := hp.1
  have hp3 : 3 ≤ p := by omega
  have hr_nonneg : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hr_lt : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a (by omega)
  let r := (a % (p : Int)).toNat
  have hr_cast : (r : Int) = a % (p : Int) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt_nat : r < p := by omega
  have hpow_congr : (a ^ ((p - 1) / 2)) % (p : Int) = ((r ^ ((p - 1) / 2) : Nat) : Int) % (p : Int) := by
    have : ∀ k : Nat, (a ^ k) % (p : Int) = ((r ^ k : Nat) : Int) % (p : Int) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Int.pow_succ, Int.mul_emod, ih, ← hr_cast]
        rw [show ((r ^ m : Nat) : Int) % (p : Int) * (r : Int) % (p : Int) =
          (((r ^ m : Nat) : Int) * (r : Int)) % (p : Int) by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]]
        rw [Nat.pow_succ, Int.natCast_mul]
    exact this ((p - 1) / 2)
  rw [hpow_congr]
  unfold legendre
  have hnp : ¬ p ≤ 1 := by omega
  simp only [hnp, ite_false]
  change (if r = 0 then (0 : Int) else if (r ^ ((p - 1) / 2)) % p = 1 then 1 else -1) % (p : Int) =
    ((r ^ ((p - 1) / 2) : Nat) : Int) % (p : Int)
  by_cases hr0 : r = 0
  · simp [hr0]
    have hpos_e : (p - 1) / 2 ≠ 0 := by omega
    rw [show (0 : Int) ^ ((p - 1) / 2) = 0 from Int.zero_pow hpos_e, Int.zero_emod]
  · simp only [hr0, ite_false]
    have hndvd : ¬ p ∣ r := fun h => by
      have := Nat.le_of_dvd (by omega) h; omega
    rcases euler_criterion_pm1 hp hpodd hndvd with h1 | hneg
    · simp only [h1, ite_true]
      have : ((r ^ ((p - 1) / 2) : Nat) : Int) % (p : Int) = ((r ^ ((p - 1) / 2) % p : Nat) : Int) := by
        rw [Int.natCast_emod]
      rw [this, h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · have hne : (r ^ ((p - 1) / 2)) % p ≠ 1 := by omega
      simp only [hne, ite_false]
      have : ((r ^ ((p - 1) / 2) : Nat) : Int) % (p : Int) = ((r ^ ((p - 1) / 2) % p : Nat) : Int) := by
        rw [Int.natCast_emod]
      rw [this, hneg]
      have hsub : (p : Int) ∣ (-1 : Int) - ((p - 1 : Nat) : Int) := ⟨-1, by omega⟩
      have hm := mod_eq_of_dvd_sub_int hsub
      rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ ((p - 1 : Nat) : Int)) (by omega : ((p - 1 : Nat) : Int) < (p : Int))] at hm
      exact hm

theorem pm1_eq_of_mod_eq {x y : Int} {p : Nat} (hp : 3 ≤ p)
    (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1)
    (hmod : x % (p : Int) = y % (p : Int)) : x = y := by
  have hpZ : (3 : Int) ≤ (p : Int) := by omega
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | rfl | (
    have hd := dvd_sub_of_mod_eq_int hmod
    rcases hd with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; omega
    · by_cases hkpos : 0 < k
      · have : (p : Int) ≤ (p : Int) * k := by
          calc (p : Int) = (p : Int) * 1 := (Int.mul_one _).symm
            _ ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have : (p : Int) * k ≤ -(p : Int) := by
          calc (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            _ = -(p : Int) := by omega
        omega
  )

theorem legendre_mul {a b : Int} {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) :
    legendre (a * b) p = legendre a p * legendre b p := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  apply pm1_eq_of_mod_eq hp3 (legendre_val_cases (a * b) p)
  · rcases legendre_val_cases a p with h | h | h <;>
    rcases legendre_val_cases b p with h' | h' | h' <;>
    simp [h, h']
  · rw [legendre_mod_eq_pow hp hpodd, Int.mul_emod,
        legendre_mod_eq_pow hp hpodd, legendre_mod_eq_pow hp hpodd, ← Int.mul_emod]
    have : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k := fun k => by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
        rw [Int.mul_assoc, Int.mul_assoc]
        congr 1
        rw [← Int.mul_assoc (b ^ m), Int.mul_comm (b ^ m), Int.mul_assoc]
    rw [this]

theorem legendre_eq_zero_iff {a : Int} {p : Nat} (hp : IsPrime p) :
    legendre a p = 0 ↔ (p : Int) ∣ a := by
  have hp2 : 2 ≤ p := hp.1
  have hr_nn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  unfold legendre
  have hnp : ¬ p ≤ 1 := by omega
  simp only [hnp, ite_false]
  by_cases h0 : (a % (p : Int)).toNat = 0
  · simp [h0]
    exact Int.dvd_of_emod_eq_zero (by omega)
  · simp only [h0, ite_false]
    constructor
    · intro hc; split at hc <;> omega
    · intro hd
      exfalso
      have : a % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hd
      omega

theorem legendre_one {p : Nat} (hp : IsPrime p) : legendre 1 p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  unfold legendre
  have hnp : ¬ p ≤ 1 := by omega
  simp only [hnp, ite_false]
  have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  simp [h1, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem legendre_neg_one {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) :
    legendre (-1) p = if p % 4 = 1 then 1 else -1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hmod : legendre (-1) p % (p : Int) = (if p % 4 = 1 then (1 : Int) else -1) % (p : Int) := by
    rw [legendre_mod_eq_pow hp hpodd]
    have heven : ∀ k : Nat, (-1 : Int) ^ k = if k % 2 = 0 then 1 else -1 := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Int.pow_succ, ih]
        by_cases hm : m % 2 = 0
        · have : (m + 1) % 2 ≠ 0 := by omega
          simp [hm, this]
        · have : (m + 1) % 2 = 0 := by omega
          simp [hm, this]
    rw [heven]
    by_cases h4 : p % 4 = 1
    · have : ((p - 1) / 2) % 2 = 0 := by omega
      simp [h4, this]
    · have : ((p - 1) / 2) % 2 ≠ 0 := by omega
      simp [h4, this]
  apply pm1_eq_of_mod_eq hp3 (legendre_val_cases (-1) p)
  · split <;> simp
  · exact hmod

theorem legendre_sq_ne_neg_one {y : Int} {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) :
    legendre (y * y) p ≠ -1 := by
  rw [legendre_mul hp hpodd]
  rcases legendre_val_cases y p with h | h | h <;> simp [h]

/-! ### Gauss's Lemma, Second Supplementary Law, Eisenstein's Lemma, Quadratic Reciprocity -/

def gaussCount (a p : Nat) : Nat :=
  ((List.range' 1 ((p - 1) / 2)).filter (fun k => decide (p / 2 < (k * a) % p))).length

theorem gauss_lemma {p a : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (ha : ¬ p ∣ a) :
    legendre (a : Int) p = if gaussCount a p % 2 = 0 then 1 else -1 := by
  let h := (p - 1) / 2
  let l := List.range' 1 h
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hh_eq : h = p / 2 := by omega
  let r : Nat → Nat := fun k => (k * a) % p
  let s : Nat → Nat := fun k => if r k ≤ h then r k else p - r k
  let sg : Nat → Int := fun k => if r k ≤ h then 1 else -1
  have hr_bounds : ∀ k ∈ l, 1 ≤ r k ∧ r k ≤ p - 1 := by
    intro k hk
    have ⟨hk1, hk2⟩ := mem_range'_one.mp hk
    have hlt : r k < p := Nat.mod_lt _ hp.pos
    have hpos : 0 < r k := by
      by_cases h0 : r k = 0
      · exfalso
        have hd : p ∣ k * a := Nat.dvd_of_mod_eq_zero h0
        rcases hp.dvd_mul hd with hdk | hda
        · have := Nat.le_of_dvd (by omega) hdk; omega
        · exact ha hda
      · omega
    exact ⟨hpos, by omega⟩
  have hs_mem : ∀ k ∈ l, s k ∈ l := by
    intro k hk
    have ⟨hr1, hr2⟩ := hr_bounds k hk
    apply mem_range'_one.mpr
    dsimp [s]
    split <;> omega
  have hs_inj : ∀ x ∈ l, ∀ y ∈ l, s x = s y → x = y := by
    intro x hx y hy hxy
    have ⟨hx1, hx2⟩ := mem_range'_one.mp hx
    have ⟨hy1, hy2⟩ := mem_range'_one.mp hy
    have ⟨hrx1, hrx2⟩ := hr_bounds x hx
    have ⟨hry1, hry2⟩ := hr_bounds y hy
    dsimp [s] at hxy
    split at hxy <;> split at hxy
    · -- r x = r y
      have hd : (p : Int) ∣ (((x : Int) - (y : Int)) * (a : Int)) := by
        have h1 : ((x * a : Nat) : Int) % (p : Int) = ((y * a : Nat) : Int) % (p : Int) := by
          exact_mod_cast hxy
        have h2 := dvd_sub_of_mod_eq_int h1
        have : ((x * a : Nat) : Int) - ((y * a : Nat) : Int) = ((x : Int) - (y : Int)) * (a : Int) := by
          push_cast; rw [Int.sub_mul]
        rw [← this]; exact h2
      rcases hp.dvd_mul_int hd with hdiff | hda
      · by_cases heq : x = y
        · exact heq
        · exfalso
          have hnat : p ∣ ((x : Int) - (y : Int)).natAbs :=
            Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiff)
          have hle := Nat.le_of_dvd (by omega) hnat
          omega
      · exfalso; exact ha (Int.natCast_dvd_natCast.mp hda)
    · -- r x = p - r y => r x + r y = p
      have hsum : (x * a + y * a) % p = 0 := by
        rw [Nat.add_mod]
        have hrsum : x * a % p + y * a % p = p := by dsimp [r] at *; omega
        rw [hrsum, Nat.mod_self]
      have hd : p ∣ (x + y) * a := by
        rw [Nat.add_mul]; exact Nat.dvd_of_mod_eq_zero hsum
      rcases hp.dvd_mul hd with hxy_d | hda
      · exfalso; have := Nat.le_of_dvd (by omega) hxy_d; omega
      · exfalso; exact ha hda
    · -- p - r x = r y => r x + r y = p
      have hsum : (x * a + y * a) % p = 0 := by
        rw [Nat.add_mod]
        have hrsum : x * a % p + y * a % p = p := by dsimp [r] at *; omega
        rw [hrsum, Nat.mod_self]
      have hd : p ∣ (x + y) * a := by
        rw [Nat.add_mul]; exact Nat.dvd_of_mod_eq_zero hsum
      rcases hp.dvd_mul hd with hxy_d | hda
      · exfalso; have := Nat.le_of_dvd (by omega) hxy_d; omega
      · exfalso; exact ha hda
    · -- p - r x = p - r y => r x = r y
      have heq_r : r x = r y := by omega
      have hd : (p : Int) ∣ (((x : Int) - (y : Int)) * (a : Int)) := by
        have h1 : ((x * a : Nat) : Int) % (p : Int) = ((y * a : Nat) : Int) % (p : Int) := by
          exact_mod_cast heq_r
        have h2 := dvd_sub_of_mod_eq_int h1
        have : ((x * a : Nat) : Int) - ((y * a : Nat) : Int) = ((x : Int) - (y : Int)) * (a : Int) := by
          push_cast; rw [Int.sub_mul]
        rw [← this]; exact h2
      rcases hp.dvd_mul_int hd with hdiff | hda
      · by_cases heq : x = y
        · exact heq
        · exfalso
          have hnat : p ∣ ((x : Int) - (y : Int)).natAbs :=
            Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiff)
          have hle := Nat.le_of_dvd (by omega) hnat
          omega
      · exfalso; exact ha (Int.natCast_dvd_natCast.mp hda)
  have hnd : l.Nodup := range'_nodup 1 h
  have hs_sub : ∀ x ∈ l.map s, x ∈ l := by
    intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact hs_mem k hk
  have hperm : (l.map s).Perm l :=
    perm_of_nodup_same_len (nodup_map_of_injOn hnd hs_inj) hnd hs_sub (by simp)
  have hprod_s_eq : (l.map (fun k : Nat => (s k : Int))).prod = (l.map (fun k : Nat => (k : Int))).prod := by
    have hp' := hperm.map (fun k : Nat => (k : Int))
    rw [List.map_map] at hp'
    exact list_prod_perm_int hp'
  have hsg_prod : ∀ xs : List Nat,
      (xs.map sg).prod = if (xs.filter (fun k => decide (h < r k))).length % 2 = 0 then 1 else -1 := by
    intro xs
    induction xs with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.prod_cons, List.filter_cons, ih]
      by_cases hx : r x ≤ h
      · have hx' : ¬ h < r x := by omega
        simp [sg, hx, hx']
      · have hx' : h < r x := by omega
        simp [sg, hx, hx', List.length_cons]
        split <;> split <;> omega
  have hgauss_prod : (l.map sg).prod = if gaussCount a p % 2 = 0 then 1 else -1 := by
    rw [hsg_prod]
    simp [gaussCount, l, h, r, hh_eq]
  have hcongr_prod : (l.map (fun k : Nat => (k : Int) * (a : Int))).prod % (p : Int) =
      (l.map (fun k : Nat => sg k * (s k : Int))).prod % (p : Int) := by
    apply list_prod_map_congr_mod
    intro k hk
    have ⟨hr1, hr2⟩ := hr_bounds k hk
    have hr_mod : ((k : Int) * (a : Int)) % (p : Int) = (r k : Int) % (p : Int) := by
      dsimp [r]
      exact (Int.emod_emod _ _).symm
    rw [hr_mod]
    dsimp [sg, s]
    by_cases hle : r k ≤ h
    · simp [hle]
    · simp only [hle, ite_false]
      apply mod_eq_of_dvd_sub_int
      refine ⟨1, ?_⟩
      omega
  rw [list_prod_map_mul_int l (fun k : Nat => (k : Int)) (fun _ : Nat => (a : Int)),
      list_prod_map_const_int,
      list_prod_map_mul_int l sg (fun k : Nat => (s k : Int)),
      hgauss_prod, hprod_s_eq] at hcongr_prod
  have hlen_l : l.length = (p - 1) / 2 := by simp [l, h]
  rw [hlen_l] at hcongr_prod
  have hdvd : (p : Int) ∣
      ((a : Int) ^ ((p - 1) / 2) - (if gaussCount a p % 2 = 0 then 1 else -1)) *
      (l.map (fun k : Nat => (k : Int))).prod := by
    have hsub := dvd_sub_of_mod_eq_int hcongr_prod
    have : (l.map (fun k : Nat => (k : Int))).prod * (a : Int) ^ ((p - 1) / 2) -
        (if gaussCount a p % 2 = 0 then (1 : Int) else -1) * (l.map (fun k : Nat => (k : Int))).prod =
        ((a : Int) ^ ((p - 1) / 2) - (if gaussCount a p % 2 = 0 then 1 else -1)) *
        (l.map (fun k : Nat => (k : Int))).prod := by
      rw [Int.mul_comm _ ((a : Int) ^ ((p - 1) / 2)), Int.sub_mul]
    rw [← this]; exact hsub
  have hprod_cast : ∀ xs : List Nat, (xs.map (fun k : Nat => (k : Int))).prod = (xs.prod : Int) := by
    intro xs
    induction xs with
    | nil => simp
    | cons b t ih => simp [ih]
  have hndvd_prod : ¬ (p : Int) ∣ (l.map (fun k : Nat => (k : Int))).prod := by
    rw [hprod_cast l]
    intro hd
    apply not_dvd_list_prod_nat hp (l := l) _ (Int.natCast_dvd_natCast.mp hd)
    intro x hx hdx
    have ⟨hx1, hx2⟩ := mem_range'_one.mp hx
    have := Nat.le_of_dvd (by omega) hdx
    omega
  rcases hp.dvd_mul_int hdvd with hpow | hbad
  · have hm := mod_eq_of_dvd_sub_int hpow
    apply pm1_eq_of_mod_eq hp3 (legendre_val_cases (a : Int) p)
    · split <;> simp
    · rw [legendre_mod_eq_pow hp hpodd, hm]
  · exact absurd hbad hndvd_prod

/-! ### Second Supplementary Law: `legendre 2 p` -/

theorem filter_len_range'_gt_half (start len threshold : Nat) :
    ((List.range' start len).filter (fun k => decide (threshold < 2 * k))).length =
    if threshold < 2 * start then len
    else if 2 * (start + len) ≤ threshold + 2 then 0
    else (start + len) - (threshold / 2 + 1) := by
  induction len generalizing start with
  | zero =>
    simp only [List.range'_zero, List.filter_nil, List.length_nil]
    split
    · rfl
    · split <;> omega
  | succ r ih =>
    rw [List.range'_succ, List.filter_cons]
    by_cases h1 : threshold < 2 * start
    · have h2 : threshold < 2 * (start + 1) := by omega
      simp only [decide_eq_true_eq, h1, ite_true, List.length_cons, ih (start + 1), h2]
    · simp only [decide_eq_true_eq, h1, ite_false, ih (start + 1)]
      by_cases h2 : threshold < 2 * (start + 1)
      · simp only [h2, ite_true]
        split <;> omega
      · simp only [h2, ite_false]
        split <;> split <;> omega

theorem legendre_two {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) :
    legendre 2 p = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hndvd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, gauss_lemma hp hpodd hndvd]
  have hcount : gaussCount 2 p = (p - 1) / 2 - ((p - 1) / 2) / 2 := by
    unfold gaussCount
    have hflt : (List.range' 1 ((p - 1) / 2)).filter (fun k => decide (p / 2 < (k * 2) % p)) =
        (List.range' 1 ((p - 1) / 2)).filter (fun k => decide (p / 2 < 2 * k)) := by
      apply List.filter_congr
      intro k hk
      have ⟨hk1, hk2⟩ := mem_range'_one.mp hk
      have hlt : k * 2 < p := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mul_comm]
    rw [hflt, filter_len_range'_gt_half]
    by_cases h3 : p = 3
    · subst h3; decide
    · have hgt : ¬ (p / 2 < 2 * 1) := by omega
      simp only [hgt, ite_false]
      split <;> omega
  rw [hcount]
  have : ((p - 1) / 2 - ((p - 1) / 2) / 2) % 2 = 0 ↔ (p % 8 = 1 ∨ p % 8 = 7) := by omega
  by_cases h8 : p % 8 = 1 ∨ p % 8 = 7
  · simp [h8, this.mpr h8]
  · have hne : ((p - 1) / 2 - ((p - 1) / 2) / 2) % 2 ≠ 0 := fun hc => h8 (this.mp hc)
    simp [h8, hne]

/-! ### Eisenstein's Lemma and Quadratic Reciprocity -/

def eisensteinSum (a p : Nat) : Nat :=
  ((List.range' 1 ((p - 1) / 2)).map (fun k => (k * a) / p)).sum

theorem list_sum_nat_cast (l : List Nat) : (l.map (fun x : Nat => (x : Int))).sum = (l.sum : Int) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem eisenstein_lemma {p a : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    (haodd : a % 2 = 1) (ha : ¬ p ∣ a) :
    gaussCount a p % 2 = eisensteinSum a p % 2 := by
  let h := (p - 1) / 2
  let l := List.range' 1 h
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hh_eq : h = p / 2 := by omega
  let r : Nat → Nat := fun k => (k * a) % p
  let s : Nat → Nat := fun k => if r k ≤ h then r k else p - r k
  have hr_bounds : ∀ k ∈ l, 1 ≤ r k ∧ r k ≤ p - 1 := by
    intro k hk
    have ⟨hk1, hk2⟩ := mem_range'_one.mp hk
    have hlt : r k < p := Nat.mod_lt _ hp.pos
    have hpos : 0 < r k := by
      by_cases h0 : r k = 0
      · exfalso
        have hd : p ∣ k * a := Nat.dvd_of_mod_eq_zero h0
        rcases hp.dvd_mul hd with hdk | hda
        · have := Nat.le_of_dvd (by omega) hdk; omega
        · exact ha hda
      · omega
    exact ⟨hpos, by omega⟩
  have hs_mem : ∀ k ∈ l, s k ∈ l := by
    intro k hk
    have ⟨hr1, hr2⟩ := hr_bounds k hk
    apply mem_range'_one.mpr
    dsimp [s]; split <;> omega
  have hs_inj : ∀ x ∈ l, ∀ y ∈ l, s x = s y → x = y := by
    intro x hx y hy hxy
    have ⟨hx1, hx2⟩ := mem_range'_one.mp hx
    have ⟨hy1, hy2⟩ := mem_range'_one.mp hy
    have ⟨hrx1, hrx2⟩ := hr_bounds x hx
    have ⟨hry1, hry2⟩ := hr_bounds y hy
    dsimp [s] at hxy
    have hcase : r x = r y ∨ r x + r y = p := by
      split at hxy <;> split at hxy <;> omega
    rcases hcase with heq_r | hsum_r
    · have hd : (p : Int) ∣ (((x : Int) - (y : Int)) * (a : Int)) := by
        have h1 : ((x * a : Nat) : Int) % (p : Int) = ((y * a : Nat) : Int) % (p : Int) := by
          exact_mod_cast heq_r
        have h2 := dvd_sub_of_mod_eq_int h1
        have : ((x * a : Nat) : Int) - ((y * a : Nat) : Int) = ((x : Int) - (y : Int)) * (a : Int) := by
          push_cast; rw [Int.sub_mul]
        rw [← this]; exact h2
      rcases hp.dvd_mul_int hd with hdiff | hda
      · by_cases heq : x = y
        · exact heq
        · exfalso
          have hnat : p ∣ ((x : Int) - (y : Int)).natAbs :=
            Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiff)
          have hle := Nat.le_of_dvd (by omega) hnat
          omega
      · exfalso; exact ha (Int.natCast_dvd_natCast.mp hda)
    · have hsum : (x * a + y * a) % p = 0 := by
        rw [Nat.add_mod]
        have hrsum : x * a % p + y * a % p = p := by dsimp [r] at hsum_r; omega
        rw [hrsum, Nat.mod_self]
      have hd : p ∣ (x + y) * a := by
        rw [Nat.add_mul]; exact Nat.dvd_of_mod_eq_zero hsum
      rcases hp.dvd_mul hd with hxy_d | hda
      · exfalso; have := Nat.le_of_dvd (by omega) hxy_d; omega
      · exfalso; exact ha hda
  have hnd : l.Nodup := range'_nodup 1 h
  have hs_sub : ∀ x ∈ l.map s, x ∈ l := by
    intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact hs_mem k hk
  have hperm : (l.map s).Perm l :=
    perm_of_nodup_same_len (nodup_map_of_injOn hnd hs_inj) hnd hs_sub (by simp)
  have hsum_s_eq : (l.map (fun k : Nat => (s k : Int))).sum = (l.map (fun k : Nat => (k : Int))).sum := by
    have hp' := hperm.map (fun k : Nat => (k : Int))
    rw [List.map_map] at hp'
    exact list_sum_perm_int hp'
  -- Parity of ∑ r k = ∑ s k + p * μ (mod 2)
  have hr_parity : ∀ xs : List Nat,
      (∀ k ∈ xs, 1 ≤ r k ∧ r k ≤ p - 1) →
      (xs.map (fun k : Nat => (r k : Int))).sum % 2 =
      ((xs.map (fun k : Nat => (s k : Int))).sum +
       ((xs.filter (fun k => decide (h < r k))).length : Int)) % 2 := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x t ih =>
      have ⟨hx1, hx2⟩ := hxs x (List.mem_cons_self ..)
      have iht := ih (fun k hk => hxs k (List.mem_cons_of_mem x hk))
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have hsx : (s x : Int) = (if r x ≤ h then r x else p - r x : Nat) := rfl
      by_cases hle : r x ≤ h
      · have hgt : ¬ h < r x := by omega
        have hseq : s x = r x := by dsimp [s]; simp [hle]
        simp only [hgt, decide_false, Bool.false_eq_true, ite_false, hseq]
        omega
      · have hgt : h < r x := by omega
        have hseq : (s x : Int) = (p : Int) - (r x : Int) := by
          dsimp [s]; simp only [hle, ite_false]; omega
        simp only [hgt, decide_true, ite_true, List.length_cons, hseq]
        omega
  -- Division identity: ∑ (k * a) = p * ∑ ((k * a) / p) + ∑ r k
  have hdiv_eq : (a : Int) * (l.map (fun k : Nat => (k : Int))).sum =
      (p : Int) * (l.map (fun k : Nat => (((k * a) / p : Nat) : Int))).sum +
      (l.map (fun k : Nat => (r k : Int))).sum := by
    rw [← list_sum_map_mul_const_int, ← list_sum_map_mul_const_int, ← list_sum_map_add_int]
    congr 1
    apply List.map_congr_left
    intro k _
    have hdm : p * ((k * a) / p) + (k * a) % p = k * a := Nat.div_add_mod (k * a) p
    have hdmZ : (p : Int) * (((k * a) / p : Nat) : Int) + (((k * a) % p : Nat) : Int) = (k : Int) * (a : Int) := by
      exact_mod_cast hdm
    dsimp [r]; rw [Int.mul_comm (a : Int) (k : Int)]; exact hdmZ.symm
  have hr_mod2 := hr_parity l hr_bounds
  have heis_cast : (l.map (fun k : Nat => (((k * a) / p : Nat) : Int))).sum = (eisensteinSum a p : Int) := by
    unfold eisensteinSum
    rw [← list_sum_nat_cast]
    simp only [List.map_map, l, h]
    rfl
  have hgc_eq : (l.filter (fun k => decide (h < r k))).length = gaussCount a p := by
    simp [gaussCount, l, h, r, hh_eq]
  rw [hsum_s_eq, hgc_eq] at hr_mod2
  rw [heis_cast] at hdiv_eq
  -- Since a and p are odd, a * S ≡ S (mod 2) and p * E ≡ E (mod 2)
  have h1 : ((a : Int) * (l.map (fun k : Nat => (k : Int))).sum) % 2 =
      (l.map (fun k : Nat => (k : Int))).sum % 2 := by
    rw [Int.mul_emod, show (a : Int) % 2 = 1 by omega, Int.one_mul, Int.emod_emod]
  have h2 : ((p : Int) * (eisensteinSum a p : Int)) % 2 = (eisensteinSum a p : Int) % 2 := by
    rw [Int.mul_emod, show (p : Int) % 2 = 1 by omega, Int.one_mul, Int.emod_emod]
  omega

/-- Counting lattice points `(x, y) ∈ [1..a] × [1..b]` with `y ≤ f x`. -/
theorem count_below_sum_eq (p q : Nat) (hp : 0 < p) (hq : 0 < q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1)
    (hcop : p ≠ q) (hprime_p : IsPrime p) (hprime_q : IsPrime q) :
    eisensteinSum q p + eisensteinSum p q = ((p - 1) / 2) * ((q - 1) / 2) := by
  let hp2 := (p - 1) / 2
  let hq2 := (q - 1) / 2
  -- Prove for general bounds n ≤ hp2, m = hq2:
  -- ∑_{x=1}^n min(m, (x*q)/p) + ∑_{y=1}^m min(n, (y*p)/q) = n * m
  have hkey : ∀ (n m : Nat), n ≤ hp2 → m ≤ hq2 →
      ((List.range' 1 n).map (fun x => ((List.range' 1 m).filter (fun y => decide (y * p < x * q))).length)).sum +
      ((List.range' 1 m).map (fun y => ((List.range' 1 n).filter (fun x => decide (x * q < y * p))).length)).sum =
      n * m := by
    intro n m hn hm
    induction n with
    | zero =>
      have hzero : ∀ ys : List Nat, (ys.map (fun _ => (0 : Nat))).sum = 0 := by
        intro ys; induction ys with | nil => rfl | cons _ t ih => simp [ih]
      simp only [List.range'_zero, List.map_nil, List.sum_nil, List.filter_nil, List.length_nil,
        Nat.zero_mul, Nat.zero_add]
      exact hzero _
    | succ r ih =>
      have hpair : ∀ (x : Nat) (ys : List Nat),
          1 ≤ x → x ≤ hp2 → (∀ y ∈ ys, 1 ≤ y ∧ y ≤ hq2) →
          (ys.filter (fun y => decide (y * p < x * q))).length +
          (ys.filter (fun y => decide (x * q < y * p))).length = ys.length := by
        intro x ys hx1 hx2 hys
        induction ys with
        | nil => rfl
        | cons y t ihy =>
          have ⟨hy1, hy2⟩ := hys y (List.mem_cons_self ..)
          have iht := ihy (fun z hz => hys z (List.mem_cons_of_mem y hz))
          have hne : y * p ≠ x * q := by
            intro heq
            have hd : p ∣ x * q := ⟨y, by rw [Nat.mul_comm p y]; exact heq.symm⟩
            rcases hprime_p.dvd_mul hd with hdx | hdq
            · have := Nat.le_of_dvd (by omega) hdx; omega
            · rcases hprime_q.2 p hdq with h1 | hqp
              · have := hprime_p.1; omega
              · exact hcop hqp
          simp only [List.filter_cons, List.length_cons]
          by_cases hlt : y * p < x * q
          · have hgt : ¬ (x * q < y * p) := by omega
            simp [hlt, hgt]; omega
          · have hgt : x * q < y * p := by omega
            simp [hlt, hgt]; omega
      have hrange_split : List.range' 1 (r + 1) = List.range' 1 r ++ [r + 1] := by
        have := List.range'_append (s := 1) (m := r) (n := 1) (step := 1)
        simpa [Nat.add_comm 1 r] using this.symm
      rw [hrange_split, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hrow : ∀ ys : List Nat,
          (ys.map (fun y => ((List.range' 1 r ++ [r + 1]).filter (fun z => decide (z * q < y * p))).length)).sum =
          (ys.map (fun y => ((List.range' 1 r).filter (fun z => decide (z * q < y * p))).length)).sum +
          (ys.filter (fun y => decide ((r + 1) * q < y * p))).length := by
        intro ys
        induction ys with
        | nil => simp
        | cons y t ihy =>
          simp only [List.map_cons, List.sum_cons]
          rw [ihy]
          simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
          by_cases hc : (r + 1) * q < y * p
          · simp only [decide_eq_true_eq, hc, ite_true, List.length_cons, List.length_nil]; omega
          · simp only [decide_eq_true_eq, hc, ite_false, List.length_nil]; omega
      rw [hrow (List.range' 1 m)]
      have ih' := ih (by omega)
      have hp' := hpair (r + 1) (List.range' 1 m) (by omega) hn (fun y hy => by
        have ⟨h1, h2⟩ := mem_range'_one.mp hy; exact ⟨h1, by omega⟩)
      simp only [List.length_range'] at hp'
      have hmul_eq : (r + 1) * m = r * m + m := by rw [Nat.add_mul, Nat.one_mul]
      omega
  have hlen_zero : ∀ (xs : List Nat) (p0 : Nat → Bool),
      (∀ z ∈ xs, p0 z = false) → (xs.filter p0).length = 0 := by
    intro xs p0 hall
    induction xs with
    | nil => rfl
    | cons z zs ihz =>
      simp only [List.filter_cons]
      rw [hall z (List.mem_cons_self ..)]
      exact ihz (fun w hw => hall w (List.mem_cons_of_mem z hw))
  have hlen_lt_eq_div : ∀ (a b bound x : Nat), 0 < b → (∀ y : Nat, y * b ≠ x * a) →
      x * a / b ≤ bound →
      ((List.range' 1 bound).filter (fun y => decide (y * b < x * a))).length = x * a / b := by
    intro a b bound x hb hne hle
    have hmul_div_le : (x * a / b) * b ≤ x * a := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (x * a) b
    have hmul_div_gt : x * a < (x * a / b + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]
      have hdm := Nat.div_add_mod (x * a) b
      have hml := Nat.mod_lt (x * a) hb
      rw [Nat.mul_comm b] at hdm
      omega
    have hflt : ∀ (s len : Nat), s ≤ x * a / b + 1 → x * a / b < s + len →
        ((List.range' s len).filter (fun y => decide (y * b < x * a))).length =
        x * a / b + 1 - s := by
      intro s len
      induction len generalizing s with
      | zero =>
        intro h1 h2
        rw [List.range'_zero, List.filter_nil, List.length_nil]
        omega
      | succ t iht =>
        intro h1 h2
        rw [List.range'_succ, List.filter_cons]
        by_cases hs : s * b < x * a
        · have hs_le : s ≤ x * a / b := by
            by_cases hc : s ≤ x * a / b
            · exact hc
            · exfalso
              have hle' : (x * a / b + 1) * b ≤ s * b := Nat.mul_le_mul_right b (by omega)
              omega
          simp only [decide_eq_true_eq, hs, ite_true, List.length_cons]
          by_cases hlast : s = x * a / b
          · subst hlast
            rw [hlen_zero _ _ (fun y hy => by
              rcases List.mem_range'.mp hy with ⟨i, _, rfl⟩
              have hmul : (x * a / b + 1) * b ≤ (x * a / b + 1 + 1 * i) * b :=
                Nat.mul_le_mul_right b (by omega)
              simp only [decide_eq_false_iff_not]; omega)]
            omega
          · rw [iht (s + 1) (by omega) (by omega)]; omega
        · have hge : x * a / b + 1 ≤ s := by
            by_cases hc : s ≤ x * a / b
            · exfalso
              have hmul : s * b ≤ (x * a / b) * b := Nat.mul_le_mul_right b hc
              have := hne s
              omega
            · omega
          have heq_s : s = x * a / b + 1 := by omega
          subst heq_s
          simp only [decide_eq_true_eq, hs, ite_false]
          rw [hlen_zero _ _ (fun y hy => by
            rcases List.mem_range'.mp hy with ⟨i, _, rfl⟩
            have hmul : (x * a / b + 1) * b ≤ (x * a / b + 1 + 1 + 1 * i) * b :=
              Nat.mul_le_mul_right b (by omega)
            simp only [decide_eq_false_iff_not]; omega)]
          omega
    by_cases h0 : x * a / b = 0
    · rw [h0]
      exact hlen_zero _ _ (fun y hy => by
        rcases List.mem_range'.mp hy with ⟨i, _, rfl⟩
        have hmul : 1 * b ≤ (1 + 1 * i) * b := Nat.mul_le_mul_right b (by omega)
        simp only [decide_eq_false_iff_not]; rw [h0, Nat.zero_add, Nat.one_mul] at hmul_div_gt; rw [Nat.one_mul] at hmul; omega)
    · have hpos : 0 < x * a / b := Nat.pos_of_ne_zero h0
      have hfl := hflt 1 bound (by omega) (by omega)
      omega
  have hne_pq : ∀ x y : Nat, 1 ≤ x → x ≤ hp2 → y * p ≠ x * q := by
    intro x y hx1 hx2 heq
    have hd : p ∣ x * q := ⟨y, by rw [Nat.mul_comm p y]; exact heq.symm⟩
    rcases hprime_p.dvd_mul hd with hdx | hdq
    · have := Nat.le_of_dvd (by omega) hdx; omega
    · rcases hprime_q.2 p hdq with h1 | hqp
      · have := hprime_p.1; omega
      · exact hcop hqp
  have hne_qp : ∀ y x : Nat, 1 ≤ y → y ≤ hq2 → x * q ≠ y * p := by
    intro y x hy1 hy2 heq
    have hd : q ∣ y * p := ⟨x, by rw [Nat.mul_comm q x]; exact heq.symm⟩
    rcases hprime_q.dvd_mul hd with hdy | hdp
    · have := Nat.le_of_dvd (by omega) hdy; omega
    · rcases hprime_p.2 q hdp with h1 | hpq
      · have := hprime_q.1; omega
      · exact hcop hpq.symm
  have hdiv_bound_p : ∀ x ∈ List.range' 1 hp2, (x * q) / p ≤ hq2 := by
    intro x hx
    have ⟨hx1, hx2⟩ := mem_range'_one.mp hx
    have h1 : x * q ≤ hp2 * q := Nat.mul_le_mul_right q hx2
    have h2 : 2 * hp2 ≤ p - 1 := by omega
    have hlt : x * q < (hq2 + 1) * p := by
      have hA : 2 * (x * q) ≤ 2 * (hp2 * q) := Nat.mul_le_mul_left 2 h1
      have hB : 2 * (hp2 * q) = (2 * hp2) * q := (Nat.mul_assoc 2 hp2 q).symm
      have hC : (2 * hp2) * q ≤ (p - 1) * q := Nat.mul_le_mul_right q h2
      have hD : (p - 1) * q < p * (2 * hq2 + 2) := by
        have hqeq : q = 2 * hq2 + 1 := by omega
        calc (p - 1) * q < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hq
          _ < p * (2 * hq2 + 2) := Nat.mul_lt_mul_of_pos_left (by omega) hp
      have hE : p * (2 * hq2 + 2) = 2 * ((hq2 + 1) * p) := by
        rw [show 2 * hq2 + 2 = 2 * (hq2 + 1) by omega,
            Nat.mul_comm p, Nat.mul_assoc, Nat.mul_comm (hq2 + 1) p]
      omega
    have hlt' : x * q < p * hq2.succ := by
      rw [Nat.mul_comm p hq2.succ]; exact hlt
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt')
  have hdiv_bound_q : ∀ y ∈ List.range' 1 hq2, (y * p) / q ≤ hp2 := by
    intro y hy
    have ⟨hy1, hy2⟩ := mem_range'_one.mp hy
    have h1 : y * p ≤ hq2 * p := Nat.mul_le_mul_right p hy2
    have h2 : 2 * hq2 ≤ q - 1 := by omega
    have hlt : y * p < (hp2 + 1) * q := by
      have hA : 2 * (y * p) ≤ 2 * (hq2 * p) := Nat.mul_le_mul_left 2 h1
      have hB : 2 * (hq2 * p) = (2 * hq2) * p := (Nat.mul_assoc 2 hq2 p).symm
      have hC : (2 * hq2) * p ≤ (q - 1) * p := Nat.mul_le_mul_right p h2
      have hD : (q - 1) * p < q * (2 * hp2 + 2) := by
        have hpeq : p = 2 * hp2 + 1 := by omega
        calc (q - 1) * p < q * p := Nat.mul_lt_mul_of_pos_right (by omega) hp
          _ < q * (2 * hp2 + 2) := Nat.mul_lt_mul_of_pos_left (by omega) hq
      have hE : q * (2 * hp2 + 2) = 2 * ((hp2 + 1) * q) := by
        rw [show 2 * hp2 + 2 = 2 * (hp2 + 1) by omega,
            Nat.mul_comm q, Nat.mul_assoc, Nat.mul_comm (hp2 + 1) q]
      omega
    have hlt' : y * p < q * hp2.succ := by
      rw [Nat.mul_comm q hp2.succ]; exact hlt
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt')
  have hk := hkey hp2 hq2 (Nat.le_refl _) (Nat.le_refl _)
  have hs1 : ((List.range' 1 hp2).map (fun x => ((List.range' 1 hq2).filter (fun y => decide (y * p < x * q))).length)).sum =
      eisensteinSum q p := by
    unfold eisensteinSum
    congr 1
    apply List.map_congr_left
    intro x hx
    have ⟨hx1, hx2⟩ := mem_range'_one.mp hx
    exact hlen_lt_eq_div q p hq2 x hp (fun y => hne_pq x y hx1 hx2) (hdiv_bound_p x hx)
  have hs2 : ((List.range' 1 hq2).map (fun y => ((List.range' 1 hp2).filter (fun x => decide (x * q < y * p))).length)).sum =
      eisensteinSum p q := by
    unfold eisensteinSum
    congr 1
    apply List.map_congr_left
    intro y hy
    have ⟨hy1, hy2⟩ := mem_range'_one.mp hy
    exact hlen_lt_eq_div p q hp2 y hq (fun x => hne_qp y x hy1 hy2) (hdiv_bound_q y hy)
  rw [hs1, hs2] at hk
  exact hk

theorem quadratic_reciprocity {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hne : p ≠ q) :
    legendre (q : Int) p * legendre (p : Int) q =
    if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1 := by
  have hndvd_qp : ¬ p ∣ q := fun h => by
    rcases hq.2 p h with h1 | heq
    · have := hp.1; omega
    · exact hne heq
  have hndvd_pq : ¬ q ∣ p := fun h => by
    rcases hp.2 q h with h1 | heq
    · have := hq.1; omega
    · exact hne heq.symm
  rw [gauss_lemma hp hpodd hndvd_qp, gauss_lemma hq hqodd hndvd_pq,
      eisenstein_lemma hp hpodd hqodd hndvd_qp,
      eisenstein_lemma hq hqodd hpodd hndvd_pq]
  have hsum := count_below_sum_eq p q hp.pos hq.pos hpodd hqodd hne hp hq
  have hpar : (eisensteinSum q p + eisensteinSum p q) % 2 = 0 ↔ ¬ (p % 4 = 3 ∧ q % 4 = 3) := by
    rw [hsum]
    have hp1 : ((p - 1) / 2) % 2 = if p % 4 = 3 then 1 else 0 := by
      split <;> omega
    have hq1 : ((q - 1) / 2) % 2 = if q % 4 = 3 then 1 else 0 := by
      split <;> omega
    rw [Nat.mul_mod, hp1, hq1]
    by_cases h3p : p % 4 = 3 <;> by_cases h3q : q % 4 = 3 <;> simp [h3p, h3q]
  by_cases h3 : p % 4 = 3 ∧ q % 4 = 3
  · have hodd_s : (eisensteinSum q p + eisensteinSum p q) % 2 ≠ 0 := fun hc => hpar.mp hc h3
    by_cases h1 : eisensteinSum q p % 2 = 0 <;> by_cases h2 : eisensteinSum p q % 2 = 0
    · exfalso; apply hodd_s; omega
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · exfalso; apply hodd_s; omega
  · have heven_s : (eisensteinSum q p + eisensteinSum p q) % 2 = 0 := hpar.mpr h3
    by_cases h1 : eisensteinSum q p % 2 = 0 <;> by_cases h2 : eisensteinSum p q % 2 = 0
    · simp [h1, h2, h3]
    · exfalso; omega
    · exfalso; omega
    · simp [h1, h2, h3]

/-! ### Jacobi Symbol -/

def jacobi (a : Int) (n : Nat) : Int :=
  if h : n ≤ 1 ∨ n % 2 = 0 then 1
  else
    have hn2 : 2 ≤ n := by omega
    have hmin_ge : 2 ≤ minFac n := minFac_ge_two hn2
    have _ : n / minFac n < n := Nat.div_lt_self (by omega) hmin_ge
    legendre a (minFac n) * jacobi a (n / minFac n)
termination_by n

theorem jacobi_one (a : Int) : jacobi a 1 = 1 := by
  unfold jacobi; simp

theorem jacobi_eq_mul_minFac (a : Int) {n : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    jacobi a n = legendre a (minFac n) * jacobi a (n / minFac n) := by
  conv => lhs; unfold jacobi
  have h : ¬ (n ≤ 1 ∨ n % 2 = 0) := by omega
  simp [h]

theorem jacobi_prime (a : Int) {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) :
    jacobi a p = legendre a p := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  rw [jacobi_eq_mul_minFac a hp3 hpodd]
  have hmp : minFac p = p := by
    rcases hp.2 _ (minFac_dvd p) with h1 | heq
    · have := minFac_ge_two hp.1; omega
    · exact heq
  rw [hmp, Nat.div_self hp.pos, jacobi_one, Int.mul_one]

theorem jacobi_val_cases (a : Int) (n : Nat) :
    jacobi a n = 0 ∨ jacobi a n = 1 ∨ jacobi a n = -1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 1 ∨ n % 2 = 0
    · unfold jacobi; simp [h]
    · have hn3 : 3 ≤ n := by omega
      have hodd : n % 2 = 1 := by omega
      rw [jacobi_eq_mul_minFac a hn3 hodd]
      have hlt : n / minFac n < n := Nat.div_lt_self (by omega) (minFac_ge_two (by omega))
      rcases legendre_val_cases a (minFac n) with h1 | h1 | h1 <;>
      rcases ih (n / minFac n) hlt with h2 | h2 | h2 <;>
      simp [h1, h2]

theorem jacobi_mul_prime (a : Int) {p m : Nat}
    (hp : IsPrime p) (hpodd : p % 2 = 1) (hmodd : m % 2 = 1) :
    jacobi a (p * m) = legendre a p * jacobi a m := by
  induction m using Nat.strongRecOn generalizing p with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; rw [Nat.mul_one, jacobi_one, Int.mul_one, jacobi_prime a hp hpodd]
    · have hm3 : 3 ≤ m := by omega
      have hpm3 : 3 ≤ p * m := by
        have := Nat.mul_le_mul hp.1 hm3; omega
      have hpmodd : (p * m) % 2 = 1 := by rw [Nat.mul_mod, hpodd, hmodd]
      let q := minFac (p * m)
      have hq_pr : IsPrime q := minFac_prime (by omega)
      have hq_dvd : q ∣ p * m := minFac_dvd (p * m)
      have hq_odd : q % 2 = 1 := by
        by_cases h2 : q % 2 = 0
        · exfalso
          have hd2 : 2 ∣ p * m := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) hq_dvd
          have := Nat.mod_eq_zero_of_dvd hd2; omega
        · omega
      rw [jacobi_eq_mul_minFac a hpm3 hpmodd]
      rcases hq_pr.dvd_mul hq_dvd with hqp | hqm
      · -- q | p => q = p
        rcases hp.2 q hqp with h1 | heq
        · have := hq_pr.1; omega
        · have hdiv : p * m / q = m := by rw [heq]; exact Nat.mul_div_right m hp.pos
          change legendre a q * jacobi a (p * m / q) = legendre a p * jacobi a m
          rw [hdiv, heq]
      · -- q | m
        let m' := m / q
        have hq_pos : 0 < q := hq_pr.pos
        have hm_eq : m = q * m' := (Nat.mul_div_cancel' hqm).symm
        have hm'_lt : m' < m := Nat.div_lt_self (by omega) hq_pr.1
        have hm'_odd : m' % 2 = 1 := by
          have : (q * m') % 2 = 1 := by rw [← hm_eq]; exact hmodd
          rw [Nat.mul_mod, hq_odd] at this; omega
        have hdiv : p * m / q = p * m' := by
          rw [hm_eq, ← Nat.mul_assoc, Nat.mul_comm p q, Nat.mul_assoc, Nat.mul_div_right _ hq_pos]
        change legendre a q * jacobi a (p * m / q) = legendre a p * jacobi a m
        rw [hdiv, ih m' hm'_lt hp hpodd hm'_odd, hm_eq]
        have hqm_eq : jacobi a (q * m') = legendre a q * jacobi a m' := by
          by_cases hmq : m' < q
          · have hlt_q : q * m' < q * m' + 1 := by omega
            have := hm'_lt
            -- Wait: induct on n = p * m instead? Better: directly compare with q = minFac m!
            -- Since q is the smallest prime factor of p*m and q | m, q = minFac m!
            exact ih m' hm'_lt hq_pr hq_odd hm'_odd
          · exact ih m' hm'_lt hq_pr hq_odd hm'_odd
        rw [hqm_eq, ← Int.mul_assoc, Int.mul_comm (legendre a q) (legendre a p), Int.mul_assoc]

theorem jacobi_mul_right (a : Int) {m n : Nat} (hm : m % 2 = 1) (hn : n % 2 = 1) :
    jacobi a (m * n) = jacobi a m * jacobi a n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; rw [Nat.one_mul, jacobi_one, Int.one_mul]
    · have hm3 : 3 ≤ m := by omega
      let p := minFac m
      have hp_pr : IsPrime p := minFac_prime (by omega)
      have hp_dvd : p ∣ m := minFac_dvd m
      have hp_odd : p % 2 = 1 := by
        by_cases h2 : p % 2 = 0
        · exfalso
          have hd2 : 2 ∣ m := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) hp_dvd
          have := Nat.mod_eq_zero_of_dvd hd2; omega
        · omega
      let m' := m / p
      have hm_eq : m = p * m' := (Nat.mul_div_cancel' hp_dvd).symm
      have hm'_lt : m' < m := Nat.div_lt_self (by omega) hp_pr.1
      have hm'_odd : m' % 2 = 1 := by
        have : (p * m') % 2 = 1 := by rw [← hm_eq]; exact hm
        rw [Nat.mul_mod, hp_odd] at this; omega
      have hmn_odd : (m' * n) % 2 = 1 := by rw [Nat.mul_mod, hm'_odd, hn]
      rw [hm_eq, Nat.mul_assoc, jacobi_mul_prime a hp_pr hp_odd hmn_odd,
          ih m' hm'_lt hm'_odd, jacobi_mul_prime a hp_pr hp_odd hm'_odd, Int.mul_assoc]

theorem jacobi_mul_left (a b : Int) {n : Nat} (hn : n % 2 = 1) :
    jacobi (a * b) n = jacobi a n * jacobi b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [jacobi_one]
    · have hn3 : 3 ≤ n := by omega
      let p := minFac n
      have hp_pr : IsPrime p := minFac_prime (by omega)
      have hp_odd : p % 2 = 1 := by
        by_cases h2 : p % 2 = 0
        · exfalso
          have hd2 : 2 ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (minFac_dvd n)
          have := Nat.mod_eq_zero_of_dvd hd2; omega
        · omega
      have hlt : n / p < n := Nat.div_lt_self (by omega) hp_pr.1
      have hdiv_odd : (n / p) % 2 = 1 := by
        have heq : p * (n / p) = n := Nat.mul_div_cancel' (minFac_dvd n)
        have : (p * (n / p)) % 2 = 1 := by rw [heq]; exact hn
        rw [Nat.mul_mod, hp_odd] at this; omega
      rw [jacobi_eq_mul_minFac (a * b) hn3 hn,
          jacobi_eq_mul_minFac a hn3 hn,
          jacobi_eq_mul_minFac b hn3 hn]
      change legendre (a * b) p * jacobi (a * b) (n / p) =
        legendre a p * jacobi a (n / p) * (legendre b p * jacobi b (n / p))
      rw [legendre_mul hp_pr hp_odd, ih (n / p) hlt hdiv_odd]
      exact int_mul4_mid _ _ _ _

theorem jacobi_congr {a b : Int} {n : Nat} (hn : n % 2 = 1) (h : a % (n : Int) = b % (n : Int)) :
    jacobi a n = jacobi b n := by
  have hd : (n : Int) ∣ a - b := dvd_sub_of_mod_eq_int h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [jacobi_one]
    · have hn3 : 3 ≤ n := by omega
      let p := minFac n
      have hp_dvd : (p : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr (minFac_dvd n)
      have hdiv_dvd : ((n / p : Nat) : Int) ∣ (n : Int) :=
        Int.natCast_dvd_natCast.mpr ⟨p, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' (minFac_dvd n)).symm⟩
      have hlt : n / p < n := Nat.div_lt_self (by omega) (minFac_ge_two (by omega))
      have hdiv_odd : (n / p) % 2 = 1 := by
        have heq : p * (n / p) = n := Nat.mul_div_cancel' (minFac_dvd n)
        have hpo : p % 2 = 1 := by
          by_cases h2 : p % 2 = 0
          · exfalso
            have hd2 : 2 ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (minFac_dvd n)
            have := Nat.mod_eq_zero_of_dvd hd2; omega
          · omega
        have : (p * (n / p)) % 2 = 1 := by rw [heq]; exact hn
        rw [Nat.mul_mod, hpo] at this; omega
      rw [jacobi_eq_mul_minFac a hn3 hn, jacobi_eq_mul_minFac b hn3 hn]
      change legendre a p * jacobi a (n / p) = legendre b p * jacobi b (n / p)
      rw [legendre_congr (mod_eq_of_dvd_sub_int (Int.dvd_trans hp_dvd hd)),
          ih (n / p) hlt hdiv_odd (mod_eq_of_dvd_sub_int (Int.dvd_trans hdiv_dvd hd)) (Int.dvd_trans hdiv_dvd hd)]

theorem jacobi_mod (a : Int) {n : Nat} (hn : n % 2 = 1) :
    jacobi (a % (n : Int)) n = jacobi a n :=
  jacobi_congr hn (Int.emod_emod a (n : Int))

theorem jacobi_one_left (n : Nat) : jacobi 1 n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 1 ∨ n % 2 = 0
    · unfold jacobi; simp [h]
    · have hn3 : 3 ≤ n := by omega
      have hodd : n % 2 = 1 := by omega
      rw [jacobi_eq_mul_minFac 1 hn3 hodd,
          legendre_one (minFac_prime (by omega)),
          ih (n / minFac n) (Nat.div_lt_self (by omega) (minFac_ge_two (by omega))),
          Int.one_mul]

theorem jacobi_sq_ne_neg_one (y : Int) {n : Nat} (hn : n % 2 = 1) :
    jacobi (y * y) n ≠ -1 := by
  rw [jacobi_mul_left y y hn]
  rcases jacobi_val_cases y n with h | h | h <;> simp [h]

theorem jacobi_neg_one {n : Nat} (hn : n % 2 = 1) :
    jacobi (-1) n = if n % 4 = 1 then 1 else -1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [jacobi_one]
    · have hn3 : 3 ≤ n := by omega
      let p := minFac n
      have hp_pr : IsPrime p := minFac_prime (by omega)
      have hp_odd : p % 2 = 1 := by
        by_cases h2 : p % 2 = 0
        · exfalso
          have hd2 : 2 ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (minFac_dvd n)
          have := Nat.mod_eq_zero_of_dvd hd2; omega
        · omega
      let m := n / p
      have hm_eq : n = p * m := (Nat.mul_div_cancel' (minFac_dvd n)).symm
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp_pr.1
      have hm_odd : m % 2 = 1 := by
        have : (p * m) % 2 = 1 := by rw [← hm_eq]; exact hn
        rw [Nat.mul_mod, hp_odd] at this; omega
      rw [jacobi_eq_mul_minFac (-1) hn3 hn]
      change legendre (-1) p * jacobi (-1) m = _
      rw [legendre_neg_one hp_pr hp_odd, ih m hm_lt hm_odd, hm_eq]
      have : (p * m) % 4 = (p % 4 * (m % 4)) % 4 := Nat.mul_mod p m 4
      rw [this]
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
      rcases hp4 with h1 | h1 <;> rcases hm4 with h2 | h2 <;> simp [h1, h2]

theorem jacobi_two {n : Nat} (hn : n % 2 = 1) :
    jacobi 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [jacobi_one]
    · have hn3 : 3 ≤ n := by omega
      let p := minFac n
      have hp_pr : IsPrime p := minFac_prime (by omega)
      have hp_odd : p % 2 = 1 := by
        by_cases h2 : p % 2 = 0
        · exfalso
          have hd2 : 2 ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (minFac_dvd n)
          have := Nat.mod_eq_zero_of_dvd hd2; omega
        · omega
      let m := n / p
      have hm_eq : n = p * m := (Nat.mul_div_cancel' (minFac_dvd n)).symm
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp_pr.1
      have hm_odd : m % 2 = 1 := by
        have : (p * m) % 2 = 1 := by rw [← hm_eq]; exact hn
        rw [Nat.mul_mod, hp_odd] at this; omega
      rw [jacobi_eq_mul_minFac 2 hn3 hn]
      change legendre 2 p * jacobi 2 m = _
      rw [legendre_two hp_pr hp_odd, ih m hm_lt hm_odd, hm_eq]
      have : (p * m) % 8 = (p % 8 * (m % 8)) % 8 := Nat.mul_mod p m 8
      rw [this]
      have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
      rcases hp8 with h1 | h1 | h1 | h1 <;>
      rcases hm8 with h2 | h2 | h2 | h2 <;>
      simp [h1, h2]

theorem jacobi_eq_zero_of_gcd_gt_one {m n : Nat} (_hm : m % 2 = 1) (hn : n % 2 = 1)
    (h : 1 < Nat.gcd m n) : jacobi (m : Int) n = 0 := by
  let g := Nat.gcd m n
  let p := minFac g
  have hp_pr : IsPrime p := minFac_prime (by omega)
  have hpm : p ∣ m := Nat.dvd_trans (minFac_dvd g) (Nat.gcd_dvd_left m n)
  have hpn : p ∣ n := Nat.dvd_trans (minFac_dvd g) (Nat.gcd_dvd_right m n)
  have hp_odd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · exfalso
      have hd2 : 2 ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) hpn
      have := Nat.mod_eq_zero_of_dvd hd2; omega
    · omega
  let n' := n / p
  have hn_eq : n = p * n' := (Nat.mul_div_cancel' hpn).symm
  have hn'_odd : n' % 2 = 1 := by
    have : (p * n') % 2 = 1 := by rw [← hn_eq]; exact hn
    rw [Nat.mul_mod, hp_odd] at this; omega
  rw [hn_eq, jacobi_mul_prime (m : Int) hp_pr hp_odd hn'_odd]
  have hleg0 : legendre (m : Int) p = 0 :=
    (legendre_eq_zero_iff hp_pr).mpr (Int.natCast_dvd_natCast.mpr hpm)
  rw [hleg0, Int.zero_mul]

theorem jacobi_reciprocity_prime_nat {p n : Nat}
    (hp : IsPrime p) (hpodd : p % 2 = 1) (hnodd : n % 2 = 1) (hcop : ¬ p ∣ n) :
    legendre (n : Int) p * jacobi (p : Int) n =
    if p % 4 = 3 ∧ n % 4 = 3 then -1 else 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [legendre_one hp, jacobi_one]
    · have hn3 : 3 ≤ n := by omega
      let q := minFac n
      have hq_pr : IsPrime q := minFac_prime (by omega)
      have hq_dvd : q ∣ n := minFac_dvd n
      have hq_odd : q % 2 = 1 := by
        by_cases h2 : q % 2 = 0
        · exfalso
          have hd2 : 2 ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) hq_dvd
          have := Nat.mod_eq_zero_of_dvd hd2; omega
        · omega
      let m := n / q
      have hn_eq : n = q * m := (Nat.mul_div_cancel' hq_dvd).symm
      have hm_lt : m < n := Nat.div_lt_self (by omega) hq_pr.1
      have hm_odd : m % 2 = 1 := by
        have : (q * m) % 2 = 1 := by rw [← hn_eq]; exact hnodd
        rw [Nat.mul_mod, hq_odd] at this; omega
      have hne_pq : p ≠ q := fun heq => hcop (heq ▸ hq_dvd)
      have hndvd_pm : ¬ p ∣ m := fun h => hcop (Nat.dvd_trans h ⟨q, by rw [Nat.mul_comm]; exact hn_eq⟩)
      rw [hn_eq, Int.natCast_mul, legendre_mul hp hpodd,
          jacobi_mul_prime (p : Int) hq_pr hq_odd hm_odd]
      have hrearr : (legendre (q : Int) p * legendre (m : Int) p) *
          (legendre (p : Int) q * jacobi (p : Int) m) =
          (legendre (q : Int) p * legendre (p : Int) q) *
          (legendre (m : Int) p * jacobi (p : Int) m) := by
        rw [Int.mul_assoc, Int.mul_assoc]
        congr 1
        rw [← Int.mul_assoc (legendre (m : Int) p), Int.mul_comm (legendre (m : Int) p), Int.mul_assoc]
      rw [hrearr, quadratic_reciprocity hp hq_pr hpodd hq_odd hne_pq,
          ih m hm_lt hm_odd hndvd_pm]
      have : (q * m) % 4 = (q % 4 * (m % 4)) % 4 := Nat.mul_mod q m 4
      rw [this]
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
      rcases hp4 with h1 | h1 <;> rcases hq4 with h2 | h2 <;> rcases hm4 with h3 | h3 <;>
      simp [h1, h2, h3]

theorem jacobi_reciprocity {m n : Nat} (hm : m % 2 = 1) (hn : n % 2 = 1)
    (hcop : Nat.gcd m n = 1) :
    jacobi (m : Int) n * jacobi (n : Int) m =
    if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [jacobi_one, jacobi_one_left]
    · have hm3 : 3 ≤ m := by omega
      let p := minFac m
      have hp_pr : IsPrime p := minFac_prime (by omega)
      have hp_dvd : p ∣ m := minFac_dvd m
      have hp_odd : p % 2 = 1 := by
        by_cases h2 : p % 2 = 0
        · exfalso
          have hd2 : 2 ∣ m := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) hp_dvd
          have := Nat.mod_eq_zero_of_dvd hd2; omega
        · omega
      let m' := m / p
      have hm_eq : m = p * m' := (Nat.mul_div_cancel' hp_dvd).symm
      have hm'_lt : m' < m := Nat.div_lt_self (by omega) hp_pr.1
      have hm'_odd : m' % 2 = 1 := by
        have : (p * m') % 2 = 1 := by rw [← hm_eq]; exact hm
        rw [Nat.mul_mod, hp_odd] at this; omega
      have hndvd_pn : ¬ p ∣ n := by
        intro hpn
        have hd : p ∣ Nat.gcd m n := Nat.dvd_gcd hp_dvd hpn
        rw [hcop] at hd
        have := Nat.le_of_dvd (by omega) hd
        have := hp_pr.1; omega
      have hcop' : Nat.gcd m' n = 1 := by
        have hd : Nat.gcd m' n ∣ Nat.gcd m n :=
          Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left m' n) ⟨p, by rw [Nat.mul_comm]; exact hm_eq⟩)
                      (Nat.gcd_dvd_right m' n)
        rw [hcop] at hd
        exact Nat.eq_one_of_dvd_one hd
      rw [hm_eq, Int.natCast_mul, jacobi_mul_left (p : Int) (m' : Int) hn,
          jacobi_mul_prime (n : Int) hp_pr hp_odd hm'_odd]
      rw [int_mul4_swap, jacobi_reciprocity_prime_nat hp_pr hp_odd hn hndvd_pn,
          ih m' hm'_lt hm'_odd hcop']
      have : (p * m') % 4 = (p % 4 * (m' % 4)) % 4 := Nat.mul_mod p m' 4
      rw [this]
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hm'4 : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
      have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases hp4 with h1 | h1 <;> rcases hm'4 with h2 | h2 <;> rcases hn4 with h3 | h3 <;>
      simp [h1, h2, h3]

end Erdos677
