namespace ZeilbergerUnfairBet

/-!
# The most unfair bets in Litt's game

For an alphabet of size `q ≥ 2` and word length `l ≥ 2`, define the correlation
number `corr q l u v = ∑_{s=1}^{l-1} 1[u[s..] = v[..l-s]] · q^{l-s}`
(so `θ_{uv} = q^{-l} · corr q l u v` in Janson-Nica-Segert, arXiv:2503.19035).

By Theorem 1.1 and eq. (4.19) of Janson-Nica-Segert, for distinct words `A, B`
(excluding the exact-tie exceptions), the asymptotic bias of Litt's game is
proportional to `|θ_{BB} - θ_{AA}| / √(1 + θ_{AA} + θ_{BB} - θ_{AB} - θ_{BA})`,
whose square multiplied by `q^l` equals
  `(corr q l B B - corr q l A A)^2 / denomInt q l A B`
where `denomInt q l A B = q^l + corr A A + corr B B - corr A B - corr B A`.

This module proves, for all `q ≥ 2` and `l ≥ 2` and without Mathlib:
1. `zeilberger_most_unfair_bet`: `denomInt > 0` and
   `q^l · (corr B B - corr A A)^2 ≤ cMax^2 · denomInt`.
2. `zeilberger_most_unfair_bet_eq_iff`: equality holds iff `(A, B)` is
   `(c^{l-1} d, c^l)` or `(d c^{l-1}, c^l)` for distinct letters `c ≠ d`.
3. `zeilberger_full_alphabet_bound` & `full_alphabet_extremal_attains`:
   for `l ≥ q`, when `A` and `B` together use all `q` letters, the sharp maximum
   is attained by `(c^{l-q+1} d_1 ... d_{q-1}, c^l)`.
-/

/-! ### Tiny pure-Lean algebraic helpers (no Mathlib) -/

theorem nat_sq_le_sq {a b : Nat} (h : a ≤ b) : a * a ≤ b * b :=
  Nat.mul_le_mul h h

theorem nat_sq_lt_sq {a b : Nat} (h : a < b) : a * a < b * b := by
  have h1 : a * a ≤ a * b := Nat.mul_le_mul_left a (Nat.le_of_lt h)
  have h2 : a * b < b * b := Nat.mul_lt_mul_of_pos_right h (by omega)
  omega

theorem int_sq_eq_mul (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_one]

theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x ^ 2 := by
  rw [int_sq_eq_mul]
  cases x with
  | ofNat n => exact Int.ofNat_le.mpr (Nat.zero_le (n * n))
  | negSucc n =>
    have : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [this]; exact Int.ofNat_le.mpr (Nat.zero_le ((n + 1) * (n + 1)))

theorem int_nat_sq_le {a b : Nat} (h : a ≤ b) :
    ((a : Int) ^ 2) ≤ ((b : Int) ^ 2) := by
  rw [int_sq_eq_mul, int_sq_eq_mul]
  exact_mod_cast nat_sq_le_sq h

theorem int_nat_sq_lt {a b : Nat} (h : a < b) :
    ((a : Int) ^ 2) < ((b : Int) ^ 2) := by
  rw [int_sq_eq_mul, int_sq_eq_mul]
  exact_mod_cast nat_sq_lt_sq h

theorem int_ofNat_sub_eq {a b : Nat} (h : a ≤ b) :
    (b : Int) - (a : Int) = ((b - a : Nat) : Int) := by
  omega

theorem int_mul_le_mul_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ c) (h2 : b ≤ d) :
    a * b ≤ c * d := by
  have hc : 0 ≤ c := by omega
  have t1 : a * b ≤ a * d := Int.mul_le_mul_of_nonneg_left h2 ha
  have t2 : a * d ≤ c * d := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  exact Int.le_trans t1 t2

theorem int_mul_lt_mul_of_pos_right {a b c : Int} (h : a < b) (hc : 0 < c) :
    a * c < b * c :=
  Int.mul_lt_mul_of_pos_right h hc

theorem int_mul_lt_mul_of_pos_left {a b c : Int} (ha : 0 < a) (h : b < c) :
    a * b < a * c :=
  Int.mul_lt_mul_of_pos_left h ha

theorem nat_pow_mul_split (q l k : Nat) (hk : k ≤ l) :
    q ^ l = q ^ k * q ^ (l - k) := by
  rw [← Nat.pow_add]
  congr 1
  omega

theorem nat_sub_mul_succ (q : Nat) (hq : 1 ≤ q) :
    (q + 1) * (q - 1) = q ^ 2 - 1 := by
  have hsq : q ^ 2 = q * q := Nat.pow_two q
  rw [hsq]
  have h1 : (q + 1) * (q - 1) = q * (q - 1) + (q - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : q * (q - 1) + q = q * q := by
    have := Nat.mul_add q (q - 1) 1
    rw [Nat.sub_add_cancel hq, Nat.mul_one] at this
    exact this.symm
  omega

/-! ### Core definitions -/

def hasShiftAux {l q : Nat} (u v : Fin l → Fin q) (s : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    hasShiftAux u v s i &&
      if h1 : s + i < l then
        if h2 : i < l then
          decide (u ⟨s + i, h1⟩ = v ⟨i, h2⟩)
        else true
      else true

def hasShift {l q : Nat} (u v : Fin l → Fin q) (s : Nat) : Bool :=
  if 1 ≤ s && s < l then hasShiftAux u v s (l - s) else false

theorem hasShiftAux_true_iff {l q : Nat} (u v : Fin l → Fin q) (s k : Nat) :
    hasShiftAux u v s k = true ↔
      ∀ i : Nat, i < k → (h1 : s + i < l) → (h2 : i < l) → u ⟨s + i, h1⟩ = v ⟨i, h2⟩ := by
  induction k with
  | zero =>
    simp [hasShiftAux]
  | succ k ih =>
    unfold hasShiftAux
    simp only [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hprev, hlast⟩ i hi h1 h2
      by_cases hik : i < k
      · exact hprev i hik h1 h2
      · have heq : i = k := by omega
        subst heq
        simp only [h1, h2, dite_true, decide_eq_true_eq] at hlast
        exact hlast
    · intro h
      refine ⟨fun i hi h1 h2 => h i (by omega) h1 h2, ?_⟩
      by_cases h1 : s + k < l
      · by_cases h2 : k < l
        · simp only [h1, h2, dite_true, decide_eq_true_eq]
          exact h k (by omega) h1 h2
        · simp [h1, h2]
      · simp [h1]

theorem hasShift_true_iff {l q : Nat} (u v : Fin l → Fin q) (s : Nat) :
    hasShift u v s = true ↔
      1 ≤ s ∧ s < l ∧ ∀ i : Nat, (h1 : s + i < l) → (h2 : i < l) → u ⟨s + i, h1⟩ = v ⟨i, h2⟩ := by
  unfold hasShift
  by_cases h : 1 ≤ s && s < l
  · simp only [h, ite_true, hasShiftAux_true_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    constructor
    · intro ha
      exact ⟨h.1, h.2, fun i h1 h2 => ha i (by omega) h1 h2⟩
    · rintro ⟨_, _, ha⟩ i _ h1 h2
      exact ha i h1 h2
  · simp only [h, Bool.false_eq_true, false_iff, ite_false]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro ⟨h1, h2, _⟩
    exact h ⟨h1, h2⟩

theorem hasShift_false_of_witness {l q : Nat} (u v : Fin l → Fin q) (s i : Nat)
    (h1 : s + i < l) (h2 : i < l) (hne : u ⟨s + i, h1⟩ ≠ v ⟨i, h2⟩) :
    hasShift u v s = false := by
  cases hs : hasShift u v s
  · rfl
  · exfalso
    have ⟨_, _, h⟩ := (hasShift_true_iff u v s).mp hs
    exact hne (h i h1 h2)

/-- Integer correlation sum `∑_{s=1}^{n} 1[hasShift u v s] · q^{l-s}`. -/
def corrAux (q l : Nat) (u v : Fin l → Fin q) : Nat → Nat
  | 0 => 0
  | s + 1 => corrAux q l u v s + if hasShift u v (s + 1) then q ^ (l - (s + 1)) else 0

theorem corrAux_zero (q l : Nat) (u v : Fin l → Fin q) : corrAux q l u v 0 = 0 := rfl

theorem corrAux_succ (q l : Nat) (u v : Fin l → Fin q) (s : Nat) :
    corrAux q l u v (s + 1) =
      corrAux q l u v s + if hasShift u v (s + 1) then q ^ (l - (s + 1)) else 0 := rfl

def corr (q l : Nat) (u v : Fin l → Fin q) : Nat :=
  corrAux q l u v (l - 1)

/-- `tailSum q k = ∑_{j=1}^{k} q^j`. -/
def tailSum (q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tailSum q k + q ^ (k + 1)

theorem tailSum_zero (q : Nat) : tailSum q 0 = 0 := rfl

theorem tailSum_succ (q k : Nat) : tailSum q (k + 1) = tailSum q k + q ^ (k + 1) := rfl

theorem tailSum_step_desc (q l n : Nat) (hn : n + 1 < l) :
    tailSum q (l - 1 - n) = tailSum q (l - 1 - (n + 1)) + q ^ (l - (n + 1)) := by
  have h1 : l - 1 - n = (l - 1 - (n + 1)) + 1 := by omega
  have h2 : (l - 1 - (n + 1)) + 1 = l - (n + 1) := by omega
  rw [h1, tailSum_succ, h2]

/-- `cMax q l = ∑_{j=1}^{l-1} q^j`. -/
def cMax (q l : Nat) : Nat :=
  tailSum q (l - 1)

theorem cMax_eq_tailSum (q l : Nat) : cMax q l = tailSum q (l - 1) := rfl

/-- Scaled variance denominator `q^l + corr A A + corr B B - corr A B - corr B A`. -/
def denomInt (q l : Nat) (A B : Fin l → Fin q) : Int :=
  (q ^ l : Int) + corr q l A A + corr q l B B - corr q l A B - corr q l B A

/-- Predicate: word `B` is constant. -/
def isConst {l q : Nat} (B : Fin l → Fin q) : Prop :=
  ∀ i j : Fin l, B i = B j

/-- Reversal of a word. -/
def revWord {l q : Nat} (u : Fin l → Fin q) : Fin l → Fin q :=
  fun i => u ⟨l - 1 - i.val, by omega⟩

/-- Extremal pairs `(c^{l-1} d, c^l)` and `(d c^{l-1}, c^l)` for distinct `c ≠ d`. -/
def isExtremalPair (l q : Nat) (hl : 2 ≤ l) (A B : Fin l → Fin q) : Prop :=
  ∃ c d : Fin q, c ≠ d ∧ (∀ i : Fin l, B i = c) ∧
    (((∀ i : Fin l, i.val < l - 1 → A i = c) ∧ A ⟨l - 1, by omega⟩ = d) ∨
     (A ⟨0, by omega⟩ = d ∧ (∀ i : Fin l, 0 < i.val → A i = c)))

/-- Full-alphabet denominator `dFull q l = q^l + cMax q l - tailSum q (l - q + 1)`. -/
def dFull (q l : Nat) : Int :=
  (q ^ l : Int) + cMax q l - tailSum q (l - q + 1)

/-! ### Elementary `tailSum` identities -/

theorem tailSum_mono (q : Nat) {a b : Nat} (h : a ≤ b) : tailSum q a ≤ tailSum q b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have := ih hlt; rw [tailSum_succ]; omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

theorem tailSum_strict_mono {q : Nat} (hq : 1 ≤ q) {a b : Nat} (h : a < b) :
    tailSum q a < tailSum q b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hpow : 0 < q ^ (b + 1) := Nat.pow_pos (by omega)
    rw [tailSum_succ]
    by_cases hab : a = b
    · subst hab; omega
    · have := ih (by omega); omega

theorem tailSum_telescope {q : Nat} (hq : 1 ≤ q) (k : Nat) :
    (q - 1) * tailSum q k + q = q ^ (k + 1) := by
  induction k with
  | zero =>
    rw [tailSum_zero, Nat.mul_zero, Nat.zero_add, Nat.pow_one]
  | succ k ih =>
    rw [tailSum_succ, Nat.mul_add]
    have hmul : (q - 1) * q ^ (k + 1) + q ^ (k + 1) = q * q ^ (k + 1) := by
      have h1 : (q - 1 + 1) * q ^ (k + 1) = q * q ^ (k + 1) := by
        rw [Nat.sub_add_cancel hq]
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    have hpow : q ^ (k + 2) = q * q ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega

theorem tailSum_lt_pow {q : Nat} (hq : 2 ≤ q) (k : Nat) : tailSum q k < q ^ (k + 1) := by
  have h := tailSum_telescope (q := q) (by omega) k
  have hle : tailSum q k ≤ (q - 1) * tailSum q k :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem cMax_telescope {q l : Nat} (hq : 1 ≤ q) (hl : 1 ≤ l) :
    (q - 1) * cMax q l + q = q ^ l := by
  have h := tailSum_telescope hq (l - 1)
  have heq : l - 1 + 1 = l := by omega
  rwa [heq] at h

theorem cMax_pos {q l : Nat} (hq : 1 ≤ q) (hl : 2 ≤ l) : 0 < cMax q l := by
  have h1 : tailSum q 1 ≤ cMax q l := tailSum_mono q (by omega)
  have h2 : tailSum q 1 = q := by rw [tailSum_succ, tailSum_zero, Nat.zero_add, Nat.pow_one]
  omega

theorem cMax_lt_pow {q l : Nat} (hq : 2 ≤ q) (hl : 1 ≤ l) : cMax q l < q ^ l := by
  have h := tailSum_lt_pow hq (l - 1)
  have heq : l - 1 + 1 = l := by omega
  rwa [heq] at h

/-! ### `corrAux` general bounds -/

theorem corrAux_mono (q l : Nat) (u v : Fin l → Fin q) {n m : Nat} (h : n ≤ m) :
    corrAux q l u v n ≤ corrAux q l u v m := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ m ih =>
    by_cases hnm : n ≤ m
    · have := ih hnm; rw [corrAux_succ]; omega
    · have : n = m + 1 := by omega
      subst this; exact Nat.le_refl _

theorem corrAux_eq_zero_of_all_false {q l : Nat} (u v : Fin l → Fin q) (n : Nat)
    (hf : ∀ s : Nat, 1 ≤ s → s ≤ n → hasShift u v s = false) :
    corrAux q l u v n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [corrAux_succ, ih (fun s h1 h2 => hf s h1 (by omega)), hf (n + 1) (by omega) (by omega)]
    rfl

theorem corr_eq_zero_of_all_false {q l : Nat} (u v : Fin l → Fin q)
    (hf : ∀ s : Nat, 1 ≤ s → s < l → hasShift u v s = false) :
    corr q l u v = 0 :=
  corrAux_eq_zero_of_all_false u v (l - 1) (fun s h1 h2 => hf s h1 (by omega))

theorem corrAux_le_tailSum_of_zero_prefix {q l : Nat} (u v : Fin l → Fin q)
    (n : Nat) (hn : n < l) (k : Nat) (hk : k ≤ n)
    (hzero : ∀ s : Nat, 1 ≤ s → s ≤ k → hasShift u v s = false) :
    corrAux q l u v n + tailSum q (l - 1 - n) ≤ tailSum q (l - 1 - k) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this; rw [corrAux_zero, Nat.zero_add]
    exact Nat.le_refl _
  | succ n ih =>
    by_cases hnk : n + 1 ≤ k
    · have hz := corrAux_eq_zero_of_all_false u v (n + 1) (fun s h1 h2 => hzero s h1 (by omega))
      rw [hz, Nat.zero_add]
      exact tailSum_mono q (by omega)
    · have hprev := ih (by omega) (by omega)
      have hstep := tailSum_step_desc q l n hn
      rw [corrAux_succ]
      split <;> omega

theorem corr_le_tailSum_of_zero_prefix {q l : Nat} (hl : 1 ≤ l) (u v : Fin l → Fin q)
    (k : Nat) (hk : k ≤ l - 1)
    (hzero : ∀ s : Nat, 1 ≤ s → s ≤ k → hasShift u v s = false) :
    corr q l u v ≤ tailSum q (l - 1 - k) := by
  have h := corrAux_le_tailSum_of_zero_prefix u v (l - 1) (by omega) k hk hzero
  have hz : l - 1 - (l - 1) = 0 := by omega
  rw [hz, tailSum_zero, Nat.add_zero] at h
  exact h

theorem corr_le_cMax (q l : Nat) (u v : Fin l → Fin q) :
    corr q l u v ≤ cMax q l := by
  by_cases hl : 1 ≤ l
  · have h := corr_le_tailSum_of_zero_prefix hl u v 0 (by omega) (fun s h1 h2 => by omega)
    simpa [cMax] using h
  · have hz : l - 1 = 0 := by omega
    simp [corr, hz, corrAux_zero]

theorem corrAux_le_of_missing_one {q l : Nat} (u v : Fin l → Fin q) (n s0 : Nat)
    (hn : n < l) (hs0 : 1 ≤ s0) (hs0n : s0 ≤ n) (hf : hasShift u v s0 = false) :
    corrAux q l u v n + tailSum q (l - 1 - n) + q ^ (l - s0) ≤ cMax q l := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep := tailSum_step_desc q l n hn
    rw [corrAux_succ]
    by_cases heq : s0 = n + 1
    · subst heq
      have hpref := corrAux_le_tailSum_of_zero_prefix u v n (by omega) 0 (by omega)
        (fun s h1 h2 => by omega)
      simp only [Nat.sub_zero, ← cMax_eq_tailSum] at hpref
      rw [hf]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      omega
    · have hprev := ih (by omega) (by omega)
      split <;> omega

theorem corr_le_cMax_sub_pow {q l : Nat} (u v : Fin l → Fin q) (s0 : Nat)
    (hs0 : 1 ≤ s0) (hs0l : s0 < l) (hf : hasShift u v s0 = false) :
    corr q l u v + q ^ (l - s0) ≤ cMax q l := by
  have h := corrAux_le_of_missing_one u v (l - 1) s0 (by omega) hs0 (by omega) hf
  have hz : l - 1 - (l - 1) = 0 := by omega
  rw [hz, tailSum_zero, Nat.add_zero] at h
  exact h

theorem corr_le_cMax_sub_two {q l : Nat} (u v : Fin l → Fin q) (s1 s2 : Nat)
    (hs1 : 1 ≤ s1) (hs12 : s1 < s2) (hs2l : s2 < l)
    (hf1 : hasShift u v s1 = false) (hf2 : hasShift u v s2 = false) :
    corr q l u v + q ^ (l - s1) + q ^ (l - s2) ≤ cMax q l := by
  have haux : ∀ n : Nat, n < l → s2 ≤ n →
      corrAux q l u v n + tailSum q (l - 1 - n) + q ^ (l - s1) + q ^ (l - s2) ≤ cMax q l := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro hn hle
      have hstep := tailSum_step_desc q l n hn
      rw [corrAux_succ]
      by_cases heq : s2 = n + 1
      · subst heq
        have hprev := corrAux_le_of_missing_one u v n s1 (by omega) hs1 (by omega) hf1
        rw [hf2]
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        omega
      · have hprev := ih (by omega) (by omega)
        split <;> omega
  have h := haux (l - 1) (by omega) (by omega)
  have hz : l - 1 - (l - 1) = 0 := by omega
  rw [hz, tailSum_zero, Nat.add_zero] at h
  exact h

theorem corr_eq_tailSum_of_threshold {q l : Nat} (u v : Fin l → Fin q) (m : Nat) (hm : m < l)
    (hiff : ∀ s : Nat, 1 ≤ s → s < l → (hasShift u v s = true ↔ l - m ≤ s)) :
    corr q l u v = tailSum q m := by
  have haux : ∀ n : Nat, n < l →
      (n + 1 < l - m → corrAux q l u v n = 0) ∧
      (l - m ≤ n + 1 → corrAux q l u v n + tailSum q (l - 1 - n) = tailSum q m) := by
    intro n
    induction n with
    | zero =>
      intro _
      constructor
      · intro _; rfl
      · intro hge
        have hm' : l - 1 - 0 = m := by omega
        rw [corrAux_zero, Nat.zero_add, hm']
    | succ n ih =>
      intro hn
      have ⟨ih1, ih2⟩ := ih (by omega)
      have hiff_n := hiff (n + 1) (by omega) hn
      constructor
      · intro hlt
        have hf : hasShift u v (n + 1) = false := by
          cases h : hasShift u v (n + 1)
          · rfl
          · have := hiff_n.mp h; omega
        rw [corrAux_succ, ih1 (by omega), hf]
        rfl
      · intro hge
        rw [corrAux_succ]
        by_cases heq : n + 1 < l - m
        · have hf : hasShift u v (n + 1) = false := by
            cases h : hasShift u v (n + 1)
            · rfl
            · have := hiff_n.mp h; omega
          rw [ih1 heq, hf]
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.zero_add]
          have : l - 1 - (n + 1) = m := by omega
          rw [this]
        · have ht : hasShift u v (n + 1) = true := hiff_n.mpr (by omega)
          have hstep := tailSum_step_desc q l n hn
          have hprev := ih2 (by omega)
          rw [ht]
          simp only [ite_true]
          omega
  by_cases hl : 1 ≤ l
  · have ⟨_, h2⟩ := haux (l - 1) (by omega)
    have h := h2 (by omega)
    have hz : l - 1 - (l - 1) = 0 := by omega
    rw [hz, tailSum_zero, Nat.add_zero] at h
    exact h
  · omega

theorem corr_ge_tailSum_of_suffix {q l : Nat} (u v : Fin l → Fin q) (m : Nat) (hm : m < l)
    (hsuf : ∀ s : Nat, 1 ≤ s → s < l → l - m ≤ s → hasShift u v s = true) :
    tailSum q m ≤ corr q l u v := by
  have haux : ∀ n : Nat, n < l →
      l - m ≤ n + 1 → tailSum q m ≤ corrAux q l u v n + tailSum q (l - 1 - n) := by
    intro n
    induction n with
    | zero =>
      intro _ hge
      have hm' : l - 1 = m := by omega
      rw [corrAux_zero, Nat.zero_add, hm']
      exact Nat.le_refl _
    | succ n ih =>
      intro hn hge
      rw [corrAux_succ]
      by_cases hlt : n + 1 < l - m
      · have heq : l - 1 - (n + 1) = m := by omega
        rw [heq]; omega
      · have ht : hasShift u v (n + 1) = true := hsuf (n + 1) (by omega) hn (by omega)
        have hstep := tailSum_step_desc q l n hn
        have hprev := ih (by omega) (by omega)
        rw [ht]
        simp only [ite_true]
        omega
  by_cases hl : 1 ≤ l
  · have h := haux (l - 1) (by omega) (by omega)
    have hz : l - 1 - (l - 1) = 0 := by omega
    rw [hz, tailSum_zero, Nat.add_zero] at h
    exact h
  · omega

theorem corr_two_even {l : Nat} (u v : Fin l → Fin 2) : 2 ∣ corr 2 l u v := by
  have haux : ∀ n : Nat, n < l → 2 ∣ corrAux 2 l u v n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0, rfl⟩
    | succ n ih =>
      intro hn
      have ⟨k, hk⟩ := ih (by omega)
      rw [corrAux_succ]
      split
      · have hpow : 2 ∣ 2 ^ (l - (n + 1)) := by
          have : l - (n + 1) = (l - (n + 1) - 1) + 1 := by omega
          rw [this, Nat.pow_succ]
          exact ⟨2 ^ (l - (n + 1) - 1), by omega⟩
        rcases hpow with ⟨j, hj⟩
        exact ⟨k + j, by omega⟩
      · exact ⟨k, by omega⟩
  by_cases hl : 1 ≤ l
  · exact haux (l - 1) (by omega)
  · have hz : l - 1 = 0 := by omega
    simp [corr, hz, corrAux_zero]

/-! ### Shift composition & reversal symmetry -/

theorem shift_add_self {l q : Nat} (A B : Fin l → Fin q) {s1 s2 : Nat}
    (h1 : hasShift A B s1 = true) (h2 : hasShift B A s2 = true) (hsum : s1 + s2 < l) :
    hasShift A A (s1 + s2) = true ∧ hasShift B B (s1 + s2) = true := by
  have ⟨hs1_lo, hs1_hi, hA⟩ := (hasShift_true_iff A B s1).mp h1
  have ⟨hs2_lo, hs2_hi, hB⟩ := (hasShift_true_iff B A s2).mp h2
  constructor
  · apply (hasShift_true_iff A A (s1 + s2)).mpr
    refine ⟨by omega, hsum, fun i hi1 hi2 => ?_⟩
    have e1 := hA (s2 + i) (by omega) (by omega)
    have e2 := hB i (by omega) hi2
    have hidx : (⟨s1 + (s2 + i), by omega⟩ : Fin l) = ⟨s1 + s2 + i, hi1⟩ :=
      Fin.ext (by dsimp; omega)
    rw [← hidx, e1, e2]
  · apply (hasShift_true_iff B B (s1 + s2)).mpr
    refine ⟨by omega, hsum, fun i hi1 hi2 => ?_⟩
    have e1 := hB (s1 + i) (by omega) (by omega)
    have e2 := hA i (by omega) hi2
    have hidx : (⟨s2 + (s1 + i), by omega⟩ : Fin l) = ⟨s1 + s2 + i, hi1⟩ :=
      Fin.ext (by dsimp; omega)
    rw [← hidx, e1, e2]

theorem hasShift_revWord {l q : Nat} (u v : Fin l → Fin q) (s : Nat) :
    hasShift (revWord u) (revWord v) s = hasShift v u s := by
  have hiff : hasShift (revWord u) (revWord v) s = true ↔ hasShift v u s = true := by
    rw [hasShift_true_iff, hasShift_true_iff]
    constructor
    · rintro ⟨hs1, hs2, h⟩
      refine ⟨hs1, hs2, fun i h1 h2 => ?_⟩
      let j := l - 1 - (s + i)
      have hj1 : s + j < l := by omega
      have hj2 : j < l := by omega
      have eq := h j hj1 hj2
      unfold revWord at eq
      have idx1 : (⟨l - 1 - (s + j), by omega⟩ : Fin l) = ⟨i, h2⟩ := by apply Fin.ext; dsimp; omega
      have idx2 : (⟨l - 1 - j, by omega⟩ : Fin l) = ⟨s + i, h1⟩ := by apply Fin.ext; dsimp; omega
      rw [idx1, idx2] at eq
      exact eq.symm
    · rintro ⟨hs1, hs2, h⟩
      refine ⟨hs1, hs2, fun i h1 h2 => ?_⟩
      unfold revWord
      let j := l - 1 - (s + i)
      have hj1 : s + j < l := by omega
      have hj2 : j < l := by omega
      have eq := h j hj1 hj2
      have idx1 : (⟨l - 1 - (s + i), by omega⟩ : Fin l) = ⟨j, hj2⟩ := Fin.ext (by dsimp; try omega)
      have idx2 : (⟨l - 1 - i, by omega⟩ : Fin l) = ⟨s + j, hj1⟩ := by apply Fin.ext; dsimp; omega
      rw [idx1, idx2]
      exact eq.symm
  cases hL : hasShift (revWord u) (revWord v) s <;> cases hR : hasShift v u s
  · rfl
  · exact absurd (hiff.mpr hR) (by rw [hL]; decide)
  · exact absurd (hiff.mp hL) (by rw [hR]; decide)
  · rfl

theorem corr_revWord (q l : Nat) (u v : Fin l → Fin q) :
    corr q l (revWord u) (revWord v) = corr q l v u := by
  have haux : ∀ n : Nat, corrAux q l (revWord u) (revWord v) n = corrAux q l v u n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [corrAux_succ, corrAux_succ, ih, hasShift_revWord]
  exact haux (l - 1)

theorem denomInt_revWord (q l : Nat) (A B : Fin l → Fin q) :
    denomInt q l (revWord A) (revWord B) = denomInt q l A B := by
  unfold denomInt
  rw [corr_revWord q l A A, corr_revWord q l B B, corr_revWord q l A B, corr_revWord q l B A]
  omega

theorem not_isConst_revWord {l q : Nat} {B : Fin l → Fin q} (h : ¬ isConst B) :
    ¬ isConst (revWord B) := by
  intro hc
  apply h
  intro i j
  have eq := hc ⟨l - 1 - i.val, by omega⟩ ⟨l - 1 - j.val, by omega⟩
  unfold revWord at eq
  have hi : (⟨l - 1 - (l - 1 - i.val), by omega⟩ : Fin l) = i := by apply Fin.ext; dsimp; omega
  have hj : (⟨l - 1 - (l - 1 - j.val), by omega⟩ : Fin l) = j := by apply Fin.ext; dsimp; omega
  rwa [hi, hj] at eq

theorem corr_const_self {q l : Nat} (hl : 2 ≤ l) {B : Fin l → Fin q} (hB : isConst B) :
    corr q l B B = cMax q l := by
  apply corr_eq_tailSum_of_threshold B B (l - 1) (by omega)
  intro s hs1 hs2
  constructor
  · intro _; omega
  · intro _
    apply (hasShift_true_iff B B s).mpr
    exact ⟨hs1, hs2, fun i h1 h2 => hB _ _⟩

/-! ### Case 1: `B` is constant (`B = fun _ => c`) -/

theorem firstDiff_spec {l q : Nat} (A : Fin l → Fin q) (c : Fin q)
    (hex : ∃ i : Fin l, A i ≠ c) :
    ∃ p : Nat, p < l ∧ (∀ i : Nat, i < p → (h : i < l) → A ⟨i, h⟩ = c) ∧
      (∀ hp : p < l, A ⟨p, hp⟩ ≠ c) := by
  have haux : ∀ k : Nat, k ≤ l →
      (∃ i : Fin l, l - k ≤ i.val ∧ A i ≠ c) →
      ∃ p : Nat, l - k ≤ p ∧ p < l ∧
        (∀ i : Nat, l - k ≤ i → i < p → (h : i < l) → A ⟨i, h⟩ = c) ∧
        (∀ hp : p < l, A ⟨p, hp⟩ ≠ c) := by
    intro k
    induction k with
    | zero =>
      rintro _ ⟨i, hi, _⟩
      omega
    | succ k ih =>
      intro hk ⟨i, hi, hne⟩
      have hidx : l - (k + 1) < l := by omega
      by_cases heq : A ⟨l - (k + 1), hidx⟩ = c
      · have hex' : ∃ j : Fin l, l - k ≤ j.val ∧ A j ≠ c := by
          refine ⟨i, ?_, hne⟩
          by_cases hval : i.val = l - (k + 1)
          · exfalso
            have : i = ⟨l - (k + 1), hidx⟩ := by apply Fin.ext; dsimp; exact hval
            rw [this] at hne
            exact hne heq
          · omega
        rcases ih (by omega) hex' with ⟨p, hp1, hp2, hall, hpne⟩
        refine ⟨p, by omega, hp2, ?_, hpne⟩
        intro j hj1 hj2 hjl
        by_cases hjeq : j = l - (k + 1)
        · subst hjeq; exact heq
        · exact hall j (by omega) hj2 hjl
      · refine ⟨l - (k + 1), by omega, hidx, ?_, ?_⟩
        · intro j hj1 hj2 _; omega
        · intro _; exact heq
  rcases hex with ⟨i, hne⟩
  rcases haux l (Nat.le_refl _) ⟨i, by omega, hne⟩ with ⟨p, _, hp2, hall, hpne⟩
  exact ⟨p, hp2, fun j hj hjl => hall j (by omega) hj hjl, hpne⟩

theorem case1_const_B {q l : Nat} (hq : 2 ≤ q) (hl : 2 ≤ l)
    (A B : Fin l → Fin q) (hB : isConst B) (hgt : corr q l B B > corr q l A A) :
    ∃ p r : Nat, p < l ∧ r < l ∧
      corr q l B B = cMax q l ∧
      corr q l B A = tailSum q p ∧
      corr q l A B = tailSum q r ∧
      tailSum q (min p r) ≤ corr q l A A ∧
      (q ^ l : Int) ≤ denomInt q l A B ∧
      ((∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x)) →
        p ≤ l - q + 1 ∧ r ≤ l - q + 1) ∧
      (denomInt q l A B = (q ^ l : Int) ∧ corr q l A A = 0 → isExtremalPair l q hl A B) := by
  let c : Fin q := B ⟨0, by omega⟩
  have hBall : ∀ i : Fin l, B i = c := fun i => hB i ⟨0, by omega⟩
  have hcB : corr q l B B = cMax q l := corr_const_self hl hB
  have hAneB : ∃ i : Fin l, A i ≠ c := by
    exact Classical.byContradiction fun hall => by
      have hAB : ∀ i : Fin l, A i = c := fun i =>
        Classical.byContradiction fun h => hall ⟨i, h⟩
      have hcA : isConst A := fun i j => by rw [hAB i, hAB j]
      have hce : corr q l A A = cMax q l := corr_const_self hl hcA
      omega
  rcases firstDiff_spec A c hAneB with ⟨p, hp_lt, hp_eq, hp_ne⟩
  have hrev_ex : ∃ i : Fin l, revWord A i ≠ c := by
    rcases hAneB with ⟨i, hne⟩
    refine ⟨⟨l - 1 - i.val, by omega⟩, ?_⟩
    unfold revWord
    have idx : (⟨l - 1 - (l - 1 - i.val), by omega⟩ : Fin l) = i := by apply Fin.ext; dsimp; omega
    rwa [idx]
  rcases firstDiff_spec (revWord A) c hrev_ex with ⟨r, hr_lt, hr_eq, hr_ne⟩
  have hcBA : corr q l B A = tailSum q p := by
    apply corr_eq_tailSum_of_threshold B A p hp_lt
    intro s hs1 hs2
    rw [hasShift_true_iff]
    constructor
    · rintro ⟨_, _, h⟩
      exact Classical.byContradiction fun hlt => by
        have eq := h p (by omega) hp_lt
        rw [hBall] at eq
        exact hp_ne hp_lt eq.symm
    · intro hge
      refine ⟨hs1, hs2, fun i h1 h2 => ?_⟩
      rw [hBall]
      exact (hp_eq i (by omega) h2).symm
  have hcAB : corr q l A B = tailSum q r := by
    rw [← corr_revWord q l B A]
    apply corr_eq_tailSum_of_threshold (revWord B) (revWord A) r hr_lt
    intro s hs1 hs2
    rw [hasShift_true_iff]
    constructor
    · rintro ⟨_, _, h⟩
      exact Classical.byContradiction fun hlt => by
        have eq := h r (by omega) hr_lt
        unfold revWord at eq
        rw [hBall] at eq
        exact hr_ne hr_lt eq.symm
    · intro hge
      refine ⟨hs1, hs2, fun i h1 h2 => ?_⟩
      have heq := (hr_eq i (by omega) h2).symm
      unfold revWord
      rw [hBall]
      exact heq
  have hcAA_ge : tailSum q (min p r) ≤ corr q l A A := by
    apply corr_ge_tailSum_of_suffix A A (min p r) (by omega)
    intro s hs1 hs2 hge
    apply (hasShift_true_iff A A s).mpr
    refine ⟨hs1, hs2, fun i h1 h2 => ?_⟩
    have hpref : A ⟨i, h2⟩ = c := hp_eq i (by omega) h2
    have hsuf_r : revWord A ⟨l - 1 - (s + i), by omega⟩ = c := hr_eq _ (by omega) (by omega)
    unfold revWord at hsuf_r
    have idx : (⟨l - 1 - (l - 1 - (s + i)), by omega⟩ : Fin l) = ⟨s + i, h1⟩ := by apply Fin.ext; dsimp; omega
    rw [idx] at hsuf_r
    rw [hsuf_r, hpref]
  have hminmax : tailSum q p + tailSum q r = tailSum q (min p r) + tailSum q (max p r) := by
    by_cases hpr : p ≤ r
    · simp [Nat.min_eq_left hpr, Nat.max_eq_right hpr]
    · have hrp : r ≤ p := by omega
      simp [Nat.min_eq_right hrp, Nat.max_eq_left hrp, Nat.add_comm]
  have hmax_le : tailSum q (max p r) ≤ cMax q l := tailSum_mono q (by omega)
  have hden : (q ^ l : Int) ≤ denomInt q l A B := by
    unfold denomInt
    omega
  have hfull : (∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x)) →
      p ≤ l - q + 1 ∧ r ≤ l - q + 1 := by
    intro hcov
    have hcard_bound : ∀ (f : Fin l → Fin q) (m : Nat), m < l →
        (∀ i : Nat, i < m → (h : i < l) → f ⟨i, h⟩ = c) →
        (∀ x : Fin q, x ≠ c → ∃ i : Fin l, f i = x) →
        m ≤ l - q + 1 := by
      intro f m hm hprefix hsurj
      let tailVals : List (Fin q) := (List.range (l - m)).filterMap (fun k =>
        if hk : m + k < l then some (f ⟨m + k, hk⟩) else none)
      have hlen : tailVals.length ≤ l - m := by
        calc tailVals.length ≤ (List.range (l - m)).length := List.length_filterMap_le _ _
          _ = l - m := List.length_range
      have hall_in : ∀ x : Fin q, x ≠ c → x ∈ tailVals := by
        intro x hxc
        rcases hsurj x hxc with ⟨i, hi⟩
        have hge : m ≤ i.val :=
          Classical.byContradiction fun hlt => by
            have := hprefix i.val (by omega) i.isLt
            exact hxc (by rw [← hi, this])
        apply List.mem_filterMap.mpr
        refine ⟨i.val - m, List.mem_range.mpr (by omega), ?_⟩
        have hmk : m + (i.val - m) < l := by omega
        simp only [hmk, dite_true, Option.some.injEq]
        have : (⟨m + (i.val - m), hmk⟩ : Fin l) = i := by apply Fin.ext; dsimp; omega
        rw [this, hi]
      let allOther : List (Fin q) := (List.finRange q).filter (fun x => decide (x ≠ c))
      have hsub : ∀ x ∈ allOther, x ∈ tailVals := by
        intro x hx
        have hne : x ≠ c := by
          have := (List.mem_filter.mp hx).2
          simpa using this
        exact hall_in x hne
      have hnodup : allOther.Nodup := (List.nodup_finRange q).filter _
      have hle_len : allOther.length ≤ tailVals.length := by
        have haux : ∀ (xs ys : List (Fin q)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
            xs.length ≤ ys.length := by
          intro xs
          induction xs with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons a as ih =>
            intro ys hnd hsub
            rw [List.nodup_cons] at hnd
            have ha_in : a ∈ ys := hsub a (List.mem_cons_self ..)
            have hsub' : ∀ x ∈ as, x ∈ ys.erase a := by
              intro x hx
              have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
              exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
            have h1 := ih (ys.erase a) hnd.2 hsub'
            have h2 : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha_in
            have hpos : 0 < ys.length := List.length_pos_of_mem ha_in
            simp only [List.length_cons]
            omega
        exact haux allOther tailVals hnodup hsub
      have hother_len : allOther.length = q - 1 := by
        have hc_mem : c ∈ List.finRange q := List.mem_finRange c
        have hlen_cons : ∀ (xs : List (Fin q)), xs.Nodup → c ∈ xs →
            (xs.filter (fun x => decide (x ≠ c))).length + 1 = xs.length := by
          intro xs
          induction xs with
          | nil => intro _ hc; cases hc
          | cons a as ih =>
            intro hnd hc
            rw [List.nodup_cons] at hnd
            rw [List.filter_cons]
            by_cases hac : a = c
            · subst hac
              have hnot : c ∉ as := hnd.1
              have hfilt : as.filter (fun x => decide (x ≠ c)) = as := by
                apply List.filter_eq_self.mpr
                intro x hx
                simp [show x ≠ c from fun h => hnot (h ▸ hx)]
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
                         hfilt, List.length_cons]
            · have hc' : c ∈ as := by
                cases List.mem_cons.mp hc with
                | inl h => exact absurd h.symm hac
                | inr h => exact h
              have := ih hnd.2 hc'
              simp only [ne_eq, hac, not_false_eq_true, decide_true, ite_true, List.length_cons]
              exact congrArg (· + 1) this
        have := hlen_cons (List.finRange q) (List.nodup_finRange q) hc_mem
        rw [List.length_finRange] at this
        change ((List.finRange q).filter (fun x => decide (x ≠ c))).length = q - 1
        omega
      omega
    have hsurjA : ∀ x : Fin q, x ≠ c → ∃ i : Fin l, A i = x := by
      intro x hxc
      rcases hcov x with h1 | ⟨i, hi⟩
      · exact h1
      · exfalso; rw [hBall] at hi; exact hxc hi.symm
    have hsurjR : ∀ x : Fin q, x ≠ c → ∃ i : Fin l, revWord A i = x := by
      intro x hxc
      rcases hsurjA x hxc with ⟨i, hi⟩
      refine ⟨⟨l - 1 - i.val, by omega⟩, ?_⟩
      unfold revWord
      have idx : (⟨l - 1 - (l - 1 - i.val), by omega⟩ : Fin l) = i := by apply Fin.ext; dsimp; omega
      rwa [idx]
    exact ⟨hcard_bound A p hp_lt hp_eq hsurjA, hcard_bound (revWord A) r hr_lt hr_eq hsurjR⟩
  have heq_char : denomInt q l A B = (q ^ l : Int) ∧ corr q l A A = 0 →
      isExtremalPair l q hl A B := by
    rintro ⟨hden_eq, hAA_zero⟩
    have hmin_zero : min p r = 0 :=
      Classical.byContradiction fun hne => by
        have h1 : tailSum q 1 ≤ tailSum q (min p r) := tailSum_mono q (by omega)
        have h2 : tailSum q 1 = q := by rw [tailSum_succ, tailSum_zero, Nat.zero_add, Nat.pow_one]
        omega
    have hmax_eq : tailSum q (max p r) = tailSum q (l - 1) := by
      rw [← cMax_eq_tailSum]
      unfold denomInt at hden_eq
      have : tailSum q (min p r) = 0 := by rw [hmin_zero]; rfl
      omega
    have hmax_val : max p r = l - 1 :=
      Classical.byContradiction fun hne => by
        by_cases hlt : max p r < l - 1
        · have := tailSum_strict_mono (q := q) (by omega) hlt; omega
        · have := tailSum_strict_mono (q := q) (by omega) (show l - 1 < max p r by omega); omega
    refine ⟨c, ?_⟩
    by_cases hpr : p = l - 1
    · refine ⟨A ⟨l - 1, by omega⟩, ?_, hBall, Or.inl ⟨?_, rfl⟩⟩
      · intro heq
        have hne := hp_ne hp_lt
        have idx : (⟨p, hp_lt⟩ : Fin l) = ⟨l - 1, by omega⟩ := by apply Fin.ext; dsimp; exact hpr
        rw [idx] at hne
        exact hne heq.symm
      · intro i hi; exact hp_eq i.val (by omega) i.isLt
    · have hrl : r = l - 1 := by omega
      refine ⟨A ⟨0, by omega⟩, ?_, hBall, Or.inr ⟨rfl, ?_⟩⟩
      · intro heq
        have hne := hr_ne hr_lt
        unfold revWord at hne
        have idx : (⟨l - 1 - r, by omega⟩ : Fin l) = ⟨0, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [idx] at hne
        exact hne heq.symm
      · intro i hi
        have hr0 := hr_eq (l - 1 - i.val) (by omega) (by omega)
        unfold revWord at hr0
        have idx : (⟨l - 1 - (l - 1 - i.val), by omega⟩ : Fin l) = i := by apply Fin.ext; dsimp; omega
        rwa [idx] at hr0
  exact ⟨p, r, hp_lt, hr_lt, hcB, hcBA, hcAB, hcAA_ge, hden, hfull, heq_char⟩

/-! ### Case 2: `B` is non-constant -/

theorem nonconst_hasShift_one_false {l q : Nat} (hl : 2 ≤ l) {B : Fin l → Fin q}
    (hB : ¬ isConst B) : hasShift B B 1 = false := by
  cases hs : hasShift B B 1
  · rfl
  · exfalso; apply hB
    have ⟨_, _, h⟩ := (hasShift_true_iff B B 1).mp hs
    have h0 : ∀ i : Nat, (hi : i < l) → B ⟨i, hi⟩ = B ⟨0, by omega⟩ := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have e := h i (by omega) (by omega)
        have idx : (⟨1 + i, by omega⟩ : Fin l) = ⟨i + 1, hi⟩ := by apply Fin.ext; dsimp; omega
        rw [idx] at e
        rw [e, ih (by omega)]
    intro i j
    rw [h0 i.val i.isLt, h0 j.val j.isLt]

theorem corrAux_even_bound {q l : Nat} (hq : 2 ≤ q) (u : Fin l → Fin q)
    (hodd : ∀ s : Nat, 1 ≤ s → s < l → s % 2 = 1 → hasShift u u s = false)
    (n : Nat) (hn : n < l) :
    (q ^ 2 - 1) * corrAux q l u u n + (if n % 2 = 0 then q ^ (l - n) else q ^ (l - n + 1)) ≤ q ^ l := by
  induction n with
  | zero => rw [corrAux_zero, Nat.mul_zero, Nat.zero_add]; simp
  | succ n ih =>
    have hprev := ih (by omega)
    rw [corrAux_succ]
    by_cases he : n % 2 = 0
    · have hno : (n + 1) % 2 = 1 := by omega
      have hf : hasShift u u (n + 1) = false := hodd (n + 1) (by omega) hn hno
      have hsub : l - (n + 1) + 1 = l - n := by omega
      simp only [hf, Bool.false_eq_true, ite_false, Nat.add_zero, he, hno,
                 show (1 : Nat) ≠ 0 by omega, ite_true, ite_false, hsub] at hprev ⊢
      exact hprev
    · have he1 : (n + 1) % 2 = 0 := by omega
      have hpow : q ^ (l - n + 1) = (q ^ 2 - 1) * q ^ (l - (n + 1)) + q ^ (l - (n + 1)) := by
        have h1 : l - n + 1 = (l - (n + 1)) + 2 := by omega
        rw [h1, Nat.pow_add, Nat.mul_comm (q ^ (l - (n + 1))) (q ^ 2)]
        have hq2 : 1 ≤ q ^ 2 := Nat.pow_pos (by omega)
        have hadd := Nat.add_mul (q ^ 2 - 1) 1 (q ^ (l - (n + 1)))
        rw [Nat.sub_add_cancel hq2, Nat.one_mul] at hadd
        exact hadd
      simp only [he, ite_false, he1, ite_true] at hprev ⊢
      rw [hpow] at hprev
      split
      · rw [Nat.mul_add, Nat.add_assoc]
        exact hprev
      · rw [Nat.add_zero]
        have hle : (q ^ 2 - 1) * corrAux q l u u n + q ^ (l - (n + 1)) ≤
            (q ^ 2 - 1) * corrAux q l u u n + ((q ^ 2 - 1) * q ^ (l - (n + 1)) + q ^ (l - (n + 1))) := by omega
        exact Nat.le_trans hle hprev

theorem nonconst_corr_bound {q l : Nat} (hq : 2 ≤ q) (hl : 3 ≤ l) {B : Fin l → Fin q}
    (hB : ¬ isConst B) : (q ^ 2 - 1) * corr q l B B < q ^ l := by
  have hs1 : hasShift B B 1 = false := nonconst_hasShift_one_false (by omega) hB
  cases hs2 : hasShift B B 2
  · have hle := corr_le_tailSum_of_zero_prefix (by omega) B B 2 (by omega) (fun s h1 h2 => by
      have : s = 1 ∨ s = 2 := by omega
      rcases this with rfl | rfl <;> assumption)
    have htel := tailSum_telescope (q := q) (by omega) (l - 1 - 2)
    have hexp : l - 1 - 2 + 1 = l - 2 := by omega
    rw [hexp] at htel
    have hmul : (q + 1) * ((q - 1) * tailSum q (l - 1 - 2)) + (q + 1) * q =
        (q + 1) * q ^ (l - 2) := by
      have h := congrArg (fun x => (q + 1) * x) htel
      rw [Nat.mul_add] at h
      exact h
    rw [← Nat.mul_assoc, nat_sub_mul_succ q (by omega)] at hmul
    have hqlt : q + 1 < q ^ 2 := by
      have hsq : q ^ 2 = q * q := Nat.pow_two q
      have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
      omega
    have hpow_pos : 0 < q ^ (l - 2) := Nat.pow_pos (by omega)
    have hprod_lt : (q + 1) * q ^ (l - 2) < q ^ 2 * q ^ (l - 2) :=
      Nat.mul_lt_mul_of_pos_right hqlt hpow_pos
    rw [← nat_pow_mul_split q l 2 (by omega)] at hprod_lt
    have hle_mul : (q ^ 2 - 1) * corr q l B B ≤ (q ^ 2 - 1) * tailSum q (l - 1 - 2) :=
      Nat.mul_le_mul_left _ hle
    omega
  · have ⟨_, _, h2⟩ := (hasShift_true_iff B B 2).mp hs2
    have hper : ∀ i : Nat, (hi : i < l) → B ⟨i, hi⟩ = B ⟨i % 2, by omega⟩ := by
      intro i
      induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hi
        by_cases hlt : i < 2
        · have hm : i % 2 = i := Nat.mod_eq_of_lt hlt
          congr 1; apply Fin.ext; dsimp; omega
        · have e := h2 (i - 2) (by omega) (by omega)
          have idx : (⟨2 + (i - 2), by omega⟩ : Fin l) = ⟨i, hi⟩ := by apply Fin.ext; dsimp; omega
          rw [idx] at e
          rw [e, ih (i - 2) (by omega) (by omega)]
          congr 1; apply Fin.ext; dsimp; omega
    have hne01 : B ⟨0, by omega⟩ ≠ B ⟨1, by omega⟩ := by
      intro heq; apply hB
      have hall : ∀ i : Fin l, B i = B ⟨0, by omega⟩ := by
        intro i
        rw [hper i.val i.isLt]
        by_cases h0 : i.val % 2 = 0
        · congr 1; apply Fin.ext; dsimp; exact h0
        · have idx : (⟨i.val % 2, by omega⟩ : Fin l) = ⟨1, by omega⟩ := by apply Fin.ext; dsimp; omega
          rw [idx, heq.symm]
      intro i j; rw [hall i, hall j]
    have hodd : ∀ s : Nat, 1 ≤ s → s < l → s % 2 = 1 → hasShift B B s = false := by
      intro s h1 hlt hmod
      apply hasShift_false_of_witness B B s 0 (by omega) (by omega)
      have idx : (⟨s + 0, by omega⟩ : Fin l) = ⟨s, hlt⟩ := Fin.ext (by dsimp)
      rw [idx, hper s hlt]
      have idx2 : (⟨s % 2, by omega⟩ : Fin l) = ⟨1, by omega⟩ := by apply Fin.ext; dsimp; exact hmod
      rw [idx2]
      exact hne01.symm
    have hbd := corrAux_even_bound hq B hodd (l - 1) (by omega)
    have hpos_rem : 0 < (if (l - 1) % 2 = 0 then q ^ (l - (l - 1)) else q ^ (l - (l - 1) + 1)) := by
      split <;> exact Nat.pow_pos (by omega)
    unfold corr
    omega

theorem mul_cMax_bound_of_nonconst {q l k : Nat} (hq : 2 ≤ q) (hl : 3 ≤ l)
    (hk : k = 2 ∨ (k = 3 ∧ 3 ≤ q)) {B : Fin l → Fin q} (hB : ¬ isConst B) :
    k * corr q l B B < cMax q l := by
  have hb := nonconst_corr_bound hq hl hB
  have htel := cMax_telescope (q := q) (l := l) (by omega) (by omega)
  have hmul : (q ^ 2 - 1) * cMax q l + (q + 1) * q = (q + 1) * q ^ l := by
    have h := congrArg (fun x => (q + 1) * x) htel
    rw [Nat.mul_add, ← Nat.mul_assoc, nat_sub_mul_succ q (by omega)] at h
    exact h
  have hql_ge : q ^ 3 ≤ q ^ l := Nat.pow_le_pow_right (by omega) hl
  have hkey : k * q ^ l + (q + 1) * q ≤ (q + 1) * q ^ l := by
    have hq3_eq : q ^ 3 = q * (q * q) := by
      rw [show (3 : Nat) = 1 + 2 by rfl, Nat.pow_add, Nat.pow_one, Nat.pow_two]
    have hcoeff : (q + 1) * q ≤ (q + 1 - k) * q ^ 3 := by
      rw [hq3_eq]
      rcases hk with rfl | ⟨rfl, hq3⟩
      · have h1 : q + 1 - 2 = q - 1 := by omega
        rw [h1]
        -- Handle q = 2 explicitly (6 ≤ 1 * 8 = 8) and q ≥ 3 cleanly!
        by_cases hq2' : q = 2
        · subst hq2'; decide
        · have hle1 : 2 ≤ q - 1 := by omega
          have hle2 : q + 1 ≤ q * q := by
            have : 3 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
            omega
          have hstep : q * (q + 1) ≤ (q - 1) * (q * (q * q)) := by
            calc q * (q + 1) ≤ q * (q * q) := Nat.mul_le_mul_left q hle2
              _ ≤ (q - 1) * (q * (q * q)) := Nat.le_mul_of_pos_left _ (by omega)
          rwa [Nat.mul_comm] at hstep
      · have h1 : q + 1 - 3 = q - 2 := by omega
        rw [h1]
        have hle2 : q + 1 ≤ q * q := by
          have : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
          omega
        have hstep : q * (q + 1) ≤ (q - 2) * (q * (q * q)) := by
          calc q * (q + 1) ≤ q * (q * q) := Nat.mul_le_mul_left q hle2
            _ ≤ (q - 2) * (q * (q * q)) := Nat.le_mul_of_pos_left _ (by omega)
        rwa [Nat.mul_comm] at hstep
    have hstep : (q + 1 - k) * q ^ 3 ≤ (q + 1 - k) * q ^ l := Nat.mul_le_mul_left _ hql_ge
    have hsplit : (q + 1 - k) * q ^ l + k * q ^ l = (q + 1) * q ^ l := by
      have hk_le : k ≤ q + 1 := by rcases hk with rfl | ⟨rfl, hq3⟩ <;> omega
      rw [← Nat.add_mul, Nat.sub_add_cancel hk_le]
    omega
  have hlt_mul : (q ^ 2 - 1) * (k * corr q l B B) < (q ^ 2 - 1) * cMax q l := by
    have hcomm : (q ^ 2 - 1) * (k * corr q l B B) = k * ((q ^ 2 - 1) * corr q l B B) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q ^ 2 - 1) k, Nat.mul_assoc]
    have hk_pos : 0 < k := by rcases hk with rfl | ⟨rfl, _⟩ <;> omega
    have hkl : k * ((q ^ 2 - 1) * corr q l B B) < k * q ^ l :=
      Nat.mul_lt_mul_of_pos_left hb hk_pos
    rw [hcomm]
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt_mul

theorem two_mul_corr_lt_cMax {q l : Nat} (hq : 2 ≤ q) (hl : 3 ≤ l) {B : Fin l → Fin q}
    (hB : ¬ isConst B) : 2 * corr q l B B < cMax q l :=
  mul_cMax_bound_of_nonconst hq hl (Or.inl rfl) hB

theorem three_mul_corr_lt_cMax {q l : Nat} (hq : 3 ≤ q) (hl : 3 ≤ l) {B : Fin l → Fin q}
    (hB : ¬ isConst B) : 3 * corr q l B B < cMax q l :=
  mul_cMax_bound_of_nonconst (by omega) hl (Or.inr ⟨rfl, hq⟩) hB

/-! ### Denominator lower bounds for non-constant `B` -/

theorem not_both_shift_one {q l : Nat} (hl : 2 ≤ l) (A B : Fin l → Fin q)
    (hgt : corr q l B B > corr q l A A) :
    ¬ (hasShift A B 1 = true ∧ hasShift B A 1 = true) := by
  rintro ⟨hAB, hBA⟩
  have ⟨_, _, h1⟩ := (hasShift_true_iff A B 1).mp hAB
  have ⟨_, _, h2⟩ := (hasShift_true_iff B A 1).mp hBA
  have hper : ∀ i : Nat, (hi : i < l) →
      (A ⟨i, hi⟩ = if i % 2 = 0 then A ⟨0, by omega⟩ else B ⟨0, by omega⟩) ∧
      (B ⟨i, hi⟩ = if i % 2 = 0 then B ⟨0, by omega⟩ else A ⟨0, by omega⟩) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have ⟨ihA, ihB⟩ := ih (by omega)
      have eA := h1 i (by omega) (by omega)
      have eB := h2 i (by omega) (by omega)
      have idx : (⟨1 + i, by omega⟩ : Fin l) = ⟨i + 1, hi⟩ := by apply Fin.ext; dsimp; omega
      rw [idx] at eA eB
      by_cases he : i % 2 = 0
      · have ho : (i + 1) % 2 = 1 := by omega
        simp only [he, ite_true] at ihA ihB
        simp only [ho, show (1 : Nat) ≠ 0 by omega, ite_false]
        exact ⟨eA.trans ihB, eB.trans ihA⟩
      · have he1 : (i + 1) % 2 = 0 := by omega
        simp only [he, ite_false] at ihA ihB
        simp only [he1, ite_true]
        exact ⟨eA.trans ihB, eB.trans ihA⟩
  have hshift_eq : ∀ s : Nat, hasShift A A s = hasShift B B s := by
    intro s
    have hiff : hasShift A A s = true ↔ hasShift B B s = true := by
      rw [hasShift_true_iff, hasShift_true_iff]
      constructor
      · rintro ⟨hs1, hs2, h⟩
        refine ⟨hs1, hs2, fun i h1i h2i => ?_⟩
        have eq := h i h1i h2i
        rw [(hper (s + i) h1i).1, (hper i h2i).1] at eq
        rw [(hper (s + i) h1i).2, (hper i h2i).2]
        by_cases c1 : (s + i) % 2 = 0 <;> by_cases c2 : i % 2 = 0 <;> simp [c1, c2] at eq ⊢
        · exact eq.symm
        · exact eq.symm
      · rintro ⟨hs1, hs2, h⟩
        refine ⟨hs1, hs2, fun i h1i h2i => ?_⟩
        have eq := h i h1i h2i
        rw [(hper (s + i) h1i).2, (hper i h2i).2] at eq
        rw [(hper (s + i) h1i).1, (hper i h2i).1]
        by_cases c1 : (s + i) % 2 = 0 <;> by_cases c2 : i % 2 = 0 <;> simp [c1, c2] at eq ⊢
        · exact eq.symm
        · exact eq.symm
    cases hL : hasShift A A s <;> cases hR : hasShift B B s
    · rfl
    · exact absurd (hiff.mpr hR) (by rw [hL]; decide)
    · exact absurd (hiff.mp hL) (by rw [hR]; decide)
    · rfl
  have hcorr_eq : corr q l A A = corr q l B B := by
    have haux : ∀ n : Nat, corrAux q l A A n = corrAux q l B B n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [corrAux_succ, corrAux_succ, ih, hshift_eq]
    exact haux (l - 1)
  omega

theorem three_mul_denom_gt_pow_qge3 {q l : Nat} (hq : 3 ≤ q) (hl : 3 ≤ l)
    (A B : Fin l → Fin q) (hgt : corr q l B B > corr q l A A) :
    (q ^ l : Int) < 3 * denomInt q l A B := by
  have hnb := not_both_shift_one (by omega) A B hgt
  have hsum : corr q l A B + corr q l B A + q ^ (l - 1) ≤ 2 * cMax q l := by
    by_cases h1 : hasShift A B 1 = true
    · have h2 : hasShift B A 1 = false := by
        cases h : hasShift B A 1
        · rfl
        · exact absurd ⟨h1, h⟩ hnb
      have hb1 := corr_le_cMax q l A B
      have hb2 := corr_le_cMax_sub_pow B A 1 (by omega) (by omega) h2
      omega
    · have h1f : hasShift A B 1 = false := by
        cases h : hasShift A B 1
        · rfl
        · exact absurd h h1
      have hb1 := corr_le_cMax_sub_pow A B 1 (by omega) (by omega) h1f
      have hb2 := corr_le_cMax q l B A
      omega
  have htel := cMax_telescope (q := q) (l := l) (by omega) (by omega)
  have hql : q ^ l = q * q ^ (l - 1) := by
    have h := nat_pow_mul_split q l 1 (by omega)
    rwa [Nat.pow_one] at h
  -- Prove 6 * cMax q l < 2 * q ^ l + 3 * q ^ (l - 1)
  have hkey : 6 * cMax q l < 2 * q ^ l + 3 * q ^ (l - 1) := by
    have hmul_tel : 6 * ((q - 1) * cMax q l) + 6 * q = 6 * q ^ l := by
      have h := congrArg (fun x => 6 * x) htel
      rw [Nat.mul_add] at h
      exact h
    -- Show 6 * q ^ l ≤ (q - 1) * (2 * q ^ l + 3 * q ^ (l - 1))
    have hcoeff : 6 * q ≤ (q - 1) * (2 * q + 3) := by
      have h1 : (q - 1) * (2 * q + 3) = 2 * (q * (q - 1)) + 3 * (q - 1) := by
        rw [Nat.mul_add, Nat.mul_comm (q - 1) (2 * q), Nat.mul_assoc, Nat.mul_comm (q - 1) 3]
      have h2q : 2 * q ≤ q * (q - 1) := by
        have := Nat.mul_le_mul_left q (show 2 ≤ q - 1 by omega)
        rwa [Nat.mul_comm q 2] at this
      rw [h1]
      omega
    have hprod : 6 * q ^ l ≤ (q - 1) * (2 * q ^ l + 3 * q ^ (l - 1)) := by
      rw [hql]
      have hfac : 2 * (q * q ^ (l - 1)) + 3 * q ^ (l - 1) = (2 * q + 3) * q ^ (l - 1) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      rw [hfac, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (q ^ (l - 1)) hcoeff
    have hlhs : (q - 1) * (6 * cMax q l) = 6 * ((q - 1) * cMax q l) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) 6, Nat.mul_assoc]
    have hlt : (q - 1) * (6 * cMax q l) < (q - 1) * (2 * q ^ l + 3 * q ^ (l - 1)) := by
      rw [hlhs]; omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  unfold denomInt
  rw [show ((q : Int) ^ l) = ((q ^ l : Nat) : Int) from (Int.natCast_pow q l).symm]
  omega

theorem corr_BA_le_self_add_two_of_shift1 {l : Nat} (hl : 3 ≤ l) (A B : Fin l → Fin 2)
    (h1 : hasShift A B 1 = true) :
    corr 2 l B A ≤ corr 2 l A A + corr 2 l B B + 2 := by
  have haux_A : ∀ n : Nat, n ≤ l - 2 → corrAux 2 l B A n ≤ 2 * corrAux 2 l A A (n + 1) := by
    intro n
    induction n with
    | zero => intro _; rw [corrAux_zero]; exact Nat.zero_le _
    | succ n ih =>
      intro hle
      have hprev := ih (by omega)
      rw [corrAux_succ]
      cases hs : hasShift B A (n + 1)
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        have := corrAux_mono 2 l A A (show n + 1 ≤ n + 2 by omega)
        exact Nat.le_trans hprev (Nat.mul_le_mul_left 2 this)
      · have ⟨htA, _⟩ := shift_add_self A B h1 hs (by omega)
        rw [show 1 + (n + 1) = n + 2 by omega] at htA
        have hpow : 2 ^ (l - (n + 1)) = 2 * 2 ^ (l - (n + 2)) := by
          rw [show l - (n + 1) = (l - (n + 2)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        simp only [ite_true]
        rw [corrAux_succ 2 l A A (n + 1), htA]
        simp only [ite_true, Nat.mul_add, hpow]
        exact Nat.add_le_add_right hprev _
  have haux_B : ∀ n : Nat, n ≤ l - 2 → corrAux 2 l B A n ≤ 2 * corrAux 2 l B B (n + 1) := by
    intro n
    induction n with
    | zero => intro _; rw [corrAux_zero]; exact Nat.zero_le _
    | succ n ih =>
      intro hle
      have hprev := ih (by omega)
      rw [corrAux_succ]
      cases hs : hasShift B A (n + 1)
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        have := corrAux_mono 2 l B B (show n + 1 ≤ n + 2 by omega)
        exact Nat.le_trans hprev (Nat.mul_le_mul_left 2 this)
      · have ⟨_, htB⟩ := shift_add_self A B h1 hs (by omega)
        rw [show 1 + (n + 1) = n + 2 by omega] at htB
        have hpow : 2 ^ (l - (n + 1)) = 2 * 2 ^ (l - (n + 2)) := by
          rw [show l - (n + 1) = (l - (n + 2)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        simp only [ite_true]
        rw [corrAux_succ 2 l B B (n + 1), htB]
        simp only [ite_true, Nat.mul_add, hpow]
        exact Nat.add_le_add_right hprev _
  have hA := haux_A (l - 2) (Nat.le_refl _)
  have hB := haux_B (l - 2) (Nat.le_refl _)
  rw [show l - 2 + 1 = l - 1 by omega] at hA hB
  have hstep : corrAux 2 l B A (l - 1) ≤ corrAux 2 l B A (l - 2) + 2 := by
    rw [show l - 1 = (l - 2) + 1 by omega, corrAux_succ]
    have hpow : 2 ^ (l - (l - 2 + 1)) = 2 := by
      rw [show l - (l - 2 + 1) = 1 by omega]
    rw [hpow]
    split <;> omega
  unfold corr
  omega

theorem denom_ge_quarter_q2_shift1 {l : Nat} (hl : 3 ≤ l) (A B : Fin l → Fin 2)
    (hB : ¬ isConst B) (hgt : corr 2 l B B > corr 2 l A A) (h1 : hasShift A B 1 = true) :
    (2 ^ l : Int) ≤ 4 * denomInt 2 l A B := by
  have h2_false : hasShift A B 2 = false := by
    cases h2 : hasShift A B 2
    · rfl
    · exfalso
      have ⟨_, _, h1f⟩ := (hasShift_true_iff A B 1).mp h1
      have ⟨_, _, h2f⟩ := (hasShift_true_iff A B 2).mp h2
      have hstep : ∀ i : Nat, (hi : i + 1 < l - 1) → B ⟨i, by omega⟩ = B ⟨i + 1, by omega⟩ := by
        intro i hi
        have e1 := h1f (i + 1) (by omega) (by omega)
        have e2 := h2f i (by omega) (by omega)
        have idx : (⟨1 + (i + 1), by omega⟩ : Fin l) = ⟨2 + i, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [idx] at e1
        exact e2.symm.trans e1
      have hpref : ∀ i : Nat, (hi : i < l - 1) → B ⟨i, by omega⟩ = B ⟨0, by omega⟩ := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih => intro hi; exact (hstep i (by omega)).symm.trans (ih (by omega))
      have hlast_ne : B ⟨l - 1, by omega⟩ ≠ B ⟨0, by omega⟩ := by
        intro heq; apply hB
        have hall : ∀ i : Fin l, B i = B ⟨0, by omega⟩ := by
          intro i
          by_cases hlt : i.val < l - 1
          · exact hpref i.val hlt
          · have : i = ⟨l - 1, by omega⟩ := by apply Fin.ext; dsimp; omega
            rw [this, heq]
        intro i j; rw [hall i, hall j]
      have hzero : corr 2 l B B = 0 := by
        apply corr_eq_zero_of_all_false
        intro s hs1 hs2
        apply hasShift_false_of_witness B B s (l - 1 - s) (by omega) (by omega)
        have idx : (⟨s + (l - 1 - s), by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [idx, hpref (l - 1 - s) (by omega)]
        exact hlast_ne
      omega
  have hAB_bd := corr_le_cMax_sub_pow A B 2 (by omega) (by omega) h2_false
  have htel := cMax_telescope (q := 2) (l := l) (by omega) (by omega)
  have hBA_bd := corr_BA_le_self_add_two_of_shift1 hl A B h1
  have hpow4 : 2 ^ l = 4 * 2 ^ (l - 2) := by
    rw [nat_pow_mul_split 2 l 2 (by omega)]
  unfold denomInt
  rw [show ((2 : Int) ^ l) = ((2 ^ l : Nat) : Int) from (Int.natCast_pow 2 l).symm]
  omega

theorem denom_ge_quarter_q2_223 {l : Nat} (hl : 3 ≤ l) (A B : Fin l → Fin 2)
    (hB : ¬ isConst B) (hgt : corr 2 l B B > corr 2 l A A)
    (hfA1 : hasShift A B 1 = false) (hfB1 : hasShift B A 1 = false)
    (hA2 : hasShift A B 2 = true) (hB2 : hasShift B A 2 = true)
    (hA3 : hasShift A B 3 = true) :
    (2 ^ l : Int) ≤ 4 * denomInt 2 l A B := by
  have ⟨_, _, hA2f⟩ := (hasShift_true_iff A B 2).mp hA2
  have ⟨_, _, hB2f⟩ := (hasShift_true_iff B A 2).mp hB2
  have ⟨_, hs3_lt, hA3f⟩ := (hasShift_true_iff A B 3).mp hA3
  have hpref : ∀ i : Nat, (hi : i < l - 2) → B ⟨i, by omega⟩ = B ⟨0, by omega⟩ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have e2 := hA2f (i + 1) (by omega) (by omega)
      have e3 := hA3f i (by omega) (by omega)
      have idx : (⟨2 + (i + 1), by omega⟩ : Fin l) = ⟨3 + i, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [idx] at e2
      exact (e2.symm.trans e3).trans (ih (by omega))
  have hper4 : ∀ k : Nat, 4 ≤ k → (hk : k < l) → B ⟨k, hk⟩ = B ⟨k - 4, by omega⟩ := by
    intro k hk4 hk
    have e1 := hB2f (k - 2) (by omega) (by omega)
    have e2 := hA2f (k - 4) (by omega) (by omega)
    have idx1 : (⟨2 + (k - 2), by omega⟩ : Fin l) = ⟨k, hk⟩ := by apply Fin.ext; dsimp; omega
    have idx2 : (⟨2 + (k - 4), by omega⟩ : Fin l) = ⟨k - 2, by omega⟩ := by apply Fin.ext; dsimp; omega
    rw [idx1] at e1; rw [idx2] at e2
    exact e1.trans e2
  by_cases hl6 : 6 ≤ l
  · exfalso; apply hB
    have hall : ∀ i : Fin l, B i = B ⟨0, by omega⟩ := by
      intro i
      by_cases hlt : i.val < l - 2
      · exact hpref i.val hlt
      · exact (hper4 i.val (by omega) i.isLt).trans (hpref (i.val - 4) (by omega))
    intro i j; rw [hall i, hall j]
  · by_cases hl5 : l = 5
    · subst hl5
      have hB1 : B ⟨1, by omega⟩ = B ⟨0, by omega⟩ := hpref 1 (by omega)
      have hB2 : B ⟨2, by omega⟩ = B ⟨0, by omega⟩ := hpref 2 (by omega)
      have hB4 : B ⟨4, by omega⟩ = B ⟨0, by omega⟩ := hper4 4 (by omega) (by omega)
      have hB3_ne : B ⟨3, by omega⟩ ≠ B ⟨0, by omega⟩ := by
        intro heq; apply hB
        have hall : ∀ i : Fin 5, B i = B ⟨0, by omega⟩ := by
          intro i
          match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => exact hB1
          | ⟨2, _⟩ => exact hB2
          | ⟨3, _⟩ => exact heq
          | ⟨4, _⟩ => exact hB4
        intro i j; rw [hall i, hall j]
      have hA0 : A ⟨0, by omega⟩ = B ⟨0, by omega⟩ :=
        (hB2f 0 (by omega) (by omega)).symm.trans hB2
      have hfB3 : hasShift B A 3 = false := by
        apply hasShift_false_of_witness B A 3 0 (by omega) (by omega)
        change B ⟨3, _⟩ ≠ A ⟨0, _⟩
        rw [hA0]; exact hB3_ne
      have hAB_bd := corr_le_cMax_sub_pow A B 1 (by omega) (by omega) hfA1
      have hBA_bd := corr_le_cMax_sub_two B A 1 3 (by omega) (by omega) (by omega) hfB1 hfB3
      have hBB_ge2 : 2 ≤ corr 2 5 B B := by
        have ⟨k, hk⟩ := corr_two_even B B
        omega
      have hcmax : cMax 2 5 = 30 := by decide
      unfold denomInt; omega
    · have hl4 : l = 4 := by omega
      subst hl4
      have hB1 : B ⟨1, by omega⟩ = B ⟨0, by omega⟩ := hpref 1 (by omega)
      have hA0 : A ⟨0, by omega⟩ = B ⟨2, by omega⟩ := (hB2f 0 (by omega) (by omega)).symm
      have hfB3 : hasShift B A 3 = false := by
        cases hB3 : hasShift B A 3
        · rfl
        · exfalso
          have ⟨_, _, hB3f⟩ := (hasShift_true_iff B A 3).mp hB3
          have hB3_eq : B ⟨3, by omega⟩ = B ⟨2, by omega⟩ := (hB3f 0 (by omega) (by omega)).trans hA0
          have hB2_ne : B ⟨2, by omega⟩ ≠ B ⟨0, by omega⟩ := by
            intro heq; apply hB
            have hall : ∀ i : Fin 4, B i = B ⟨0, by omega⟩ := by
              intro i
              match i with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => exact hB1
              | ⟨2, _⟩ => exact heq
              | ⟨3, _⟩ => exact hB3_eq.trans heq
            intro i j; rw [hall i, hall j]
          have hzero : corr 2 4 B B = 0 := by
            apply corr_eq_zero_of_all_false
            intro s hs1 hs2
            have : s = 1 ∨ s = 2 ∨ s = 3 := by omega
            rcases this with rfl | rfl | rfl
            · apply hasShift_false_of_witness B B 1 1 (by omega) (by omega)
              change B ⟨2, _⟩ ≠ B ⟨1, _⟩; rw [hB1]; exact hB2_ne
            · apply hasShift_false_of_witness B B 2 0 (by omega) (by omega)
              change B ⟨2, _⟩ ≠ B ⟨0, _⟩; exact hB2_ne
            · apply hasShift_false_of_witness B B 3 0 (by omega) (by omega)
              change B ⟨3, _⟩ ≠ B ⟨0, _⟩; rw [hB3_eq]; exact hB2_ne
          omega
      have hAB_bd := corr_le_cMax_sub_pow A B 1 (by omega) (by omega) hfA1
      have hBA_bd := corr_le_cMax_sub_two B A 1 3 (by omega) (by omega) (by omega) hfB1 hfB3
      have hcmax : cMax 2 4 = 14 := by decide
      unfold denomInt; omega

theorem denom_ge_quarter_nonconst {q l : Nat} (hq : 2 ≤ q) (hl : 3 ≤ l)
    (A B : Fin l → Fin q) (hB : ¬ isConst B) (hgt : corr q l B B > corr q l A A) :
    (q ^ l : Int) ≤ 4 * denomInt q l A B := by
  by_cases hq3 : 3 ≤ q
  · have h3 := three_mul_denom_gt_pow_qge3 hq3 hl A B hgt
    have hql_nn : (0 : Int) ≤ (q ^ l : Int) := by
      rw [show ((q : Int) ^ l) = ((q ^ l : Nat) : Int) from (Int.natCast_pow q l).symm]
      exact Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  · have hq2 : q = 2 := by omega
    subst hq2
    cases hfA1 : hasShift A B 1
    · cases hfB1 : hasShift B A 1
      · by_cases hA2 : hasShift A B 2 = true
        · by_cases hB2 : hasShift B A 2 = true
          · cases hfA3 : hasShift A B 3
            · cases hfB3 : hasShift B A 3
              · by_cases hl3 : l = 3
                · subst hl3
                  have hAB_bd := corr_le_cMax_sub_pow A B 1 (by omega) (by omega) hfA1
                  have hBA_bd := corr_le_cMax_sub_pow B A 1 (by omega) (by omega) hfB1
                  have hcmax : cMax 2 3 = 6 := by decide
                  have hBB_ge2 : 2 ≤ corr 2 3 B B := by
                    have ⟨k, hk⟩ := corr_two_even B B
                    omega
                  unfold denomInt; omega
                · have hAB_bd := corr_le_cMax_sub_two A B 1 3 (by omega) (by omega) (by omega) hfA1 hfA3
                  have hBA_bd := corr_le_cMax_sub_two B A 1 3 (by omega) (by omega) (by omega) hfB1 hfB3
                  have htel := cMax_telescope (q := 2) (l := l) (by omega) (by omega)
                  have hpow8 : 2 ^ l = 8 * 2 ^ (l - 3) := by
                    rw [nat_pow_mul_split 2 l 3 (by omega)]
                  have hpow4 : 2 ^ (l - 1) = 4 * 2 ^ (l - 3) := by
                    rw [show l - 1 = 2 + (l - 3) by omega, Nat.pow_add]
                  unfold denomInt; rw [← Int.natCast_pow 2 l]; omega
              · rw [← denomInt_revWord]
                exact denom_ge_quarter_q2_223 hl (revWord A) (revWord B) (not_isConst_revWord hB)
                  (by simpa [corr_revWord] using hgt)
                  (by simpa [hasShift_revWord] using hfB1)
                  (by simpa [hasShift_revWord] using hfA1)
                  (by simpa [hasShift_revWord] using hB2)
                  (by simpa [hasShift_revWord] using hA2)
                  (by simpa [hasShift_revWord] using hfB3)
            · exact denom_ge_quarter_q2_223 hl A B hB hgt hfA1 hfB1 hA2 hB2 hfA3
          · have hB2f : hasShift B A 2 = false := by
              cases h : hasShift B A 2
              · rfl
              · exact absurd h hB2
            have hAB_bd := corr_le_cMax_sub_pow A B 1 (by omega) (by omega) hfA1
            have hBA_bd := corr_le_cMax_sub_two B A 1 2 (by omega) (by omega) (by omega) hfB1 hB2f
            have htel := cMax_telescope (q := 2) (l := l) (by omega) (by omega)
            have hpow4 : 2 ^ l = 4 * 2 ^ (l - 2) := by
              rw [nat_pow_mul_split 2 l 2 (by omega)]
            have hpow2 : 2 ^ (l - 1) = 2 * 2 ^ (l - 2) := by
              rw [show l - 1 = 1 + (l - 2) by omega, Nat.pow_add, Nat.pow_one]
            unfold denomInt; rw [← Int.natCast_pow 2 l]; omega
        · have hA2f : hasShift A B 2 = false := by
            cases h : hasShift A B 2
            · rfl
            · exact absurd h hA2
          have hAB_bd := corr_le_cMax_sub_two A B 1 2 (by omega) (by omega) (by omega) hfA1 hA2f
          have hBA_bd := corr_le_cMax_sub_pow B A 1 (by omega) (by omega) hfB1
          have htel := cMax_telescope (q := 2) (l := l) (by omega) (by omega)
          have hpow4 : 2 ^ l = 4 * 2 ^ (l - 2) := by
            rw [nat_pow_mul_split 2 l 2 (by omega)]
          have hpow2 : 2 ^ (l - 1) = 2 * 2 ^ (l - 2) := by
            rw [show l - 1 = 1 + (l - 2) by omega, Nat.pow_add, Nat.pow_one]
          unfold denomInt; rw [← Int.natCast_pow 2 l]; omega
      · rw [← denomInt_revWord]
        exact denom_ge_quarter_q2_shift1 hl (revWord A) (revWord B) (not_isConst_revWord hB)
          (by simpa [corr_revWord] using hgt)
          (by simpa [hasShift_revWord] using hfB1)
    · exact denom_ge_quarter_q2_shift1 hl A B hB hgt hfA1

/-! ### Main Theorems -/

theorem nonconst_strict_bound {q l : Nat} (hq : 2 ≤ q) (hl : 3 ≤ l)
    (A B : Fin l → Fin q) (hB : ¬ isConst B) (hgt : corr q l B B > corr q l A A) :
    0 < denomInt q l A B ∧
    (q ^ l : Int) * ((corr q l B B : Int) - corr q l A A) ^ 2 <
      (cMax q l : Int) ^ 2 * denomInt q l A B := by
  have hden4 := denom_ge_quarter_nonconst hq hl A B hB hgt
  have hql_pos : (0 : Int) < (q ^ l : Int) := by
    exact_mod_cast Nat.pow_pos (show 0 < q by omega)
  have hden_pos : 0 < denomInt q l A B := by omega
  have h2b := two_mul_corr_lt_cMax hq hl hB
  have hdiff_nat : 2 * (corr q l B B - corr q l A A) < cMax q l := by omega
  have hsq_nat : 4 * ((corr q l B B - corr q l A A) * (corr q l B B - corr q l A A)) <
      cMax q l * cMax q l := by
    have hlt := nat_sq_lt_sq hdiff_nat
    have heq : (2 * (corr q l B B - corr q l A A)) * (2 * (corr q l B B - corr q l A A)) =
        4 * ((corr q l B B - corr q l A A) * (corr q l B B - corr q l A A)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (corr q l B B - corr q l A A) 2, ← Nat.mul_assoc]
    rwa [heq] at hlt
  have hdiff_eq : (corr q l B B : Int) - corr q l A A = ((corr q l B B - corr q l A A : Nat) : Int) := by
    omega
  have hsq : 4 * ((corr q l B B : Int) - corr q l A A) ^ 2 < (cMax q l : Int) ^ 2 := by
    rw [hdiff_eq, int_sq_eq_mul, int_sq_eq_mul]
    exact_mod_cast hsq_nat
  have hstep1 : 4 * ((q ^ l : Int) * ((corr q l B B : Int) - corr q l A A) ^ 2) <
      (q ^ l : Int) * (cMax q l : Int) ^ 2 := by
    have h := int_mul_lt_mul_of_pos_left hql_pos hsq
    have hcomm : 4 * ((q ^ l : Int) * ((corr q l B B : Int) - corr q l A A) ^ 2) =
        (q ^ l : Int) * (4 * ((corr q l B B : Int) - corr q l A A) ^ 2) := by
      rw [← Int.mul_assoc, Int.mul_comm 4 (q ^ l : Int), Int.mul_assoc]
    rwa [hcomm]
  have hcm_nn : (0 : Int) ≤ (cMax q l : Int) ^ 2 := by
    exact int_sq_nonneg _
  have hstep2 : (q ^ l : Int) * (cMax q l : Int) ^ 2 ≤
      4 * ((cMax q l : Int) ^ 2 * denomInt q l A B) := by
    have h := Int.mul_le_mul_of_nonneg_left hden4 hcm_nn
    have hcomm1 : (cMax q l : Int) ^ 2 * (q ^ l : Int) = (q ^ l : Int) * (cMax q l : Int) ^ 2 :=
      Int.mul_comm _ _
    have hcomm2 : (cMax q l : Int) ^ 2 * (4 * denomInt q l A B) =
        4 * ((cMax q l : Int) ^ 2 * denomInt q l A B) := by
      rw [← Int.mul_assoc, Int.mul_comm ((cMax q l : Int) ^ 2) 4, Int.mul_assoc]
    rw [hcomm1, hcomm2] at h
    exact h
  exact ⟨hden_pos, by omega⟩

theorem nonconst_impossible_l2 {q : Nat} (A B : Fin 2 → Fin q)
    (hB : ¬ isConst B) (hgt : corr q 2 B B > corr q 2 A A) : False := by
  have hzero : corr q 2 B B = 0 := by
    apply corr_eq_zero_of_all_false
    intro s hs1 hs2
    have : s = 1 := by omega
    subst this
    exact nonconst_hasShift_one_false (by omega) hB
  omega

/-- **Theorem 1 (Ekhad-Zeilberger Most Unfair Bet, Universal Bound).** -/
theorem zeilberger_most_unfair_bet {q l : Nat} (hq : 2 ≤ q) (hl : 2 ≤ l)
    (A B : Fin l → Fin q) (hgt : corr q l B B > corr q l A A) :
    0 < denomInt q l A B ∧
    (q ^ l : Int) * ((corr q l B B : Int) - corr q l A A) ^ 2 ≤
      (cMax q l : Int) ^ 2 * denomInt q l A B := by
  by_cases hB : isConst B
  · rcases case1_const_B hq hl A B hB hgt with ⟨_, _, _, _, hcB, _, _, _, hden, _, _⟩
    have hql_pos : (0 : Int) < (q ^ l : Int) := by
      exact_mod_cast Nat.pow_pos (show 0 < q by omega)
    have hden_pos : 0 < denomInt q l A B := by omega
    have hsq : ((corr q l B B : Int) - corr q l A A) ^ 2 ≤ (cMax q l : Int) ^ 2 := by
      rw [int_ofNat_sub_eq (by omega)]
      exact int_nat_sq_le (by omega)
    have hcm_nn : (0 : Int) ≤ (cMax q l : Int) ^ 2 := by
      exact int_sq_nonneg _
    have h1 := Int.mul_le_mul_of_nonneg_left hsq (by omega : (0 : Int) ≤ (q ^ l : Int))
    have h2 := Int.mul_le_mul_of_nonneg_right hden hcm_nn
    rw [Int.mul_comm (q ^ l : Int) ((cMax q l : Int) ^ 2)] at h1
    rw [Int.mul_comm (denomInt q l A B) ((cMax q l : Int) ^ 2)] at h2
    rw [Int.mul_comm ((cMax q l : Int) ^ 2) (q ^ l : Int)] at h1
    exact ⟨hden_pos, Int.le_trans h1 h2⟩
  · by_cases hl3 : 3 ≤ l
    · have ⟨h1, h2⟩ := nonconst_strict_bound hq hl3 A B hB hgt
      exact ⟨h1, Int.le_of_lt h2⟩
    · have hl2 : l = 2 := by omega
      subst hl2
      exact absurd hgt (fun hg => nonconst_impossible_l2 A B hB hg)

/-- **Theorem 2 (Exact Uniqueness of Extremal Pairs).** -/
theorem zeilberger_most_unfair_bet_eq_iff {q l : Nat} (hq : 2 ≤ q) (hl : 2 ≤ l)
    (A B : Fin l → Fin q) (hgt : corr q l B B > corr q l A A) :
    (q ^ l : Int) * ((corr q l B B : Int) - corr q l A A) ^ 2 =
      (cMax q l : Int) ^ 2 * denomInt q l A B ↔
    isExtremalPair l q hl A B := by
  constructor
  · intro heq
    by_cases hB : isConst B
    · rcases case1_const_B hq hl A B hB hgt with ⟨_, _, _, _, hcB, _, _, _, hden, _, hchar⟩
      have hql_pos : (0 : Int) < (q ^ l : Int) := by
        exact_mod_cast Nat.pow_pos (show 0 < q by omega)
      have hcm_pos : (0 : Int) < (cMax q l : Int) := by
        exact_mod_cast cMax_pos (by omega) hl
      have hcm2_pos : (0 : Int) < (cMax q l : Int) ^ 2 := by
        rw [int_sq_eq_mul]; exact Int.mul_pos hcm_pos hcm_pos
      have hAA_zero : corr q l A A = 0 :=
        Classical.byContradiction fun hne => by
          have hsq_lt : ((corr q l B B : Int) - corr q l A A) ^ 2 < (cMax q l : Int) ^ 2 := by
            rw [int_ofNat_sub_eq (by omega)]
            exact int_nat_sq_lt (by omega)
          have h1 := int_mul_lt_mul_of_pos_left hql_pos hsq_lt
          have h2 := Int.mul_le_mul_of_nonneg_left hden (Int.le_of_lt hcm2_pos)
          rw [Int.mul_comm (q ^ l : Int) ((cMax q l : Int) ^ 2)] at h1
          omega
      have hden_eq : denomInt q l A B = (q ^ l : Int) :=
        Classical.byContradiction fun hne => by
          have hdiff_eq : (corr q l B B : Int) - corr q l A A = (cMax q l : Int) := by omega
          rw [hdiff_eq] at heq
          have hlt : (q ^ l : Int) < denomInt q l A B := by omega
          have h2 := int_mul_lt_mul_of_pos_left hcm2_pos hlt
          rw [Int.mul_comm ((cMax q l : Int) ^ 2) (q ^ l : Int)] at h2
          omega
      exact hchar ⟨hden_eq, hAA_zero⟩
    · exfalso
      by_cases hl3 : 3 ≤ l
      · have ⟨_, hlt⟩ := nonconst_strict_bound hq hl3 A B hB hgt
        omega
      · have hl2 : l = 2 := by omega
        subst hl2
        exact nonconst_impossible_l2 A B hB hgt
  · rintro ⟨c, d, hcd, hB, hA⟩
    have hcB_const : isConst B := fun i j => by rw [hB i, hB j]
    have hcB : corr q l B B = cMax q l := corr_const_self hl hcB_const
    rcases hA with ⟨hpre, hlast⟩ | ⟨hfirst, hsuf⟩
    · have hAA : corr q l A A = 0 := by
        apply corr_eq_zero_of_all_false
        intro s hs1 hs2
        apply hasShift_false_of_witness A A s (l - 1 - s) (by omega) (by omega)
        have idx : (⟨s + (l - 1 - s), by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [idx, hlast, hpre ⟨l - 1 - s, by omega⟩ (by dsimp; omega)]
        exact hcd.symm
      have hBA : corr q l B A = cMax q l := by
        apply corr_eq_tailSum_of_threshold B A (l - 1) (by omega)
        intro s hs1 hs2
        constructor
        · intro _; omega
        · intro _
          apply (hasShift_true_iff B A s).mpr
          exact ⟨hs1, hs2, fun i h1 h2 => by rw [hB, hpre ⟨i, h2⟩ (by dsimp; omega)]⟩
      have hAB : corr q l A B = 0 := by
        apply corr_eq_zero_of_all_false
        intro s hs1 hs2
        apply hasShift_false_of_witness A B s (l - 1 - s) (by omega) (by omega)
        have idx : (⟨s + (l - 1 - s), by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [idx, hlast, hB]
        exact hcd.symm
      unfold denomInt
      rw [hcB, hAA, hBA, hAB]
      have hsub : ((cMax q l : Int) - (0 : Nat)) = (cMax q l : Int) := by omega
      have hden_eq : (q ^ l : Int) + (0 : Nat) + cMax q l - (0 : Nat) - cMax q l = (q ^ l : Int) := by
        omega
      rw [hsub, hden_eq, Int.mul_comm]
    · have hAA : corr q l A A = 0 := by
        apply corr_eq_zero_of_all_false
        intro s hs1 hs2
        apply hasShift_false_of_witness A A s 0 (by omega) (by omega)
        have idx : (⟨s + 0, by omega⟩ : Fin l) = ⟨s, hs2⟩ := Fin.ext (by dsimp)
        rw [idx, hfirst, hsuf ⟨s, hs2⟩ (by dsimp; omega)]
        exact hcd
      have hAB : corr q l A B = cMax q l := by
        apply corr_eq_tailSum_of_threshold A B (l - 1) (by omega)
        intro s hs1 hs2
        constructor
        · intro _; omega
        · intro _
          apply (hasShift_true_iff A B s).mpr
          exact ⟨hs1, hs2, fun i h1 h2 => by rw [hsuf ⟨s + i, h1⟩ (by dsimp; omega), hB]⟩
      have hBA : corr q l B A = 0 := by
        apply corr_eq_zero_of_all_false
        intro s hs1 hs2
        apply hasShift_false_of_witness B A s 0 (by omega) (by omega)
        have idx : (⟨s + 0, by omega⟩ : Fin l) = ⟨s, hs2⟩ := Fin.ext (by dsimp)
        rw [idx, hfirst, hB]
        exact hcd
      unfold denomInt
      rw [hcB, hAA, hBA, hAB]
      have hsub : ((cMax q l : Int) - (0 : Nat)) = (cMax q l : Int) := by omega
      have hden_eq : (q ^ l : Int) + (0 : Nat) + cMax q l - cMax q l - (0 : Nat) = (q ^ l : Int) := by
        omega
      rw [hsub, hden_eq, Int.mul_comm]

/-- **Theorem 3 (Full-Alphabet Most Unfair Bet, matching `Litt.txt`).** -/
theorem zeilberger_full_alphabet_bound {q l : Nat} (hq : 2 ≤ q) (hlq : q ≤ l)
    (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (hgt : corr q l B B > corr q l A A) :
    dFull q l * ((corr q l B B : Int) - corr q l A A) ^ 2 ≤
      (cMax q l : Int) ^ 2 * denomInt q l A B := by
  have hl : 2 ≤ l := by omega
  by_cases hB : isConst B
  · rcases case1_const_B hq hl A B hB hgt with ⟨p, r, hp_lt, hr_lt, hcB, hcBA, hcAB, hcAA_ge, _, hfull, _⟩
    have ⟨hp_bd, hr_bd⟩ := hfull hcov
    have hminmax : tailSum q p + tailSum q r = tailSum q (min p r) + tailSum q (max p r) := by
      by_cases hpr : p ≤ r
      · simp [Nat.min_eq_left hpr, Nat.max_eq_right hpr]
      · have hrp : r ≤ p := by omega
        simp [Nat.min_eq_right hrp, Nat.max_eq_left hrp, Nat.add_comm]
    have hmax_bd : tailSum q (max p r) ≤ tailSum q (l - q + 1) := tailSum_mono q (by omega)
    have hden_ge : dFull q l ≤ denomInt q l A B := by
      unfold dFull denomInt
      omega
    have hsq : ((corr q l B B : Int) - corr q l A A) ^ 2 ≤ (cMax q l : Int) ^ 2 := by
      rw [int_ofNat_sub_eq (by omega)]
      exact int_nat_sq_le (by omega)
    have hcm_nn : (0 : Int) ≤ (cMax q l : Int) ^ 2 := by
      exact int_sq_nonneg _
    have hd_nn : (0 : Int) ≤ dFull q l := by
      unfold dFull
      have hsub : tailSum q (l - q + 1) ≤ cMax q l := tailSum_mono q (by omega)
      have hql_nn : (0 : Int) ≤ (q ^ l : Int) := by
        rw [show ((q : Int) ^ l) = ((q ^ l : Nat) : Int) from (Int.natCast_pow q l).symm]
        exact Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    have h1 := Int.mul_le_mul_of_nonneg_left hsq hd_nn
    have h2 := Int.mul_le_mul_of_nonneg_left hden_ge hcm_nn
    rw [Int.mul_comm (dFull q l) ((cMax q l : Int) ^ 2)] at h1
    exact Int.le_trans h1 h2
  · have hl3 : 3 ≤ l :=
      Classical.byContradiction fun hlt => by
        have hl2 : l = 2 := by omega
        subst hl2
        exact nonconst_impossible_l2 A B hB hgt
    by_cases hq3 : 3 ≤ q
    · have h3den := three_mul_denom_gt_pow_qge3 hq3 hl3 A B hgt
      have h3b := three_mul_corr_lt_cMax hq3 hl3 hB
      have hcm_lt : cMax q l < q ^ l := cMax_lt_pow hq (by omega)
      have hd_le : dFull q l ≤ 3 * (q ^ l : Int) := by
        unfold dFull
        rw [show ((q : Int) ^ l) = ((q ^ l : Nat) : Int) from (Int.natCast_pow q l).symm]
        omega
      have hd_nn : (0 : Int) ≤ dFull q l := by
        unfold dFull
        have : tailSum q (l - q + 1) ≤ cMax q l := tailSum_mono q (by omega)
        have hql_nn : (0 : Int) ≤ (q ^ l : Int) := by
          rw [show ((q : Int) ^ l) = ((q ^ l : Nat) : Int) from (Int.natCast_pow q l).symm]
          exact Int.ofNat_le.mpr (Nat.zero_le _)
        omega
      have hdiff_nat : 3 * (corr q l B B - corr q l A A) < cMax q l := by omega
      have hsq_nat : 9 * ((corr q l B B - corr q l A A) * (corr q l B B - corr q l A A)) ≤
          cMax q l * cMax q l := by
        have hlt := nat_sq_lt_sq hdiff_nat
        have heq : (3 * (corr q l B B - corr q l A A)) * (3 * (corr q l B B - corr q l A A)) =
            9 * ((corr q l B B - corr q l A A) * (corr q l B B - corr q l A A)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (corr q l B B - corr q l A A) 3, ← Nat.mul_assoc]
        omega
      have hsq : 9 * ((corr q l B B : Int) - corr q l A A) ^ 2 ≤ (cMax q l : Int) ^ 2 := by
        rw [int_ofNat_sub_eq (by omega), int_sq_eq_mul, int_sq_eq_mul]
        exact_mod_cast hsq_nat
      have hcm_nn : (0 : Int) ≤ (cMax q l : Int) ^ 2 := by
        exact int_sq_nonneg _
      have h1 : 9 * (dFull q l * ((corr q l B B : Int) - corr q l A A) ^ 2) ≤
          dFull q l * (cMax q l : Int) ^ 2 := by
        have h := Int.mul_le_mul_of_nonneg_left hsq hd_nn
        have hc : 9 * (dFull q l * ((corr q l B B : Int) - corr q l A A) ^ 2) =
            dFull q l * (9 * ((corr q l B B : Int) - corr q l A A) ^ 2) := by
          rw [← Int.mul_assoc, Int.mul_comm 9 (dFull q l), Int.mul_assoc]
        rwa [hc]
      have h2 : dFull q l * (cMax q l : Int) ^ 2 ≤ 3 * (q ^ l : Int) * (cMax q l : Int) ^ 2 :=
        Int.mul_le_mul_of_nonneg_right hd_le hcm_nn
      have h3 : 3 * (q ^ l : Int) * (cMax q l : Int) ^ 2 ≤
          9 * ((cMax q l : Int) ^ 2 * denomInt q l A B) := by
        have h := Int.mul_le_mul_of_nonneg_left (show (q ^ l : Int) ≤ 3 * denomInt q l A B by omega)
          (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) hcm_nn)
        have hc1 : 3 * (cMax q l : Int) ^ 2 * (q ^ l : Int) =
            3 * (q ^ l : Int) * (cMax q l : Int) ^ 2 := by
          rw [Int.mul_assoc, Int.mul_comm ((cMax q l : Int) ^ 2) (q ^ l : Int), ← Int.mul_assoc]
        have hc2 : 3 * (cMax q l : Int) ^ 2 * (3 * denomInt q l A B) =
            9 * ((cMax q l : Int) ^ 2 * denomInt q l A B) := by
          rw [← Int.mul_assoc, Int.mul_right_comm 3 ((cMax q l : Int) ^ 2) 3, Int.mul_assoc]
          change (9 : Int) * ((cMax q l : Int) ^ 2 * denomInt q l A B) = _
          rfl
        rw [hc1, hc2] at h
        exact h
      omega
    · have hq2 : q = 2 := by omega
      subst hq2
      have hd_eq : dFull 2 l = (2 ^ l : Int) := by
        unfold dFull cMax
        rw [show l - 2 + 1 = l - 1 by omega]
        exact Int.add_sub_cancel _ _
      rw [hd_eq]
      exact (zeilberger_most_unfair_bet hq hl A B hgt).2

/-- Explicit extremal full-alphabet witness: `B = 0^l`, `A = 0^{l-q+1} 1 2 ... (q-1)`. -/
def fullExtremalB (q l : Nat) (hq : 2 ≤ q) : Fin l → Fin q :=
  fun _ => ⟨0, by omega⟩

def fullExtremalA (q l : Nat) (hq : 2 ≤ q) (hlq : q ≤ l) : Fin l → Fin q :=
  fun i => if h : i.val < l - q + 1 then ⟨0, by omega⟩
           else ⟨i.val - (l - q), by omega⟩

theorem full_alphabet_extremal_attains {q l : Nat} (hq : 2 ≤ q) (hlq : q ≤ l) :
    let A := fullExtremalA q l hq hlq
    let B := fullExtremalB q l hq
    (∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x)) ∧
    corr q l B B = cMax q l ∧
    corr q l A A = 0 ∧
    denomInt q l A B = dFull q l ∧
    dFull q l * ((corr q l B B : Int) - corr q l A A) ^ 2 =
      (cMax q l : Int) ^ 2 * denomInt q l A B := by
  intro A B
  have hl : 2 ≤ l := by omega
  have hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x) := by
    intro x
    by_cases hx0 : x.val = 0
    · right; refine ⟨⟨0, by omega⟩, ?_⟩; ext; simp [B, fullExtremalB, hx0]
    · left; refine ⟨⟨l - q + x.val, by omega⟩, ?_⟩
      ext
      simp only [A, fullExtremalA]
      have hge : ¬ (l - q + x.val < l - q + 1) := by omega
      simp only [hge, dite_false]
      omega
  have hcB : corr q l B B = cMax q l := corr_const_self hl (fun _ _ => rfl)
  have hcAA : corr q l A A = 0 := by
    apply corr_eq_zero_of_all_false
    intro s hs1 hs2
    apply hasShift_false_of_witness A A s (l - 1 - s) (by omega) (by omega)
    simp only [A, fullExtremalA]
    have h1 : ¬ (s + (l - 1 - s) < l - q + 1) := by omega
    simp only [h1, dite_false]
    split
    · intro heq; have := congrArg Fin.val heq; simp at this; omega
    · intro heq; have := congrArg Fin.val heq; simp at this; omega
  have hcBA : corr q l B A = tailSum q (l - q + 1) := by
    apply corr_eq_tailSum_of_threshold B A (l - q + 1) (by omega)
    intro s hs1 hs2
    rw [hasShift_true_iff]
    constructor
    · rintro ⟨_, _, h⟩
      exact Classical.byContradiction fun hlt => by
        have eq := h (l - q + 1) (by omega) (by omega)
        simp only [B, fullExtremalB, A, fullExtremalA] at eq
        have hge : ¬ (l - q + 1 < l - q + 1) := by omega
        simp only [hge, dite_false] at eq
        have := congrArg Fin.val eq
        simp at this
    · intro hge
      refine ⟨hs1, hs2, fun i h1 h2 => ?_⟩
      simp only [B, fullExtremalB, A, fullExtremalA]
      have hlt : i < l - q + 1 := by omega
      simp only [hlt, dite_true]
  have hcAB : corr q l A B = 0 := by
    apply corr_eq_zero_of_all_false
    intro s hs1 hs2
    apply hasShift_false_of_witness A B s (l - 1 - s) (by omega) (by omega)
    simp only [A, fullExtremalA, B, fullExtremalB]
    have h1 : ¬ (s + (l - 1 - s) < l - q + 1) := by omega
    simp only [h1, dite_false]
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  have hden : denomInt q l A B = dFull q l := by
    unfold denomInt dFull
    rw [hcB, hcAA, hcBA, hcAB]
    omega
  refine ⟨hcov, hcB, hcAA, hden, ?_⟩
  rw [hcB, hcAA, hden]
  have hsub : ((cMax q l : Int) - (0 : Nat)) = (cMax q l : Int) := by omega
  rw [hsub, Int.mul_comm]

/-- Full-alphabet extremal pairs for `q ≥ 2`, `l ≥ q`:
    `B = c^l`, `A` uses every letter `x ≠ c`, `corr A A = 0`, and either the first
    `l - q + 1` positions or the last `l - q + 1` positions of `A` equal `c`. -/
def isFullAlphabetExtremal (l q : Nat) (_hq : 2 ≤ q) (_hlq : q ≤ l) (A B : Fin l → Fin q) : Prop :=
  ∃ c : Fin q,
    (∀ i : Fin l, B i = c) ∧
    (∀ x : Fin q, x ≠ c → ∃ i : Fin l, A i = x) ∧
    corr q l A A = 0 ∧
    ((∀ i : Fin l, i.val < l - q + 1 → A i = c) ∨
     (∀ i : Fin l, q - 1 ≤ i.val → A i = c))

/-- **Theorem 4 (Exact Uniqueness for the Full-Alphabet Version, `l ≥ q`).** -/
theorem zeilberger_full_alphabet_eq_iff {q l : Nat} (hq : 2 ≤ q) (hlq : q ≤ l)
    (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (hgt : corr q l B B > corr q l A A) :
    dFull q l * ((corr q l B B : Int) - corr q l A A) ^ 2 =
      (cMax q l : Int) ^ 2 * denomInt q l A B ↔
    isFullAlphabetExtremal l q hq hlq A B := by
  have hl : 2 ≤ l := by omega
  constructor
  · intro heq
    by_cases hB : isConst B
    · rcases case1_const_B hq hl A B hB hgt with ⟨p, r, hp_lt, hr_lt, hcB, hcBA, hcAB, hcAA_ge, _, hfull, _⟩
      have ⟨hp_bd, hr_bd⟩ := hfull hcov
      have hminmax : tailSum q p + tailSum q r = tailSum q (min p r) + tailSum q (max p r) := by
        by_cases hpr : p ≤ r
        · simp [Nat.min_eq_left hpr, Nat.max_eq_right hpr]
        · have hrp : r ≤ p := by omega
          simp [Nat.min_eq_right hrp, Nat.max_eq_left hrp, Nat.add_comm]
      have hmax_bd : tailSum q (max p r) ≤ tailSum q (l - q + 1) := tailSum_mono q (by omega)
      have hden_ge : dFull q l ≤ denomInt q l A B := by unfold dFull denomInt; omega
      have hql_pos : (0 : Int) < (q ^ l : Int) := by
        rw [← Int.natCast_pow q l]; exact Int.ofNat_lt.mpr (Nat.pow_pos (by omega))
      have hd_pos : (0 : Int) < dFull q l := by
        unfold dFull
        have hsub : tailSum q (l - q + 1) ≤ cMax q l := tailSum_mono q (by omega)
        omega
      have hcm_pos : (0 : Int) < (cMax q l : Int) := Int.ofNat_lt.mpr (cMax_pos (by omega) hl)
      have hcm2_pos : (0 : Int) < (cMax q l : Int) ^ 2 := by
        rw [int_sq_eq_mul]; exact Int.mul_pos hcm_pos hcm_pos
      have hAA_zero : corr q l A A = 0 :=
        Classical.byContradiction fun hne => by
          have hsq_lt : ((corr q l B B : Int) - corr q l A A) ^ 2 < (cMax q l : Int) ^ 2 := by
            rw [int_ofNat_sub_eq (by omega)]
            exact int_nat_sq_lt (by omega)
          have h1 := int_mul_lt_mul_of_pos_left hd_pos hsq_lt
          have h2 := Int.mul_le_mul_of_nonneg_left hden_ge (Int.le_of_lt hcm2_pos)
          rw [Int.mul_comm (dFull q l) ((cMax q l : Int) ^ 2)] at h1
          omega
      have hden_eq : denomInt q l A B = dFull q l :=
        Classical.byContradiction fun hne => by
          have hdiff_eq : (corr q l B B : Int) - corr q l A A = (cMax q l : Int) := by omega
          rw [hdiff_eq] at heq
          have hlt : dFull q l < denomInt q l A B := by omega
          have h2 := int_mul_lt_mul_of_pos_left hcm2_pos hlt
          rw [Int.mul_comm ((cMax q l : Int) ^ 2) (dFull q l)] at h2
          omega
      have hmin_zero : min p r = 0 :=
        Classical.byContradiction fun hne => by
          have h1 : tailSum q 1 ≤ tailSum q (min p r) := tailSum_mono q (by omega)
          have h2 : tailSum q 1 = q := by rw [tailSum_succ, tailSum_zero, Nat.zero_add, Nat.pow_one]
          unfold dFull denomInt at hden_eq
          omega
      have hmax_sum_eq : tailSum q (max p r) = tailSum q (l - q + 1) := by
        unfold dFull denomInt at hden_eq
        have : tailSum q (min p r) = 0 := by rw [hmin_zero]; rfl
        omega
      have hmax_val : max p r = l - q + 1 :=
        Classical.byContradiction fun hne => by
          have hlt : max p r < l - q + 1 := by omega
          have := tailSum_strict_mono (q := q) (by omega) hlt
          omega
      let c : Fin q := B ⟨0, by omega⟩
      have hBall : ∀ i : Fin l, B i = c := fun i => hB i ⟨0, by omega⟩
      have hsurjA : ∀ x : Fin q, x ≠ c → ∃ i : Fin l, A i = x := by
        intro x hxc
        rcases hcov x with h1 | ⟨i, hi⟩
        · exact h1
        · exfalso; rw [hBall] at hi; exact hxc hi.symm
      -- Re-extract leading and trailing runs of `c` in `A`
      have hAneB : ∃ i : Fin l, A i ≠ c := by
        have hx : ∃ x : Fin q, x ≠ c := by
          by_cases hc0 : c.val = 0
          · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
            have := congrArg Fin.val h; dsimp at this; omega
          · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
            have := congrArg Fin.val h; dsimp at this; omega
        rcases hx with ⟨x, hxc⟩
        rcases hsurjA x hxc with ⟨i, hi⟩
        exact ⟨i, fun h => hxc (hi ▸ h)⟩
      rcases firstDiff_spec A c hAneB with ⟨p', hp'_lt, hp'_eq, hp'_ne⟩
      have hrev_ex : ∃ i : Fin l, revWord A i ≠ c := by
        rcases hAneB with ⟨i, hne⟩
        refine ⟨⟨l - 1 - i.val, by omega⟩, ?_⟩
        unfold revWord
        have idx : (⟨l - 1 - (l - 1 - i.val), by omega⟩ : Fin l) = i := Fin.ext (by dsimp; omega)
        rwa [idx]
      rcases firstDiff_spec (revWord A) c hrev_ex with ⟨r', hr'_lt, hr'_eq, hr'_ne⟩
      have hp'_eq_p : p' = p := by
        have hcBA' : corr q l B A = tailSum q p' := by
          apply corr_eq_tailSum_of_threshold B A p' hp'_lt
          intro s hs1 hs2
          rw [hasShift_true_iff]
          constructor
          · rintro ⟨_, _, h⟩
            exact Classical.byContradiction fun hlt => by
              have eq := h p' (by omega) hp'_lt
              rw [hBall] at eq
              exact hp'_ne hp'_lt eq.symm
          · intro hge
            refine ⟨hs1, hs2, fun i h1 h2 => ?_⟩
            rw [hBall]; exact (hp'_eq i (by omega) h2).symm
        exact Classical.byContradiction fun hne => by
          by_cases hlt : p' < p
          · have := tailSum_strict_mono (q := q) (by omega) hlt; omega
          · have := tailSum_strict_mono (q := q) (by omega) (show p < p' by omega); omega
      have hr'_eq_r : r' = r := by
        have hcAB' : corr q l A B = tailSum q r' := by
          rw [← corr_revWord q l B A]
          apply corr_eq_tailSum_of_threshold (revWord B) (revWord A) r' hr'_lt
          intro s hs1 hs2
          rw [hasShift_true_iff]
          constructor
          · rintro ⟨_, _, h⟩
            exact Classical.byContradiction fun hlt => by
              have eq := h r' (by omega) hr'_lt
              unfold revWord at eq; rw [hBall] at eq
              exact hr'_ne hr'_lt eq.symm
          · intro hge
            refine ⟨hs1, hs2, fun i h1 h2 => ?_⟩
            have heq := (hr'_eq i (by omega) h2).symm
            unfold revWord; rw [hBall]; exact heq
        exact Classical.byContradiction fun hne => by
          by_cases hlt : r' < r
          · have := tailSum_strict_mono (q := q) (by omega) hlt; omega
          · have := tailSum_strict_mono (q := q) (by omega) (show r < r' by omega); omega
      refine ⟨c, hBall, hsurjA, hAA_zero, ?_⟩
      by_cases hpr : p = l - q + 1
      · left
        intro i hi
        exact hp'_eq i.val (by omega) i.isLt
      · right
        have hrr : r = l - q + 1 := by omega
        intro i hi
        have hr0 := hr'_eq (l - 1 - i.val) (by omega) (by omega)
        unfold revWord at hr0
        have idx : (⟨l - 1 - (l - 1 - i.val), by omega⟩ : Fin l) = i := Fin.ext (by dsimp; omega)
        rwa [idx] at hr0
    · exfalso
      have hl3 : 3 ≤ l :=
        Classical.byContradiction fun hlt => by
          have hl2 : l = 2 := by omega
          subst hl2
          exact nonconst_impossible_l2 A B hB hgt
      by_cases hq3 : 3 ≤ q
      · have h3den := three_mul_denom_gt_pow_qge3 hq3 hl3 A B hgt
        have h3b := three_mul_corr_lt_cMax hq3 hl3 hB
        have hcm_lt : cMax q l < q ^ l := cMax_lt_pow hq (by omega)
        have hcm_pos : (0 : Int) < (cMax q l : Int) := Int.ofNat_lt.mpr (cMax_pos (by omega) hl)
        have hcm2_pos : (0 : Int) < (cMax q l : Int) ^ 2 := by
          rw [int_sq_eq_mul]; exact Int.mul_pos hcm_pos hcm_pos
        have hd_le : dFull q l ≤ 3 * (q ^ l : Int) := by
          unfold dFull; rw [← Int.natCast_pow q l]; omega
        have hd_nn : (0 : Int) ≤ dFull q l := by
          unfold dFull
          have : tailSum q (l - q + 1) ≤ cMax q l := tailSum_mono q (by omega)
          rw [← Int.natCast_pow q l]; omega
        have hdiff_nat : 3 * (corr q l B B - corr q l A A) < cMax q l := by omega
        have hsq_nat : 9 * ((corr q l B B - corr q l A A) * (corr q l B B - corr q l A A)) ≤
            cMax q l * cMax q l := by
          have hlt := nat_sq_lt_sq hdiff_nat
          have heq_m : (3 * (corr q l B B - corr q l A A)) * (3 * (corr q l B B - corr q l A A)) =
              9 * ((corr q l B B - corr q l A A) * (corr q l B B - corr q l A A)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (corr q l B B - corr q l A A) 3, ← Nat.mul_assoc]
          omega
        have hsq : 9 * ((corr q l B B : Int) - corr q l A A) ^ 2 ≤ (cMax q l : Int) ^ 2 := by
          rw [int_ofNat_sub_eq (by omega), int_sq_eq_mul, int_sq_eq_mul]
          exact_mod_cast hsq_nat
        have h1 : 9 * (dFull q l * ((corr q l B B : Int) - corr q l A A) ^ 2) ≤
            dFull q l * (cMax q l : Int) ^ 2 := by
          have h := Int.mul_le_mul_of_nonneg_left hsq hd_nn
          have hc : 9 * (dFull q l * ((corr q l B B : Int) - corr q l A A) ^ 2) =
              dFull q l * (9 * ((corr q l B B : Int) - corr q l A A) ^ 2) := by
            rw [← Int.mul_assoc, Int.mul_comm 9 (dFull q l), Int.mul_assoc]
          rwa [hc]
        have h2 : dFull q l * (cMax q l : Int) ^ 2 ≤ 3 * (q ^ l : Int) * (cMax q l : Int) ^ 2 :=
          Int.mul_le_mul_of_nonneg_right hd_le (Int.le_of_lt hcm2_pos)
        have h3 : 3 * (q ^ l : Int) * (cMax q l : Int) ^ 2 <
            9 * ((cMax q l : Int) ^ 2 * denomInt q l A B) := by
          have h := int_mul_lt_mul_of_pos_left
            (Int.mul_pos (by omega : (0 : Int) < 3) hcm2_pos) h3den
          have hc1 : 3 * (cMax q l : Int) ^ 2 * (q ^ l : Int) =
              3 * (q ^ l : Int) * (cMax q l : Int) ^ 2 := by
            rw [Int.mul_assoc, Int.mul_comm ((cMax q l : Int) ^ 2) (q ^ l : Int), ← Int.mul_assoc]
          have hc2 : 3 * (cMax q l : Int) ^ 2 * (3 * denomInt q l A B) =
              9 * ((cMax q l : Int) ^ 2 * denomInt q l A B) := by
            rw [← Int.mul_assoc, Int.mul_right_comm 3 ((cMax q l : Int) ^ 2) 3, Int.mul_assoc]
            change (9 : Int) * ((cMax q l : Int) ^ 2 * denomInt q l A B) = _
            rfl
          rw [hc1, hc2] at h
          exact h
        omega
      · have hq2 : q = 2 := by omega
        subst hq2
        have hd_eq : dFull 2 l = (2 ^ l : Int) := by
          unfold dFull cMax
          rw [show l - 2 + 1 = l - 1 by omega]
          exact Int.add_sub_cancel _ _
        rw [hd_eq] at heq
        have ⟨_, hlt⟩ := nonconst_strict_bound hq hl3 A B hB hgt
        exact absurd heq (Int.ne_of_lt hlt)
  · rintro ⟨c, hBall, hsurjA, hAA_zero, hAshape⟩
    have hBconst : isConst B := fun i j => by rw [hBall i, hBall j]
    rcases case1_const_B hq hl A B hBconst hgt with ⟨p, r, hp_lt, hr_lt, hcB, hcBA, hcAB, hcAA_ge, _, hfull, _⟩
    have ⟨hp_bd, hr_bd⟩ := hfull hcov
    have hmin_zero : min p r = 0 :=
      Classical.byContradiction fun hne => by
        have h1 : tailSum q 1 ≤ tailSum q (min p r) := tailSum_mono q (by omega)
        have h2 : tailSum q 1 = q := by rw [tailSum_succ, tailSum_zero, Nat.zero_add, Nat.pow_one]
        omega
    rcases hAshape with hpre | hsuf
    · have hp_ge : l - q + 1 ≤ p :=
        Classical.byContradiction fun hlt => by
          have hp_lt_m : p < l - q + 1 := by omega
          have hpos_BA : tailSum q (l - q + 1) ≤ corr q l B A := by
            apply corr_ge_tailSum_of_suffix B A (l - q + 1) (by omega)
            intro s hs1 hs2 hge
            apply (hasShift_true_iff B A s).mpr
            exact ⟨hs1, hs2, fun i h1 h2 => by rw [hBall, hpre ⟨i, h2⟩ (by dsimp; omega)]⟩
          have := tailSum_strict_mono (q := q) (by omega) hp_lt_m
          omega
      have hp_eq_val : p = l - q + 1 := by omega
      have hr_eq_zero : r = 0 := by omega
      have hcBA_val : corr q l B A = tailSum q (l - q + 1) := by rw [hcBA, hp_eq_val]
      have hcAB_val : corr q l A B = 0 := by rw [hcAB, hr_eq_zero, tailSum_zero]
      have hden_val : denomInt q l A B = dFull q l := by
        unfold denomInt dFull
        rw [hcB, hAA_zero, hcBA_val, hcAB_val]
        omega
      rw [hcB, hAA_zero, hden_val]
      have hsub : ((cMax q l : Int) - (0 : Nat)) = (cMax q l : Int) := by omega
      rw [hsub, Int.mul_comm]
    · have hr_ge : l - q + 1 ≤ r :=
        Classical.byContradiction fun hlt => by
          have hr_lt_m : r < l - q + 1 := by omega
          have hpos_AB : tailSum q (l - q + 1) ≤ corr q l A B := by
            apply corr_ge_tailSum_of_suffix A B (l - q + 1) (by omega)
            intro s hs1 hs2 hge
            apply (hasShift_true_iff A B s).mpr
            exact ⟨hs1, hs2, fun i h1 h2 => by rw [hsuf ⟨s + i, h1⟩ (by dsimp; omega), hBall]⟩
          have := tailSum_strict_mono (q := q) (by omega) hr_lt_m
          omega
      have hr_eq_val : r = l - q + 1 := by omega
      have hp_eq_zero : p = 0 := by omega
      have hcAB_val : corr q l A B = tailSum q (l - q + 1) := by rw [hcAB, hr_eq_val]
      have hcBA_val : corr q l B A = 0 := by rw [hcBA, hp_eq_zero, tailSum_zero]
      have hden_val : denomInt q l A B = dFull q l := by
        unfold denomInt dFull
        rw [hcB, hAA_zero, hcBA_val, hcAB_val]
        omega
      rw [hcB, hAA_zero, hden_val]
      have hsub : ((cMax q l : Int) - (0 : Nat)) = (cMax q l : Int) := by omega
      rw [hsub, Int.mul_comm]

/-- **Theorem 5 (Boundary Case `l = q - 1`, `q ≥ 3`, matching `q = 3, l = 2` in `oLittMihai3.txt`).**
    When `l = q - 1` and `A, B` together cover all `q` letters with `corr B B > corr A A`:
    1. `(q^l + cMax) · (corr B B - corr A A)^2 ≤ cMax^2 · denomInt`, and
    2. equality holds iff `B` is constant (forcing `A` to be a bijection onto `Fin q \ {c}`). -/
theorem zeilberger_full_alphabet_q_minus_one {q : Nat} (hq : 3 ≤ q)
    (A B : Fin (q - 1) → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin (q - 1), A i = x) ∨ (∃ i : Fin (q - 1), B i = x))
    (hgt : corr q (q - 1) B B > corr q (q - 1) A A) :
    ((q ^ (q - 1) : Int) + cMax q (q - 1)) *
      ((corr q (q - 1) B B : Int) - corr q (q - 1) A A) ^ 2 ≤
        (cMax q (q - 1) : Int) ^ 2 * denomInt q (q - 1) A B ∧
    (((q ^ (q - 1) : Int) + cMax q (q - 1)) *
      ((corr q (q - 1) B B : Int) - corr q (q - 1) A A) ^ 2 =
        (cMax q (q - 1) : Int) ^ 2 * denomInt q (q - 1) A B ↔ isConst B) := by
  have hl : 2 ≤ q - 1 := by omega
  have hcase_const : isConst B →
      corr q (q - 1) B B = cMax q (q - 1) ∧
      corr q (q - 1) A A = 0 ∧
      denomInt q (q - 1) A B = (q ^ (q - 1) : Int) + cMax q (q - 1) := by
    intro hB
    rcases case1_const_B (by omega) hl A B hB hgt with ⟨p, r, _, _, hcB, hcBA, hcAB, _, _, _, _⟩
    let c : Fin q := B ⟨0, by omega⟩
    have hBall : ∀ i : Fin (q - 1), B i = c := fun i => hB i ⟨0, by omega⟩
    have hsurjA : ∀ x : Fin q, x ≠ c → ∃ i : Fin (q - 1), A i = x := by
      intro x hxc
      rcases hcov x with h1 | ⟨i, hi⟩
      · exact h1
      · exfalso; rw [hBall] at hi; exact hxc hi.symm
    have hlen_sub : ∀ (xs ys : List (Fin q)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
        xs.length ≤ ys.length := by
      intro xs
      induction xs with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as ih =>
        intro ys hnd' hs
        rw [List.nodup_cons] at hnd'
        have ha : a ∈ ys := hs a (List.mem_cons_self ..)
        have hs' : ∀ x ∈ as, x ∈ ys.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun h => hnd'.1 (by rwa [← h]))).mpr (hs x (List.mem_cons_of_mem _ hx))
        have h1 := ih (ys.erase a) hnd'.2 hs'
        have h2 := List.length_erase_of_mem ha
        have hpos := List.length_pos_of_mem ha
        simp only [List.length_cons]; omega
    have hlen_filt : ∀ {n : Nat} (t : Fin n),
        ((List.finRange n).filter (fun x => decide (x ≠ t))).length + 1 = n := by
      intro n t
      have haux : ∀ (xs : List (Fin n)), xs.Nodup → t ∈ xs →
          (xs.filter (fun x => decide (x ≠ t))).length + 1 = xs.length := by
        intro xs
        induction xs with
        | nil => intro _ ht; cases ht
        | cons a as ih =>
          intro hnd' ht
          rw [List.nodup_cons] at hnd'
          rw [List.filter_cons]
          by_cases hat : a = t
          · subst hat
            have hfilt : as.filter (fun x => decide (x ≠ a)) = as :=
              List.filter_eq_self.mpr fun x hx => by
                simp [show x ≠ a from fun h => hnd'.1 (h ▸ hx)]
            simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
                       hfilt, List.length_cons]
          · have ht' : t ∈ as := by
              cases List.mem_cons.mp ht with
              | inl h => exact absurd h.symm hat
              | inr h => exact h
            have := ih hnd'.2 ht'
            simp only [ne_eq, hat, not_false_eq_true, decide_true, ite_true, List.length_cons]
            exact congrArg (· + 1) this
      have := haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange t)
      rwa [List.length_finRange] at this
    -- A is injective (pigeonhole: domain size q-1, covers Fin q \ {c} of size q-1)
    have hinj : ∀ i j : Fin (q - 1), A i = A j → i = j := by
      intro i j hij
      exact Classical.byContradiction fun hne => by
        let domNoJ : List (Fin (q - 1)) := (List.finRange (q - 1)).filter (fun k => decide (k ≠ j))
        let img : List (Fin q) := domNoJ.map A
        let allOther : List (Fin q) := (List.finRange q).filter (fun x => decide (x ≠ c))
        have hsub : ∀ x ∈ allOther, x ∈ img := by
          intro x hx
          have hxc : x ≠ c := by simpa using (List.mem_filter.mp hx).2
          rcases hsurjA x hxc with ⟨k, hk⟩
          apply List.mem_map.mpr
          by_cases hkj : k = j
          · subst hkj
            refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hne]⟩, by rw [hij, hk]⟩
          · refine ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hkj]⟩, hk⟩
        have hle := hlen_sub allOther img ((List.nodup_finRange q).filter _) hsub
        have hlen_all : allOther.length + 1 = q := hlen_filt c
        have hlen_dom : domNoJ.length + 1 = q - 1 := hlen_filt j
        have hlen_img : img.length = domNoJ.length := List.length_map _
        omega
    -- A never takes the value c (otherwise its image on q-1 points would contain c AND all q-1 other letters!)
    have hA_ne_c : ∀ i : Fin (q - 1), A i ≠ c := by
      intro i hi
      let domNoI : List (Fin (q - 1)) := (List.finRange (q - 1)).filter (fun k => decide (k ≠ i))
      let img : List (Fin q) := domNoI.map A
      let allOther : List (Fin q) := (List.finRange q).filter (fun x => decide (x ≠ c))
      have hsub : ∀ x ∈ allOther, x ∈ img := by
        intro x hx
        have hxc : x ≠ c := by simpa using (List.mem_filter.mp hx).2
        rcases hsurjA x hxc with ⟨k, hk⟩
        have hki : k ≠ i := fun h => hxc (by rw [← hk, h, hi])
        exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hki]⟩, hk⟩
      have hle := hlen_sub allOther img ((List.nodup_finRange q).filter _) hsub
      have hlen_all : allOther.length + 1 = q := hlen_filt c
      have hlen_dom : domNoI.length + 1 = q - 1 := hlen_filt i
      have hlen_img : img.length = domNoI.length := List.length_map _
      omega
    have hcBA0 : corr q (q - 1) B A = 0 := by
      apply corr_eq_zero_of_all_false
      intro s hs1 hs2
      apply hasShift_false_of_witness B A s 0 (by omega) (by omega)
      rw [hBall]; exact (hA_ne_c ⟨0, by omega⟩).symm
    have hcAB0 : corr q (q - 1) A B = 0 := by
      apply corr_eq_zero_of_all_false
      intro s hs1 hs2
      apply hasShift_false_of_witness A B s 0 (by omega) (by omega)
      rw [hBall]; exact hA_ne_c ⟨s + 0, by omega⟩
    have hAA0 : corr q (q - 1) A A = 0 := by
      apply corr_eq_zero_of_all_false
      intro s hs1 hs2
      apply hasShift_false_of_witness A A s 0 (by omega) (by omega)
      intro heq
      have hidx := hinj ⟨s + 0, by omega⟩ ⟨0, by omega⟩ heq
      have := congrArg Fin.val hidx
      dsimp at this
      omega
    have hden_eq : denomInt q (q - 1) A B = (q ^ (q - 1) : Int) + cMax q (q - 1) := by
      unfold denomInt
      rw [hcB, hAA0, hcBA0, hcAB0]
      omega
    exact ⟨hcB, hAA0, hden_eq⟩
  have hcase_nonconst : ¬ isConst B →
      ((q ^ (q - 1) : Int) + cMax q (q - 1)) *
        ((corr q (q - 1) B B : Int) - corr q (q - 1) A A) ^ 2 <
          (cMax q (q - 1) : Int) ^ 2 * denomInt q (q - 1) A B := by
    intro hB
    have hl3 : 3 ≤ q - 1 :=
      Classical.byContradiction fun hlt => by
        have hl2 : q - 1 = 2 := by omega
        have hzero : corr q (q - 1) B B = 0 := by
          apply corr_eq_zero_of_all_false
          intro s hs1 hs2
          have hs_eq : s = 1 := by omega
          subst hs_eq
          exact nonconst_hasShift_one_false hl hB
        omega
    have h3den := three_mul_denom_gt_pow_qge3 hq hl3 A B hgt
    have h3b := three_mul_corr_lt_cMax hq hl3 hB
    have hcm_lt : cMax q (q - 1) < q ^ (q - 1) := cMax_lt_pow (by omega) (by omega)
    have hcm_pos : (0 : Int) < (cMax q (q - 1) : Int) := Int.ofNat_lt.mpr (cMax_pos (by omega) hl)
    have hcm2_pos : (0 : Int) < (cMax q (q - 1) : Int) ^ 2 := by
      rw [int_sq_eq_mul]; exact Int.mul_pos hcm_pos hcm_pos
    have hd_le : (q ^ (q - 1) : Int) + cMax q (q - 1) ≤ 3 * (q ^ (q - 1) : Int) := by
      rw [← Int.natCast_pow q (q - 1)]; omega
    have hd_nn : (0 : Int) ≤ (q ^ (q - 1) : Int) + cMax q (q - 1) := by
      rw [← Int.natCast_pow q (q - 1)]; omega
    have hdiff_nat : 3 * (corr q (q - 1) B B - corr q (q - 1) A A) < cMax q (q - 1) := by omega
    have hsq_nat : 9 * ((corr q (q - 1) B B - corr q (q - 1) A A) *
        (corr q (q - 1) B B - corr q (q - 1) A A)) ≤ cMax q (q - 1) * cMax q (q - 1) := by
      have hlt := nat_sq_lt_sq hdiff_nat
      have heq_m : (3 * (corr q (q - 1) B B - corr q (q - 1) A A)) *
          (3 * (corr q (q - 1) B B - corr q (q - 1) A A)) =
          9 * ((corr q (q - 1) B B - corr q (q - 1) A A) *
          (corr q (q - 1) B B - corr q (q - 1) A A)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (corr q (q - 1) B B - corr q (q - 1) A A) 3, ← Nat.mul_assoc]
      omega
    have hsq : 9 * ((corr q (q - 1) B B : Int) - corr q (q - 1) A A) ^ 2 ≤
        (cMax q (q - 1) : Int) ^ 2 := by
      rw [int_ofNat_sub_eq (by omega), int_sq_eq_mul, int_sq_eq_mul]
      exact_mod_cast hsq_nat
    have h1 : 9 * (((q ^ (q - 1) : Int) + cMax q (q - 1)) *
        ((corr q (q - 1) B B : Int) - corr q (q - 1) A A) ^ 2) ≤
        ((q ^ (q - 1) : Int) + cMax q (q - 1)) * (cMax q (q - 1) : Int) ^ 2 := by
      have h := Int.mul_le_mul_of_nonneg_left hsq hd_nn
      have hc : 9 * (((q ^ (q - 1) : Int) + cMax q (q - 1)) *
          ((corr q (q - 1) B B : Int) - corr q (q - 1) A A) ^ 2) =
          ((q ^ (q - 1) : Int) + cMax q (q - 1)) *
          (9 * ((corr q (q - 1) B B : Int) - corr q (q - 1) A A) ^ 2) := by
        rw [← Int.mul_assoc, Int.mul_comm 9 _, Int.mul_assoc]
      rwa [hc]
    have h2 : ((q ^ (q - 1) : Int) + cMax q (q - 1)) * (cMax q (q - 1) : Int) ^ 2 ≤
        3 * (q ^ (q - 1) : Int) * (cMax q (q - 1) : Int) ^ 2 :=
      Int.mul_le_mul_of_nonneg_right hd_le (Int.le_of_lt hcm2_pos)
    have h3 : 3 * (q ^ (q - 1) : Int) * (cMax q (q - 1) : Int) ^ 2 <
        9 * ((cMax q (q - 1) : Int) ^ 2 * denomInt q (q - 1) A B) := by
      have h := int_mul_lt_mul_of_pos_left
        (Int.mul_pos (by omega : (0 : Int) < 3) hcm2_pos) h3den
      have hc1 : 3 * (cMax q (q - 1) : Int) ^ 2 * (q ^ (q - 1) : Int) =
          3 * (q ^ (q - 1) : Int) * (cMax q (q - 1) : Int) ^ 2 := by
        rw [Int.mul_assoc, Int.mul_comm ((cMax q (q - 1) : Int) ^ 2) (q ^ (q - 1) : Int), ← Int.mul_assoc]
      have hc2 : 3 * (cMax q (q - 1) : Int) ^ 2 * (3 * denomInt q (q - 1) A B) =
          9 * ((cMax q (q - 1) : Int) ^ 2 * denomInt q (q - 1) A B) := by
        rw [← Int.mul_assoc, Int.mul_right_comm 3 ((cMax q (q - 1) : Int) ^ 2) 3, Int.mul_assoc]
        change (9 : Int) * ((cMax q (q - 1) : Int) ^ 2 * denomInt q (q - 1) A B) = _
        rfl
      rw [hc1, hc2] at h
      exact h
    omega
  constructor
  · by_cases hB : isConst B
    · rcases hcase_const hB with ⟨hcB, hAA0, hden⟩
      rw [hcB, hAA0, hden]
      have hsub : ((cMax q (q - 1) : Int) - (0 : Nat)) = (cMax q (q - 1) : Int) := by omega
      rw [hsub, Int.mul_comm]
      exact Int.le_refl _
    · exact Int.le_of_lt (hcase_nonconst hB)
  · constructor
    · intro heq
      by_cases hB : isConst B
      · exact hB
      · have hlt := hcase_nonconst hB; omega
    · intro hB
      rcases hcase_const hB with ⟨hcB, hAA0, hden⟩
      rw [hcB, hAA0, hden]
      have hsub : ((cMax q (q - 1) : Int) - (0 : Nat)) = (cMax q (q - 1) : Int) := by omega
      rw [hsub, Int.mul_comm]

#print axioms zeilberger_most_unfair_bet
#print axioms zeilberger_most_unfair_bet_eq_iff
#print axioms zeilberger_full_alphabet_bound
#print axioms full_alphabet_extremal_attains
#print axioms zeilberger_full_alphabet_eq_iff
#print axioms zeilberger_full_alphabet_q_minus_one

/-!
### Words that use the whole alphabet when it is large

Here `l + 2 ≤ q` and the words `A`, `B` of length `l` together use the `q` letters. Put `d = q - l`.
* `large_alphabet_bound`: if `q < 2 l`, the unfairness is at most the one of the pairs of `isBlockPair`:
  `B` repeats a block of `d` different letters and `A` has the other `l` letters, once each.
* `large_alphabet_eq_iff`: only those pairs attain it.
* `very_large_alphabet_fair`: if `2 l ≤ q`, both words have correlation zero.
-/
/-! ### Counting letters -/

theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro ys _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro ys hnd hsub
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have h := ih (ys.erase x) hnd'.2 (by
      intro y hy
      have hne : y ≠ x := fun h => hnd'.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy)))
    have hlen := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem le_of_cover {q : Nat} (f : Nat → Fin q) (m : Nat)
    (h : ∀ x : Fin q, ∃ i, i < m ∧ f i = x) : q ≤ m := by
  have := nodup_length_le (List.finRange q) ((List.range m).map f) (List.nodup_finRange q) (by
    intro x _
    obtain ⟨i, hi, hx⟩ := h x
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hx⟩)
  simpa using this

theorem inj_of_cover {q : Nat} (f : Nat → Fin q)
    (h : ∀ x : Fin q, ∃ i, i < q ∧ f i = x) {i j : Nat} (hi : i < q) (hj : j < q)
    (hij : f i = f j) : i = j := by
  apply Decidable.byContradiction
  intro hne
  have h2 := nodup_length_le (List.finRange q) (((List.range q).erase j).map f) (List.nodup_finRange q) (by
    intro x _
    obtain ⟨k, hk, hx⟩ := h x
    by_cases hkj : k = j
    · exact List.mem_map.mpr ⟨i, (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr hi), by rw [hij, ← hkj, hx]⟩
    · exact List.mem_map.mpr ⟨k, (List.mem_erase_of_ne hkj).mpr (List.mem_range.mpr hk), hx⟩)
  have h3 := List.length_erase_of_mem (List.mem_range.mpr hj)
  simp only [List.length_map, List.length_finRange, List.length_range] at h2 h3
  omega

/-! ### The extremal pairs -/

/-- `∑ q^(l-s)` over the multiples `s` of `d` with `1 ≤ s ≤ n`. -/
def blockAux (q l d : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => blockAux q l d s + if d ∣ s + 1 then q ^ (l - (s + 1)) else 0

/-- The correlation of a word of length `l` that repeats a block of `q - l` different letters. -/
def blockCorr (q l : Nat) : Nat := blockAux q l (q - l) (l - 1)

/-- `B` repeats a block of `q - l` different letters, and `A` has `l` different letters that are not in `B`. -/
def isBlockPair {l q : Nat} (A B : Fin l → Fin q) : Prop :=
  (∀ i j : Fin l, B i = B j ↔ i.val % (q - l) = j.val % (q - l)) ∧
  (∀ i j : Fin l, A i = A j → i = j) ∧ (∀ i j : Fin l, A i ≠ B j)

theorem blockAux_succ (q l d s : Nat) :
    blockAux q l d (s + 1) = blockAux q l d s + if d ∣ s + 1 then q ^ (l - (s + 1)) else 0 := rfl

theorem blockAux_mono (q l d : Nat) {n m : Nat} (h : n ≤ m) : blockAux q l d n ≤ blockAux q l d m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem corrAux_eq_blockAux {q l : Nat} (d : Nat) (u v : Fin l → Fin q) (n : Nat)
    (h : ∀ s, 1 ≤ s → s ≤ n → (hasShift u v s = true ↔ d ∣ s)) :
    corrAux q l u v n = blockAux q l d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := h (n + 1) (by omega) (by omega)
    rw [corrAux_succ, ih (fun s a b => h s a (by omega)), blockAux_succ]
    by_cases hd : d ∣ n + 1
    · rw [ite_eq_left (h1.mpr hd), ite_eq_left hd]
    · rw [ite_eq_right (fun hs => hd (h1.mp hs)), ite_eq_right hd]

theorem pow_le_blockCorr {q l : Nat} (h1 : l < q) (h2 : q < 2 * l) :
    q ^ (l - (q - l)) ≤ blockCorr q l := by
  obtain ⟨d, hd⟩ : ∃ d, q - l = d + 1 := ⟨q - l - 1, by omega⟩
  have hm := blockAux_mono q l (q - l) (n := d + 1) (m := l - 1) (by omega)
  have hs : blockAux q l (q - l) (d + 1) = blockAux q l (q - l) d + q ^ (l - (d + 1)) := by
    show blockAux q l (q - l) d + (if (q - l) ∣ d + 1 then _ else _) = _
    rw [ite_eq_left (by rw [hd]; exact Nat.dvd_refl _)]
  unfold blockCorr
  rw [hd] at hm hs ⊢
  omega

/-! ### The periods of a word -/

/-- The letters of `A`, and then those of `B`. -/
def both {l q : Nat} (hl : 0 < l) (A B : Fin l → Fin q) (i : Nat) : Fin q :=
  if h : i < l then A ⟨i, h⟩ else B ⟨(i - l) % l, Nat.mod_lt _ hl⟩

theorem shift_mod {l q s : Nat} (B : Fin l → Fin q) (h : hasShift B B s = true) :
    ∀ (i : Nat) (hi : i < l), B ⟨i, hi⟩ = B ⟨i % s, Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi⟩ := by
  obtain ⟨hs1, _, hs⟩ := (hasShift_true_iff B B s).mp h
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases his : i < s
    · congr 1; exact Fin.ext (Nat.mod_eq_of_lt his).symm
    · have h1 := hs (i - s) (by omega) (by omega)
      have h2 := ih (i - s) (by omega) (by omega)
      have e1 : (⟨s + (i - s), by omega⟩ : Fin l) = ⟨i, hi⟩ := Fin.ext (by show s + (i - s) = i; omega)
      rw [e1] at h1
      rw [h1, h2]
      congr 1; exact Fin.ext (Nat.mod_eq_sub_mod (by omega)).symm

theorem cover_of_shift {l q s : Nat} (hl : 0 < l) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (h : hasShift B B s = true) : ∀ x : Fin q, ∃ i, i < l + s ∧ both hl A B i = x := by
  obtain ⟨hs1, hs2, _⟩ := (hasShift_true_iff B B s).mp h
  intro x
  rcases hcov x with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨i.val, by omega, by unfold both; rw [dite_eq_left i.isLt]; exact hi⟩
  · have hlt : i.val % s < s := Nat.mod_lt _ (by omega)
    refine ⟨l + i.val % s, by omega, ?_⟩
    unfold both
    rw [dite_eq_right (by omega), ← hi, shift_mod B h i.val i.isLt]
    congr 1; apply Fin.ext
    show (l + i.val % s - l) % l = i.val % s
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)]

theorem no_short_shift {l q s : Nat} (hl : 0 < l) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (hs : l + s < q) : hasShift B B s = false := by
  cases h : hasShift B B s
  · rfl
  · have := le_of_cover _ _ (cover_of_shift hl A B hcov h); omega

/-- If the alphabet has at least `2 l` letters, no word of the pair overlaps itself and the bet is fair. -/
theorem very_large_alphabet_fair {l q : Nat} (hl : 2 ≤ l) (hq : 2 * l ≤ q) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x)) :
    corr q l A A = 0 ∧ corr q l B B = 0 :=
  ⟨corr_eq_zero_of_all_false _ _ fun _ _ h2 =>
      no_short_shift (by omega) B A (fun x => (hcov x).symm) (by omega),
   corr_eq_zero_of_all_false _ _ fun _ _ h2 => no_short_shift (by omega) A B hcov (by omega)⟩

theorem blockPair_of_shift {l q : Nat} (h1 : l < q) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (h : hasShift B B (q - l) = true) : isBlockPair A B := by
  obtain ⟨hs1, hs2, _⟩ := (hasShift_true_iff B B (q - l)).mp h
  have hl : 0 < l := by omega
  have hc := cover_of_shift hl A B hcov h
  have e : l + (q - l) = q := by omega
  rw [e] at hc
  have inj := @inj_of_cover q (both hl A B) hc
  have bA : ∀ i : Fin l, both hl A B i.val = A i := fun i => by unfold both; rw [dite_eq_left i.isLt]
  have bB : ∀ i : Fin l, both hl A B (l + i.val % (q - l)) = B i := fun i => by
    have hlt : i.val % (q - l) < q - l := Nat.mod_lt _ (by omega)
    unfold both
    rw [dite_eq_right (by omega), shift_mod B h i.val i.isLt]
    congr 1; apply Fin.ext
    show (l + i.val % (q - l) - l) % l = i.val % (q - l)
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)]
  have lt : ∀ i : Fin l, i.val % (q - l) < q - l := fun i => Nat.mod_lt _ (by omega)
  refine ⟨fun i j => ⟨fun hij => ?_, fun hij => ?_⟩, fun i j hij => ?_, fun i j hij => ?_⟩
  · have := inj (i := l + i.val % (q - l)) (j := l + j.val % (q - l))
      (by have := lt i; omega) (by have := lt j; omega) (by rw [bB, bB, hij])
    omega
  · rw [← bB i, ← bB j, hij]
  · exact Fin.ext (inj (by have := i.isLt; omega) (by have := j.isLt; omega) (by rw [bA, bA, hij]))
  · have := inj (i := i.val) (j := l + j.val % (q - l))
      (by have := i.isLt; omega) (by have := lt j; omega) (by rw [bA, bB, hij])
    have := i.isLt; omega

theorem blockPair_values {l q : Nat} (A B : Fin l → Fin q) (h : isBlockPair A B) :
    corr q l A A = 0 ∧ corr q l A B = 0 ∧ corr q l B A = 0 ∧ corr q l B B = blockCorr q l := by
  obtain ⟨hB, hA, hAB⟩ := h
  refine ⟨corr_eq_zero_of_all_false _ _ fun s h1 h2 => ?_, corr_eq_zero_of_all_false _ _ fun s h1 h2 => ?_,
    corr_eq_zero_of_all_false _ _ fun s h1 h2 => ?_, ?_⟩
  · exact hasShift_false_of_witness A A s 0 (by omega) (by omega) fun he => by
      have := congrArg Fin.val (hA _ _ he); simp only at this; omega
  · exact hasShift_false_of_witness A B s 0 (by omega) (by omega) (hAB _ _)
  · exact hasShift_false_of_witness B A s 0 (by omega) (by omega) fun he => hAB _ _ he.symm
  · refine corrAux_eq_blockAux (q - l) B B (l - 1) fun s hs1 hs2 => ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨_, _, hf⟩ := (hasShift_true_iff B B s).mp hs
      have := (hB _ _).mp (hf 0 (by omega) (by omega))
      simp only [Nat.add_zero, Nat.zero_mod] at this
      exact Nat.dvd_of_mod_eq_zero this
    · refine (hasShift_true_iff B B s).mpr ⟨hs1, by omega, fun i hi1 hi2 => (hB _ _).mpr ?_⟩
      show (s + i) % (q - l) = i % (q - l)
      obtain ⟨k, rfl⟩ := hs
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]

/-! ### The bound -/

theorem strict_of_no_block {l q : Nat} (hl : 2 ≤ l) (h1 : l + 2 ≤ q) (h2 : q < 2 * l) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (hgt : corr q l B B > corr q l A A) (hd : hasShift B B (q - l) = false) :
    ((q ^ l : Int) + blockCorr q l) * ((corr q l B B : Int) - corr q l A A) ^ 2 <
      (blockCorr q l : Int) ^ 2 * denomInt q l A B := by
  have hT := corr_le_tailSum_of_zero_prefix (by omega) B B (q - l) (by omega) (fun s _ hs => by
    by_cases he : s = q - l
    · rw [he]; exact hd
    · exact no_short_shift (by omega) A B hcov (by omega))
  have htel := tailSum_telescope (q := q) (by omega) (l - 1 - (q - l))
  have he : l - 1 - (q - l) + 1 = l - (q - l) := by omega
  rw [he] at htel
  have hpow := pow_le_blockCorr (q := q) (l := l) (by omega) h2
  have h3T : 3 * tailSum q (l - 1 - (q - l)) ≤ (q - 1) * tailSum q (l - 1 - (q - l)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hx : 3 * (corr q l B B - corr q l A A) < blockCorr q l := by omega
  have hCl : blockCorr q l ≤ 2 * q ^ l := by
    have h : ∀ n, n < l → blockAux q l (q - l) n + tailSum q (l - 1 - n) ≤ tailSum q (l - 1) := by
      intro n
      induction n with
      | zero => intro _; show 0 + _ ≤ _; simp
      | succ n ih =>
        intro hn
        have := ih (by omega)
        have hstep := tailSum_step_desc q l n hn
        show blockAux q l (q - l) n + (if (q - l) ∣ n + 1 then _ else _) + _ ≤ _
        split <;> omega
    have a := h (l - 1) (by omega)
    have b := cMax_lt_pow (q := q) (l := l) (by omega) (by omega)
    unfold cMax at b
    unfold blockCorr
    omega
  have hD := three_mul_denom_gt_pow_qge3 (by omega) (by omega) A B hgt
  have hsub : (corr q l B B : Int) - corr q l A A = ((corr q l B B - corr q l A A : Nat) : Int) := by omega
  rw [hsub]
  generalize corr q l B B - corr q l A A = x at hx
  generalize blockCorr q l = C at hx hCl
  generalize denomInt q l A B = D at hD
  have hCl' : (C : Int) ≤ 2 * (q ^ l : Int) := by exact_mod_cast hCl
  have hq0 : (0 : Int) ≤ (q ^ l : Int) := by exact_mod_cast Nat.zero_le (q ^ l)
  generalize (q ^ l : Int) = Q at hD hCl' hq0
  have hx' : 3 * (x : Int) < C := by exact_mod_cast hx
  have hx0 : (0 : Int) ≤ x := Int.natCast_nonneg x
  rw [int_sq_eq_mul, int_sq_eq_mul]
  have s1 : (3 * (x : Int)) * (3 * x) ≤ (C : Int) * C :=
    int_mul_le_mul_nonneg (by omega) (by omega) (by omega) (by omega)
  have s2 : (Q + C) * ((3 * (x : Int)) * (3 * x)) ≤ (3 * Q) * ((C : Int) * C) :=
    int_mul_le_mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)) (by omega) s1
  have hCC : (0 : Int) < (C : Int) * C := Int.mul_pos (by omega) (by omega)
  have s3 : (3 * Q) * ((C : Int) * C) < (9 * D) * ((C : Int) * C) :=
    int_mul_lt_mul_of_pos_right (by omega) hCC
  have e1 : (Q + C) * ((3 * (x : Int)) * (3 * x)) = 9 * ((Q + C) * ((x : Int) * x)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm _ (3 : Int)]; omega
  have e2 : (9 * D) * ((C : Int) * C) = 9 * ((C : Int) * C * D) := by
    rw [Int.mul_assoc, Int.mul_comm D]
  omega

theorem block_eq {l q : Nat} (A B : Fin l → Fin q) (h : isBlockPair A B) :
    ((q ^ l : Int) + blockCorr q l) * ((corr q l B B : Int) - corr q l A A) ^ 2 =
      (blockCorr q l : Int) ^ 2 * denomInt q l A B := by
  obtain ⟨a, b, c, e⟩ := blockPair_values A B h
  unfold denomInt
  rw [a, b, c, e]
  simp only [Int.natCast_zero, Int.sub_zero, Int.add_zero]
  exact Int.mul_comm _ _

/-- The most unfair bet that uses the whole alphabet, for `l + 2 ≤ q < 2 l`. -/
theorem large_alphabet_bound {l q : Nat} (h1 : l + 2 ≤ q) (h2 : q < 2 * l) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (hgt : corr q l B B > corr q l A A) :
    ((q ^ l : Int) + blockCorr q l) * ((corr q l B B : Int) - corr q l A A) ^ 2 ≤
      (blockCorr q l : Int) ^ 2 * denomInt q l A B := by
  cases hd : hasShift B B (q - l)
  · exact Int.le_of_lt (strict_of_no_block (by omega) h1 h2 A B hcov hgt hd)
  · exact Int.le_of_eq (block_eq A B (blockPair_of_shift (by omega) A B hcov hd))

/-- Only the pairs of `isBlockPair` attain the bound. -/
theorem large_alphabet_eq_iff {l q : Nat} (h1 : l + 2 ≤ q) (h2 : q < 2 * l) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (hgt : corr q l B B > corr q l A A) :
    ((q ^ l : Int) + blockCorr q l) * ((corr q l B B : Int) - corr q l A A) ^ 2 =
      (blockCorr q l : Int) ^ 2 * denomInt q l A B ↔ isBlockPair A B := by
  refine ⟨fun he => ?_, block_eq A B⟩
  cases hd : hasShift B B (q - l)
  · have := strict_of_no_block (by omega) h1 h2 A B hcov hgt hd
    omega
  · exact blockPair_of_shift (by omega) A B hcov hd

#print axioms large_alphabet_bound
#print axioms large_alphabet_eq_iff
#print axioms very_large_alphabet_fair

end ZeilbergerUnfairBet
