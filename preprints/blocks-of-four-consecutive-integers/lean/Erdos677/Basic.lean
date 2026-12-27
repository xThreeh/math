import Erdos677.Jacobi

namespace Erdos677

/-!
Complete elementary proof of Erdős Problem #677 for `k = 2` and `k = 4`:
- `erdos677_k2`: for all `n < m`, `lcm(n+1, n+2) ≠ lcm(m+1, m+2)`.
- `erdos677_k4_iff`: for all `n < m`, `lcm(n+1, n+2, n+3, n+4) = lcm(m+1, m+2, m+3, m+4) ↔ n = 1 ∧ m = 2`.
- `erdos677_k4_disjoint`: for all `n + 4 ≤ m`, `lcm(n+1, n+2, n+3, n+4) ≠ lcm(m+1, m+2, m+3, m+4)`.

Author: Franco Ceballos Rastello, Chile.
-/

def lcm2 (n : Nat) : Nat := Nat.lcm (n + 1) (n + 2)

def lcm3 (n : Nat) : Nat := Nat.lcm (lcm2 n) (n + 3)

def lcm4 (n : Nat) : Nat := Nat.lcm (lcm3 n) (n + 4)

def prod4 (n : Nat) : Nat := (n + 1) * (n + 2) * (n + 3) * (n + 4)

/-! ### Part 1: Elementary `gcd` / `lcm` formulas for `k = 2` and `k = 4` -/

theorem gcd_add_eq (a d : Nat) : Nat.gcd a (a + d) = Nat.gcd a d := by
  have := Nat.gcd_add_self_right a d
  rw [Nat.add_comm] at this
  exact this

theorem gcd_succ_self (a : Nat) : Nat.gcd a (a + 1) = 1 := by
  rw [gcd_add_eq, Nat.gcd_one_right]

theorem gcd_add_two (a : Nat) : Nat.gcd a (a + 2) = if a % 2 = 0 then 2 else 1 := by
  rw [gcd_add_eq]
  have hd : Nat.gcd a 2 = Nat.gcd (a % 2) 2 := by
    rw [Nat.gcd_comm a 2, Nat.gcd_rec]
  rw [hd]
  have : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

theorem gcd_add_three (a : Nat) : Nat.gcd a (a + 3) = if a % 3 = 0 then 3 else 1 := by
  rw [gcd_add_eq]
  have hd : Nat.gcd a 3 = Nat.gcd (a % 3) 3 := by
    rw [Nat.gcd_comm a 3, Nat.gcd_rec]
  rw [hd]
  have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [h]

theorem coprime_mul_gcd_right {a b c : Nat} (h : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = Nat.gcd a c := by
  have hcb : Nat.Coprime b c := h
  exact (hcb.gcd_mul_right_cancel a)

theorem coprime_mul_gcd_left {a b c : Nat} (h : Nat.gcd a c = 1) :
    Nat.gcd (a * b) c = Nat.gcd b c := by
  rw [Nat.mul_comm a b]
  exact coprime_mul_gcd_right h

theorem lcm2_eq (n : Nat) : lcm2 n = (n + 1) * (n + 2) := by
  unfold lcm2
  have h := Nat.gcd_mul_lcm (n + 1) (n + 2)
  rw [gcd_succ_self, Nat.one_mul] at h
  exact h

theorem erdos677_k2 (n m : Nat) (h : n < m) : lcm2 n ≠ lcm2 m := by
  rw [lcm2_eq, lcm2_eq]
  have h1 : n + 1 < m + 1 := by omega
  have h2 : n + 2 < m + 2 := by omega
  have hlt : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
    Nat.mul_lt_mul'' h1 h2
  omega

theorem lcm3_formula (n : Nat) :
    (if n % 2 = 1 then 2 else 1) * lcm3 n = (n + 1) * (n + 2) * (n + 3) := by
  unfold lcm3
  rw [lcm2_eq]
  have hg : Nat.gcd ((n + 1) * (n + 2)) (n + 3) = if n % 2 = 1 then 2 else 1 := by
    rw [coprime_mul_gcd_right (gcd_succ_self (n + 2))]
    rw [show n + 3 = (n + 1) + 2 by omega, gcd_add_two]
    by_cases h : n % 2 = 1
    · have : (n + 1) % 2 = 0 := by omega
      simp [h, this]
    · have : (n + 1) % 2 ≠ 0 := by omega
      simp [h, this]
  have h := Nat.gcd_mul_lcm ((n + 1) * (n + 2)) (n + 3)
  rw [hg] at h
  exact h

theorem gcd_two_div_even (x y : Nat) (_hx : x % 2 = 1) (_hy : y % 2 = 1) :
    Nat.gcd (x * (2 * y)) (x * 2) = x * 2 := by
  have hd : x * 2 ∣ x * (2 * y) := ⟨y, by rw [Nat.mul_assoc]⟩
  exact Nat.gcd_eq_right hd

theorem gcd_lcm3_add4 (n : Nat) :
    Nat.gcd (lcm3 n) (n + 4) =
      (if n % 2 = 0 then 2 else 1) * (if n % 3 = 2 then 3 else 1) := by
  have hl3 := lcm3_formula n
  have hg_14 : Nat.gcd (n + 1) (n + 4) = if n % 3 = 2 then 3 else 1 := by
    rw [show n + 4 = (n + 1) + 3 by omega, gcd_add_three]
    by_cases h : n % 3 = 2
    · have : (n + 1) % 3 = 0 := by omega
      simp [h, this]
    · have : (n + 1) % 3 ≠ 0 := by omega
      simp [h, this]
  have hg_24 : Nat.gcd (n + 2) (n + 4) = if n % 2 = 0 then 2 else 1 := by
    rw [show n + 4 = (n + 2) + 2 by omega, gcd_add_two]
    by_cases h : n % 2 = 0
    · simp [h]
    · have : (n + 2) % 2 ≠ 0 := by omega
      simp [h]
  have hg_34 : Nat.gcd (n + 3) (n + 4) = 1 := gcd_succ_self (n + 3)
  by_cases h2 : n % 2 = 0
  · -- n even: lcm3 n = (n+1) * (n+2) * (n+3)
    have hne1 : ¬ n % 2 = 1 := by omega
    simp only [hne1, ite_false, Nat.one_mul] at hl3
    have hl3' : lcm3 n = (n + 1) * (n + 2) * (n + 3) := hl3
    rw [hl3', coprime_mul_gcd_right hg_34]
    have hmul_g : Nat.gcd ((n + 1) * (n + 2)) (n + 4) =
        Nat.gcd (n + 1) (n + 4) * Nat.gcd (n + 2) (n + 4) := by
      let g := Nat.gcd ((n + 1) * (n + 2)) (n + 4)
      have hg_dvd6 : g ∣ 6 := by
        have h1 : (g : Int) ∣ ((n + 1) * (n + 2) : Nat) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        have h2d : (g : Int) ∣ ((n + 4 : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        have h3 : (g : Int) ∣ (((n + 4 : Nat) : Int) * (((n + 4 : Nat) : Int) - 5) - ((n + 1) * (n + 2) : Nat)) :=
          Int.dvd_sub (Int.dvd_mul_of_dvd_left h2d) h1
        have h6 : (((n + 4 : Nat) : Int) * (((n + 4 : Nat) : Int) - 5) - ((n + 1) * (n + 2) : Nat)) = -6 := by
          grind
        rw [h6] at h3
        exact Int.natCast_dvd_natCast.mp (Int.dvd_neg.mp h3)
      have h2_dvd : 2 ∣ g := Nat.dvd_gcd (Nat.dvd_trans ⟨(n + 2) / 2, by omega⟩ (Nat.dvd_mul_left (n + 2) (n + 1))) ⟨(n + 4) / 2, by omega⟩
      by_cases h3r : n % 3 = 2
      · have h3_dvd : 3 ∣ g := Nat.dvd_gcd (Nat.dvd_trans ⟨(n + 1) / 3, by omega⟩ (Nat.dvd_mul_right (n + 1) (n + 2))) ⟨(n + 4) / 3, by omega⟩
        have h6_dvd : 6 ∣ g := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd
        have hg6 : g = 6 := Nat.dvd_antisymm hg_dvd6 h6_dvd
        change g = _
        rw [hg6, hg_14, hg_24]; simp [h2, h3r]
      · have h3_ndvd : ¬ 3 ∣ g := by
          intro h3d
          have := Nat.dvd_trans h3d (Nat.gcd_dvd_right _ _)
          have := Nat.mod_eq_zero_of_dvd this
          omega
        have hgle : g ≤ 6 := Nat.le_of_dvd (by omega) hg_dvd6
        have hg2 : g = 2 := by
          have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 6 := by
            by_cases hc : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 6
            · exact hc
            · exfalso
              have hcases : g = 0 ∨ g = 4 ∨ g = 5 := by omega
              rcases hcases with h | h | h <;> rw [h] at hg_dvd6 <;> revert hg_dvd6 <;> decide
          rcases this with h | h | h | h
          · rw [h] at h2_dvd; exact absurd h2_dvd (by decide)
          · exact h
          · exfalso; rw [h] at h3_ndvd; exact h3_ndvd (Nat.dvd_refl 3)
          · exfalso; rw [h] at h3_ndvd; exact h3_ndvd ⟨2, rfl⟩
        change g = _
        rw [hg2, hg_14, hg_24]; simp [h2, h3r]
    rw [hmul_g, hg_14, hg_24]
    simp only [h2, ite_true]
    rw [Nat.mul_comm]
  · -- n odd: 2 * lcm3 n = (n+1) * (n+2) * (n+3), and n+4 is odd!
    have h1 : n % 2 = 1 := by omega
    simp only [h1, ite_true] at hl3
    simp only [h2, ite_false, Nat.one_mul]
    have hcop_24 : Nat.Coprime 2 (n + 4) := by
      show Nat.gcd 2 (n + 4) = 1
      have : Nat.gcd 2 (n + 4) = Nat.gcd ((n + 4) % 2) 2 := by
        rw [Nat.gcd_rec]
      rw [this, show (n + 4) % 2 = 1 by omega]; decide
    have hsame : Nat.gcd (lcm3 n) (n + 4) = Nat.gcd (2 * lcm3 n) (n + 4) := by
      exact (coprime_mul_gcd_left hcop_24).symm
    rw [hsame, hl3, coprime_mul_gcd_right hg_34]
    have hg_24_1 : Nat.gcd (n + 2) (n + 4) = 1 := by
      rw [hg_24]; simp [h2]
    rw [coprime_mul_gcd_right hg_24_1, hg_14]

theorem lcm4_formula (n : Nat) :
    (if n % 3 = 2 then 6 else 2) * lcm4 n = prod4 n := by
  unfold lcm4 prod4
  have h1 := Nat.gcd_mul_lcm (lcm3 n) (n + 4)
  have h2 := lcm3_formula n
  have h3 := gcd_lcm3_add4 n
  rw [h3] at h1
  by_cases hpar : n % 2 = 0
  · have hne : ¬ n % 2 = 1 := by omega
    simp only [hpar, ite_true] at h1
    simp only [hne, ite_false, Nat.one_mul] at h2
    by_cases h3r : n % 3 = 2
    · simp only [h3r, ite_true] at h1 ⊢
      rw [← h2]; exact h1
    · simp only [h3r, ite_false, Nat.mul_one] at h1 ⊢
      rw [← h2]; exact h1
  · have hodd : n % 2 = 1 := by omega
    simp only [hpar, ite_false, Nat.one_mul] at h1
    simp only [hodd, ite_true] at h2
    by_cases h3r : n % 3 = 2
    · simp only [h3r, ite_true] at h1 ⊢
      calc 6 * Nat.lcm (lcm3 n) (n + 4)
          = 2 * (3 * Nat.lcm (lcm3 n) (n + 4)) := by omega
        _ = 2 * (lcm3 n * (n + 4)) := by rw [h1]
        _ = (2 * lcm3 n) * (n + 4) := by rw [Nat.mul_assoc]
        _ = (n + 1) * (n + 2) * (n + 3) * (n + 4) := by rw [h2]
    · simp only [h3r, ite_false] at h1 ⊢
      rw [Nat.one_mul] at h1
      calc 2 * Nat.lcm (lcm3 n) (n + 4)
          = 2 * (lcm3 n * (n + 4)) := by rw [h1]
        _ = (2 * lcm3 n) * (n + 4) := by rw [Nat.mul_assoc]
        _ = (n + 1) * (n + 2) * (n + 3) * (n + 4) := by rw [h2]

theorem prod4_strictMono {n m : Nat} (h : n < m) : prod4 n < prod4 m := by
  unfold prod4
  have h12 : (n + 1) * (n + 2) < (m + 1) * (m + 2) := Nat.mul_lt_mul'' (by omega) (by omega)
  have h123 : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) :=
    Nat.mul_lt_mul'' h12 (by omega)
  exact Nat.mul_lt_mul'' h123 (by omega)

theorem lcm4_eq_imp_3mul {n m : Nat} (hnm : n < m) (heq : lcm4 n = lcm4 m) :
    m % 3 = 2 ∧ n % 3 ≠ 2 ∧ 3 * prod4 n = prod4 m := by
  have hn := lcm4_formula n
  have hm := lcm4_formula m
  have hp : prod4 n < prod4 m := prod4_strictMono hnm
  by_cases hmr : m % 3 = 2
  · by_cases hnr : n % 3 = 2
    · simp [hmr, hnr, heq] at hn hm
      omega
    · simp [hmr, hnr, heq] at hn hm
      exact ⟨hmr, hnr, by omega⟩
  · by_cases hnr : n % 3 = 2
    · simp [hmr, hnr, heq] at hn hm
      omega
    · simp [hmr, hnr, heq] at hn hm
      omega

/-! ### Part 2: Pell sequences for `U^2 - 3 V^2 = -2` -/

def pellUV : Nat → Int × Int
  | 0 => (1, 1)
  | k + 1 =>
    let p := pellUV k
    (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

def uPell (k : Nat) : Int := (pellUV k).1
def vPell (k : Nat) : Int := (pellUV k).2

theorem uPell_succ (k : Nat) : uPell (k + 1) = 2 * uPell k + 3 * vPell k := rfl
theorem vPell_succ (k : Nat) : vPell (k + 1) = uPell k + 2 * vPell k := rfl

theorem pellUV_pos (k : Nat) : 1 ≤ uPell k ∧ 1 ≤ vPell k := by
  induction k with
  | zero => decide
  | succ r ih =>
    rw [uPell_succ, vPell_succ]; omega

theorem pellUV_eq (k : Nat) : uPell k * uPell k - 3 * (vPell k * vPell k) = -2 := by
  induction k with
  | zero => decide
  | succ r ih =>
    rw [uPell_succ, vPell_succ]; grind

/-- Every positive integer solution to `U^2 - 3 V^2 = -2` equals `(uPell k, vPell k)`. -/
theorem pell_neg2_classify (U V : Int) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (heq : U * U - 3 * (V * V) = -2) :
    ∃ k : Nat, U = uPell k ∧ V = vPell k := by
  suffices h : ∀ (b : Nat) (U V : Int), U.toNat ≤ b → 1 ≤ U → 1 ≤ V →
      U * U - 3 * (V * V) = -2 → ∃ k : Nat, U = uPell k ∧ V = vPell k from
    h U.toNat U V (Nat.le_refl _) hU hV heq
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro U V hUb hU hV heq
    by_cases hU1 : U = 1
    · subst hU1
      have hVsq : V * V = 1 := by omega
      have hV1 : V = 1 := by
        by_cases hc : V = 1
        · exact hc
        · exfalso
          have h2 : 2 ≤ V := by omega
          have : 4 ≤ V * V := Int.mul_le_mul h2 h2 (by omega) (by omega)
          omega
      exact ⟨0, rfl, hV1⟩
    · by_cases hU2 : U = 2
      · exfalso; subst hU2
        have : 3 * (V * V) = 6 := by omega
        have : V * V = 2 := by omega
        by_cases h1 : V = 1
        · subst h1; omega
        · have h2 : 2 ≤ V := by omega
          have : 4 ≤ V * V := Int.mul_le_mul h2 h2 (by omega) (by omega)
          omega
      · have hU3 : 3 ≤ U := by omega
        let U' := 2 * U - 3 * V
        let V' := 2 * V - U
        have heq' : U' * U' - 3 * (V' * V') = -2 := by
          dsimp [U', V']; grind
        have h9V2 : 9 * (V * V) = 3 * (U * U) + 6 := by omega
        have h4U2 : 9 * (V * V) < 4 * (U * U) := by
          have hUsq : 9 ≤ U * U := Int.mul_le_mul hU3 hU3 (by omega) (by omega)
          omega
        have hU'_pos : 1 ≤ U' := by
          by_cases hneg : 2 * U ≤ 3 * V
          · exfalso
            have hle : (2 * U) * (2 * U) ≤ (3 * V) * (3 * V) :=
              Int.mul_le_mul hneg hneg (by omega) (by omega)
            grind
          · omega
        have hV'_pos : 1 ≤ V' := by
          by_cases hneg : 2 * V ≤ U
          · exfalso
            have hle : (2 * V) * (2 * V) ≤ U * U :=
              Int.mul_le_mul hneg hneg (by omega) (by omega)
            grind
          · omega
        have hU'_lt : U' < U := by
          by_cases hge : U ≤ U'
          · exfalso
            have hmul : (3 * V) * (3 * V) ≤ U * U := by
              have : 3 * V ≤ U := by dsimp [U'] at hge; omega
              exact Int.mul_le_mul this this (by omega) (by omega)
            grind
          · omega
        have hlt_nat : U'.toNat < b := by omega
        rcases ih U'.toNat hlt_nat U' V' (Nat.le_refl _) hU'_pos hV'_pos heq' with ⟨k, hUk, hVk⟩
        refine ⟨k + 1, ?_, ?_⟩
        · unfold uPell pellUV; dsimp only
          change U = 2 * uPell k + 3 * vPell k
          rw [← hUk, ← hVk]; dsimp [U', V']; omega
        · unfold vPell pellUV; dsimp only
          change V = uPell k + 2 * vPell k
          rw [← hUk, ← hVk]; dsimp [U', V']; omega

/-! ### Part 3: Even-index sequence `(U_t, V_t)` and `mod 9`, `mod 13` pruning -/

def UV (t : Nat) : Int × Int := pellUV (2 * t)
def Useq (t : Nat) : Int := (UV t).1
def Vseq (t : Nat) : Int := (UV t).2

theorem UV_succ (t : Nat) :
    Useq (t + 1) = 7 * Useq t + 12 * Vseq t ∧ Vseq (t + 1) = 4 * Useq t + 7 * Vseq t := by
  change uPell (2 * (t + 1)) = 7 * uPell (2 * t) + 12 * vPell (2 * t) ∧
         vPell (2 * (t + 1)) = 4 * uPell (2 * t) + 7 * vPell (2 * t)
  rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega,
      uPell_succ (2 * t + 1), vPell_succ (2 * t + 1),
      uPell_succ (2 * t), vPell_succ (2 * t)]
  constructor <;> omega

def abPell : Nat → Int × Int
  | 0 => (1, 0)
  | m + 1 =>
    let p := abPell m
    (7 * p.1 + 12 * p.2, 4 * p.1 + 7 * p.2)

def aPell (m : Nat) : Int := (abPell m).1
def bPell (m : Nat) : Int := (abPell m).2

theorem aPell_succ (m : Nat) : aPell (m + 1) = 7 * aPell m + 12 * bPell m := rfl
theorem bPell_succ (m : Nat) : bPell (m + 1) = 4 * aPell m + 7 * bPell m := rfl

def cePell : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let p := cePell n
    (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

def cPell (n : Nat) : Int := (cePell n).1
def ePell (n : Nat) : Int := (cePell n).2

theorem cPell_succ (n : Nat) : cPell (n + 1) = 2 * cPell n + 3 * ePell n := rfl
theorem ePell_succ (n : Nat) : ePell (n + 1) = cPell n + 2 * ePell n := rfl

theorem cePell_eq (n : Nat) : cPell n * cPell n - 3 * (ePell n * ePell n) = 1 := by
  induction n with
  | zero => decide
  | succ r ih =>
    rw [cPell_succ, ePell_succ]; grind

theorem cePell_pos (n : Nat) : 1 ≤ cPell n ∧ 0 ≤ ePell n := by
  induction n with
  | zero => decide
  | succ r ih =>
    rw [cPell_succ, ePell_succ]; omega

theorem abPell_eq_cePell (n : Nat) :
    aPell n = 2 * cPell n * cPell n - 1 ∧ bPell n = 2 * cPell n * ePell n := by
  induction n with
  | zero => decide
  | succ r ih =>
    have hnorm := cePell_eq r
    have ⟨ha, hb⟩ := ih
    rw [aPell_succ, bPell_succ, cPell_succ, ePell_succ, ha, hb]
    constructor <;> grind

theorem abPell_norm (m : Nat) : aPell m * aPell m - 3 * (bPell m * bPell m) = 1 := by
  have ⟨ha, hb⟩ := abPell_eq_cePell m
  have hc := cePell_eq m
  rw [ha, hb]; grind

theorem abPell_pos (m : Nat) : 1 ≤ aPell m ∧ 0 ≤ bPell m := by
  induction m with
  | zero => decide
  | succ r ih =>
    rw [aPell_succ, bPell_succ]; omega

theorem abPell_add (m n : Nat) :
    aPell (m + n) = aPell m * aPell n + 3 * bPell m * bPell n ∧
    bPell (m + n) = aPell m * bPell n + bPell m * aPell n := by
  induction n with
  | zero =>
    simp [aPell, bPell, abPell]
  | succ r ih =>
    rw [show m + (r + 1) = (m + r) + 1 by omega]
    have ⟨h1, h2⟩ := ih
    rw [aPell_succ, bPell_succ, aPell_succ, bPell_succ, h1, h2]
    constructor <;> grind

theorem abPell_double (m : Nat) :
    aPell (2 * m) = 2 * aPell m * aPell m - 1 ∧
    bPell (2 * m) = 2 * aPell m * bPell m := by
  rw [show 2 * m = m + m by omega]
  have ⟨h1, h2⟩ := abPell_add m m
  have hn := abPell_norm m
  constructor <;> grind

theorem UV_add (s m : Nat) :
    Useq (s + m) = aPell m * Useq s + 3 * bPell m * Vseq s ∧
    Vseq (s + m) = bPell m * Useq s + aPell m * Vseq s := by
  induction m with
  | zero => simp [aPell, bPell, abPell]
  | succ r ih =>
    rw [show s + (r + 1) = (s + r) + 1 by omega]
    have ⟨hU, hV⟩ := UV_succ (s + r)
    have ⟨iU, iV⟩ := ih
    rw [aPell_succ, bPell_succ, hU, hV, iU, iV]
    constructor <;> grind

theorem Vseq_step2 (s L : Nat) :
    Vseq (s + 2 * L) = 2 * aPell L * Vseq (s + L) - Vseq s := by
  rw [show s + 2 * L = (s + L) + L by omega]
  have ⟨hU, hV⟩ := UV_add s L
  have ⟨_, hV2⟩ := UV_add (s + L) L
  have hn := abPell_norm L
  rw [hV2, hU, hV]; grind

/-! ### Part 4: `mod 9` (forces even `k = 2t`) and `mod 13` (prunes `t % 6 ∈ {2, 4, 5}`) -/

theorem pellUV_mod9_period (k : Nat) :
    uPell (k + 6) % 9 = uPell k % 9 ∧ vPell (k + 6) % 3 = vPell k % 3 := by
  induction k with
  | zero => decide
  | succ r ih =>
    have ⟨ih1, ih2⟩ := ih
    rw [show r + 1 + 6 = (r + 6) + 1 by omega,
        uPell_succ (r + 6), vPell_succ (r + 6), uPell_succ r, vPell_succ r]
    constructor <;> omega

theorem pellUV_mod9_eq (k : Nat) :
    uPell k % 9 = uPell (k % 6) % 9 ∧ vPell k % 3 = vPell (k % 6) % 3 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 6
    · rw [Nat.mod_eq_of_lt h]; exact ⟨rfl, rfl⟩
    · have ⟨h1, h2⟩ := pellUV_mod9_period (k - 6)
      rw [show k - 6 + 6 = k by omega] at h1 h2
      have ⟨i1, i2⟩ := ih (k - 6) (by omega)
      rw [show k % 6 = (k - 6) % 6 by omega]
      exact ⟨h1.trans i1, h2.trans i2⟩

theorem even_of_nine_dvd_4U5 (k : Nat) (h9 : (9 : Int) ∣ 4 * uPell k + 5) : k % 2 = 0 := by
  have hm := (pellUV_mod9_eq k).1
  have hr : (4 * uPell (k % 6) + 5) % 9 = 0 := by
    have h0 : (4 * uPell k + 5) % 9 = 0 := Int.emod_eq_zero_of_dvd h9
    omega
  have hk : k % 6 < 6 := Nat.mod_lt k (by omega)
  have hcases : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hcases with h | h | h | h | h | h <;> rw [h] at hr
  · omega
  · exfalso; revert hr; decide
  · omega
  · exfalso; revert hr; decide
  · exfalso; revert hr; decide
  · exfalso; revert hr; decide

theorem UV_mod13_period (t : Nat) :
    Useq (t + 6) % 13 = Useq t % 13 ∧ Vseq (t + 6) % 13 = Vseq t % 13 := by
  induction t with
  | zero => decide
  | succ r ih =>
    have ⟨hU1, hV1⟩ := UV_succ (r + 6)
    have ⟨hU2, hV2⟩ := UV_succ r
    have ⟨ih1, ih2⟩ := ih
    rw [show r + 1 + 6 = r + 6 + 1 by omega, hU1, hV1, hU2, hV2]
    constructor <;> omega

theorem UV_mod13_eq (t : Nat) :
    Useq t % 13 = Useq (t % 6) % 13 ∧ Vseq t % 13 = Vseq (t % 6) % 13 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 6
    · rw [Nat.mod_eq_of_lt h]; exact ⟨rfl, rfl⟩
    · have ⟨h1, h2⟩ := UV_mod13_period (t - 6)
      rw [show t - 6 + 6 = t by omega] at h1 h2
      have ⟨i1, i2⟩ := ih (t - 6) (by omega)
      rw [show t % 6 = (t - 6) % 6 by omega]
      exact ⟨h1.trans i1, h2.trans i2⟩

theorem is_sq_mod13_cases (x : Int) :
    (x * x) % 13 = 0 ∨ (x * x) % 13 = 1 ∨ (x * x) % 13 = 3 ∨
    (x * x) % 13 = 4 ∨ (x * x) % 13 = 9 ∨ (x * x) % 13 = 10 ∨ (x * x) % 13 = 12 := by
  have hm : (x * x) % 13 = ((x % 13) * (x % 13)) % 13 := by
    rw [Int.mul_emod]
  rw [hm]
  have hr : 0 ≤ x % 13 ∧ x % 13 < 13 := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have h13 : x % 13 = 0 ∨ x % 13 = 1 ∨ x % 13 = 2 ∨ x % 13 = 3 ∨ x % 13 = 4 ∨
      x % 13 = 5 ∨ x % 13 = 6 ∨ x % 13 = 7 ∨ x % 13 = 8 ∨ x % 13 = 9 ∨
      x % 13 = 10 ∨ x % 13 = 11 ∨ x % 13 = 12 := by omega
  rcases h13 with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem mod13_prune (t : Nat) (X Y : Int)
    (hX : 4 * Useq t + 5 = X * X) (hY : 4 * Vseq t + 5 = Y * Y) :
    t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 3 := by
  have ⟨hUm, hVm⟩ := UV_mod13_eq t
  have hsqU := is_sq_mod13_cases X
  have hsqV := is_sq_mod13_cases Y
  rw [← hX] at hsqU
  rw [← hY] at hsqV
  have ht6 : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
  rcases ht6 with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exfalso; rw [h] at hVm
    have hv : (4 * Vseq 2 + 5) % 13 = 6 := by decide
    omega
  · exact Or.inr (Or.inr h)
  · exfalso; rw [h] at hUm
    have hu : (4 * Useq 4 + 5) % 13 = 7 := by decide
    omega
  · exfalso; rw [h] at hUm
    have hu : (4 * Useq 5 + 5) % 13 = 11 := by decide
    omega

/-! ### Part 5: Case A — All odd `t ≥ 3` are impossible via `(-39 / a_{2^r}) = -1` -/

theorem aPell_pow2_mod (r : Nat) (hr : 1 ≤ r) :
    aPell (2 ^ r) % 8 = 1 ∧ aPell (2 ^ r) % 39 = 19 := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; decide
    · have ⟨h8, h39⟩ := ih (by omega)
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ]; omega]
      rw [(abPell_double (2 ^ k)).1]
      constructor
      · have hsq : (aPell (2 ^ k) * aPell (2 ^ k)) % 8 = 1 := by
          rw [Int.mul_emod, h8]; decide
        rw [show 2 * aPell (2 ^ k) * aPell (2 ^ k) = 2 * (aPell (2 ^ k) * aPell (2 ^ k)) by grind]
        omega
      · have hsq : (aPell (2 ^ k) * aPell (2 ^ k)) % 39 = 10 := by
          rw [Int.mul_emod, h39]; decide
        rw [show 2 * aPell (2 ^ k) * aPell (2 ^ k) = 2 * (aPell (2 ^ k) * aPell (2 ^ k)) by grind]
        omega

theorem aPell_pow2_odd (r : Nat) : aPell (2 ^ r) % 2 = 1 := by
  by_cases hr : r = 0
  · subst hr; decide
  · have := (aPell_pow2_mod r (by omega)).1; omega

theorem Vseq_odd_mod_aPell (s m q : Nat) (hq : q % 2 = 1) :
    aPell m ∣ (Vseq (s + 2 * m * q) + Vseq s) := by
  have hstep2 : ∀ x : Nat, aPell m ∣ (Vseq (x + 2 * m) + Vseq x) := by
    intro x
    have h := Vseq_step2 x m
    refine ⟨2 * Vseq (x + m), ?_⟩
    rw [h]; grind
  obtain ⟨j, rfl⟩ : ∃ j : Nat, q = 2 * j + 1 := ⟨q / 2, by omega⟩
  induction j with
  | zero =>
    rw [show 2 * m * (2 * 0 + 1) = 2 * m by omega]
    exact hstep2 s
  | succ i ih =>
    have hA := hstep2 (s + 2 * m * (2 * i + 2))
    have hB := hstep2 (s + 2 * m * (2 * i + 1))
    have heq1 : s + 2 * m * (2 * (i + 1) + 1) = s + 2 * m * (2 * i + 2) + 2 * m := by
      rw [show 2 * (i + 1) + 1 = (2 * i + 2) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have heq2 : s + 2 * m * (2 * i + 2) = s + 2 * m * (2 * i + 1) + 2 * m := by
      rw [show 2 * i + 2 = (2 * i + 1) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [heq1]
    have hsum : Vseq (s + 2 * m * (2 * i + 2) + 2 * m) + Vseq s =
        (Vseq (s + 2 * m * (2 * i + 2) + 2 * m) + Vseq (s + 2 * m * (2 * i + 2))) -
        (Vseq (s + 2 * m * (2 * i + 1) + 2 * m) + Vseq (s + 2 * m * (2 * i + 1))) +
        (Vseq (s + 2 * m * (2 * i + 1)) + Vseq s) := by
      rw [← heq2]; omega
    rw [hsum]
    exact Int.dvd_add (Int.dvd_sub hA hB) (ih (by omega))

theorem isPrime_3 : IsPrime 3 := by decide
theorem isPrime_7 : IsPrime 7 := by decide
theorem isPrime_13 : IsPrime 13 := by decide

theorem jacobi_neg39_aPell_pow2 (r : Nat) :
    jacobi (-39) (aPell (2 ^ r)).toNat = -1 := by
  let a := (aPell (2 ^ r)).toNat
  have ha_pos : 1 ≤ aPell (2 ^ r) := (abPell_pos (2 ^ r)).1
  have ha_cast : (a : Int) = aPell (2 ^ r) := Int.toNat_of_nonneg (by omega)
  by_cases hr0 : r = 0
  · rw [hr0] at ha_cast ⊢
    have ha7 : (aPell (2 ^ 0)).toNat = 7 := by decide
    rw [ha7, jacobi_prime (-39) isPrime_7 (by decide)]
    rw [legendre_congr (show (-39 : Int) % 7 = 3 % 7 by decide)]
    decide
  · have hpos : 0 < r := by omega
    have ⟨h8, h39⟩ := aPell_pow2_mod r hpos
    have ha8 : a % 8 = 1 := by omega
    have ha39 : a % 39 = 19 := by omega
    have ha_odd : a % 2 = 1 := by omega
    have ha4 : a % 4 = 1 := by omega
    have ha3 : a % 3 = 1 := by omega
    have ha13 : a % 13 = 6 := by omega
    have hcop3 : Nat.gcd 3 a = 1 := isPrime_3.gcd_eq_one_of_not_dvd (fun h => by
      have := Nat.mod_eq_zero_of_dvd h; omega)
    have hcop13 : Nat.gcd 13 a = 1 := isPrime_13.gcd_eq_one_of_not_dvd (fun h => by
      have := Nat.mod_eq_zero_of_dvd h; omega)
    change jacobi (-39) a = -1
    rw [show (-39 : Int) = (-1) * 3 * 13 by decide,
        jacobi_mul_left ((-1) * 3) 13 ha_odd,
        jacobi_mul_left (-1) 3 ha_odd,
        jacobi_neg_one ha_odd]
    simp only [ha4, ite_true, Int.one_mul]
    have hj3 : jacobi 3 a = 1 := by
      have hrec := jacobi_reciprocity (by decide : 3 % 2 = 1) ha_odd hcop3
      have hnot4 : ¬ (3 % 4 = 3 ∧ a % 4 = 3) := by omega
      rw [if_neg hnot4] at hrec
      have hj_a3 : jacobi (a : Int) 3 = 1 := by
        rw [jacobi_prime (a : Int) isPrime_3 (by decide)]
        rw [legendre_congr (show (a : Int) % 3 = 1 % 3 by omega)]
        decide
      rw [hj_a3, Int.mul_one] at hrec
      exact hrec
    have hj13 : jacobi 13 a = -1 := by
      have hrec := jacobi_reciprocity (by decide : 13 % 2 = 1) ha_odd hcop13
      have hnot4 : ¬ (13 % 4 = 3 ∧ a % 4 = 3) := by omega
      rw [if_neg hnot4] at hrec
      have hj_a13 : jacobi (a : Int) 13 = -1 := by
        rw [jacobi_prime (a : Int) isPrime_13 (by decide)]
        rw [legendre_congr (show (a : Int) % 13 = 6 % 13 by omega)]
        decide
      rw [hj_a13] at hrec
      have hmul : jacobi 13 a * (-1) = 1 := hrec
      omega
    rw [hj3, hj13]
    decide

theorem two_adic_split (n : Nat) (hn : 1 ≤ n) :
    ∃ (r q : Nat), q % 2 = 1 ∧ n = 2 ^ r * q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, hodd, by simp⟩
    · have hhalf_pos : 1 ≤ n / 2 := by omega
      rcases ih (n / 2) (by omega) hhalf_pos with ⟨r, q, hq, heq⟩
      refine ⟨r + 1, q, hq, ?_⟩
      rw [Nat.pow_succ]; grind

theorem no_sol_odd_ge3 (t : Nat) (ht3 : 3 ≤ t) (htodd : t % 2 = 1) (Y : Int)
    (hY : 4 * Vseq t + 5 = Y * Y) : False := by
  have hd_pos : 1 ≤ (t - 1) / 2 := by omega
  rcases two_adic_split ((t - 1) / 2) hd_pos with ⟨r, q, hqodd, hsplit⟩
  have ht_eq : t = 1 + 2 * 2 ^ r * q := by grind
  have hdvd : aPell (2 ^ r) ∣ (Vseq t + Vseq 1) := by
    rw [ht_eq]; exact Vseq_odd_mod_aPell 1 (2 ^ r) q hqodd
  have hV1 : Vseq 1 = 11 := by decide
  rw [hV1] at hdvd
  let a := (aPell (2 ^ r)).toNat
  have ha_pos : 1 ≤ aPell (2 ^ r) := (abPell_pos (2 ^ r)).1
  have ha_cast : (a : Int) = aPell (2 ^ r) := Int.toNat_of_nonneg (by omega)
  have hdvd4 : (a : Int) ∣ (4 * Vseq t + 5 - (-39)) := by
    rw [ha_cast]
    have : 4 * Vseq t + 5 - (-39) = 4 * (Vseq t + 11) := by omega
    rw [this]; exact Int.dvd_mul_of_dvd_right hdvd
  have hmod : (Y * Y) % (a : Int) = (-39 : Int) % (a : Int) := by
    rw [← hY]; exact mod_eq_of_dvd_sub_int hdvd4
  have ha_odd_nat : a % 2 = 1 := by
    have := aPell_pow2_odd r; omega
  have hja := jacobi_congr ha_odd_nat hmod
  rw [jacobi_neg39_aPell_pow2 r] at hja
  exact jacobi_sq_ne_neg_one Y ha_odd_nat hja

/-! ### Part 6: Case B — All `t ≥ 6` with `3 ∣ t` are impossible via `M = 4 e_L^2 + 1` -/

theorem three_adic_split (n : Nat) (hn : 1 ≤ n) :
    ∃ (r q : Nat), q % 3 ≠ 0 ∧ n = 3 ^ r * q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h3 : n % 3 ≠ 0
    · exact ⟨0, n, h3, by simp⟩
    · have h30 : n % 3 = 0 := by omega
      have hdiv_pos : 1 ≤ n / 3 := by omega
      rcases ih (n / 3) (by omega) hdiv_pos with ⟨r, q, hq, heq⟩
      refine ⟨r + 1, q, hq, ?_⟩
      rw [Nat.pow_succ]; grind

theorem three_pow_mod12 (r : Nat) (hr : 1 ≤ r) :
    3 ^ r % 12 = 3 ∨ 3 ^ r % 12 = 9 := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; left; decide
    · rcases ih (by omega) with h | h
      · right; rw [Nat.pow_succ, Nat.mul_mod, h]
      · left; rw [Nat.pow_succ, Nat.mul_mod, h]

theorem cePell_mod12_period (n : Nat) :
    cPell (n + 12) % 13 = cPell n % 13 ∧ ePell (n + 12) % 13 = ePell n % 13 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have ⟨ih1, ih2⟩ := ih
    rw [show k + 1 + 12 = (k + 12) + 1 by omega]
    rw [cPell_succ (k + 12), ePell_succ (k + 12), cPell_succ k, ePell_succ k]
    constructor <;> omega

theorem cePell_mod13_eq (n : Nat) :
    cPell n % 13 = cPell (n % 12) % 13 ∧ ePell n % 13 = ePell (n % 12) % 13 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 12
    · rw [Nat.mod_eq_of_lt h]; exact ⟨rfl, rfl⟩
    · have ⟨h1, h2⟩ := cePell_mod12_period (n - 12)
      rw [show n - 12 + 12 = n by omega] at h1 h2
      have ⟨i1, i2⟩ := ih (n - 12) (by omega)
      rw [show n % 12 = (n - 12) % 12 by omega]
      exact ⟨h1.trans i1, h2.trans i2⟩

theorem cePell_odd_mod3 (n : Nat) (hn : n % 2 = 1) :
    cPell n % 3 = 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    · have hstep : ∀ m : Nat, cPell (m + 2) % 3 = cPell m % 3 := fun m => by
        rw [cPell_succ (m + 1), ePell_succ m, cPell_succ m]; omega
      have hp := hstep (n - 2)
      rw [show n - 2 + 2 = n by omega] at hp
      rw [hp]; exact ih (n - 2) (by omega) (by omega)

theorem UV_mod_M_seq (L q : Nat) :
    let M : Int := 4 * ePell L * ePell L + 1
    (q % 3 = 1 → M ∣ (2 * Vseq (L * q) + 1 - 2 * bPell L)) ∧
    (q % 3 = 2 → M ∣ (2 * Vseq (L * q) + 1 + 2 * bPell L)) := by
  intro M
  have h2a : M ∣ (2 * aPell L + 1) := by
    have ⟨ha, _⟩ := abPell_eq_cePell L
    have hc := cePell_eq L
    rw [ha]
    refine ⟨3, ?_⟩
    dsimp [M]; grind
  -- Wait: 2 * aPell L + 1 = 4 c_L^2 - 1 = 12 e_L^2 + 3 = 3 * (4 e_L^2 + 1) = 3 * M!
  -- Hence 2 * aPell L ≡ -1 (mod M)!
  -- Recurrence: V_{s + 2L} = 2 a_L V_{s+L} - V_s ≡ -V_{s+L} - V_s (mod M)!
  have hstep : ∀ s : Nat, M ∣ (Vseq (s + 2 * L) + Vseq (s + L) + Vseq s) := by
    intro s
    have h := Vseq_step2 s L
    have : Vseq (s + 2 * L) + Vseq (s + L) + Vseq s = (2 * aPell L + 1) * Vseq (s + L) := by
      rw [h, Int.add_mul, Int.one_mul]; omega
    rw [this]; exact Int.dvd_mul_of_dvd_left h2a
  have hper3 : ∀ s : Nat, M ∣ (Vseq (s + 3 * L) - Vseq s) := by
    intro s
    have h1 := hstep (s + L)
    have h2 := hstep s
    have heq : s + L + 2 * L = s + 3 * L := by omega
    rw [heq] at h1
    have : Vseq (s + 3 * L) - Vseq s =
        (Vseq (s + 3 * L) + Vseq (s + L + L) + Vseq (s + L)) -
        (Vseq (s + 2 * L) + Vseq (s + L) + Vseq s) := by
      rw [show s + L + L = s + 2 * L by omega]; omega
    rw [this]; exact Int.dvd_sub h1 h2
  have hred : ∀ s q : Nat, M ∣ (Vseq (s + L * (q + 3)) - Vseq (s + L * q)) := by
    intro s q
    rw [show s + L * (q + 3) = (s + L * q) + 3 * L by rw [Nat.mul_add]; omega]
    exact hper3 (s + L * q)
  have hmod3 : ∀ q : Nat, M ∣ (Vseq (L * q) - Vseq (L * (q % 3))) := by
    intro q
    induction q using Nat.strongRecOn with
    | ind q ih =>
      by_cases h3 : q < 3
      · rw [Nat.mod_eq_of_lt h3]; simp
      · have h1 := hred 0 (q - 3)
        simp only [Nat.zero_add, show q - 3 + 3 = q by omega] at h1
        have h2 := ih (q - 3) (by omega)
        rw [show q % 3 = (q - 3) % 3 by omega]
        have : Vseq (L * q) - Vseq (L * ((q - 3) % 3)) =
            (Vseq (L * q) - Vseq (L * (q - 3))) + (Vseq (L * (q - 3)) - Vseq (L * ((q - 3) % 3))) := by
          omega
        rw [this]; exact Int.dvd_add h1 h2
  have hbase1 : M ∣ (2 * Vseq L + 1 - 2 * bPell L) := by
    have ⟨_, hVL⟩ := UV_add 0 L
    simp only [Nat.zero_add] at hVL
    have hU0 : Useq 0 = 1 := by decide
    have hV0 : Vseq 0 = 1 := by decide
    rw [hVL, hU0, hV0, Int.mul_one, Int.mul_one]
    have : 2 * (bPell L + aPell L) + 1 - 2 * bPell L = 2 * aPell L + 1 := by omega
    rw [this]; exact h2a
  have hbase2 : M ∣ (2 * Vseq (2 * L) + 1 + 2 * bPell L) := by
    have h1 := hstep 0
    simp only [Nat.zero_add] at h1
    have hV0 : Vseq 0 = 1 := by decide
    rw [hV0] at h1
    have : 2 * Vseq (2 * L) + 1 + 2 * bPell L =
        2 * (Vseq (2 * L) + Vseq L + 1) - (2 * Vseq L + 1 - 2 * bPell L) := by omega
    rw [this]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h1) hbase1
  have hV_mul2 : ∀ q r : Nat, M ∣ (Vseq (L * q) - Vseq (L * r)) →
      M ∣ (2 * Vseq (L * q) - 2 * Vseq (L * r)) := by
    intro q r h
    have : 2 * Vseq (L * q) - 2 * Vseq (L * r) = 2 * (Vseq (L * q) - Vseq (L * r)) := by omega
    rw [this]; exact Int.dvd_mul_of_dvd_right h
  refine ⟨?_, ?_⟩
  · intro hq1
    have hm := hV_mul2 q (q % 3) (hmod3 q)
    rw [hq1, Nat.mul_one] at hm
    have : 2 * Vseq (L * q) + 1 - 2 * bPell L =
        (2 * Vseq (L * q) - 2 * Vseq L) + (2 * Vseq L + 1 - 2 * bPell L) := by omega
    rw [this]; exact Int.dvd_add hm hbase1
  · intro hq2
    have hm := hV_mul2 q (q % 3) (hmod3 q)
    rw [hq2, Nat.mul_comm L 2] at hm
    have : 2 * Vseq (L * q) + 1 + 2 * bPell L =
        (2 * Vseq (L * q) - 2 * Vseq (2 * L)) + (2 * Vseq (2 * L) + 1 + 2 * bPell L) := by omega
    rw [this]; exact Int.dvd_add hm hbase2

theorem mod13_of_3mul (x : Nat) (h : (3 * x) % 13 = 12) : x % 13 = 4 := by
  have hm : (3 * (x % 13)) % 13 = 12 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact h
  have hr : x % 13 < 13 := Nat.mod_lt x (by omega)
  have hcases : x % 13 = 0 ∨ x % 13 = 1 ∨ x % 13 = 2 ∨ x % 13 = 3 ∨ x % 13 = 4 ∨
      x % 13 = 5 ∨ x % 13 = 6 ∨ x % 13 = 7 ∨ x % 13 = 8 ∨ x % 13 = 9 ∨
      x % 13 = 10 ∨ x % 13 = 11 ∨ x % 13 = 12 := by omega
  rcases hcases with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
  rw [h0] at hm ⊢ <;> first | rfl | exact absurd hm (by decide)

theorem jacobi_3pm4bL_neg1 (L : Nat) (hL_odd : L % 2 = 1)
    (hL_mod12 : L % 12 = 3 ∨ L % 12 = 9) :
    let M : Nat := (4 * ePell L * ePell L + 1).toNat
    M % 2 = 1 ∧ jacobi (3 + 4 * bPell L) M = -1 ∧ jacobi (3 - 4 * bPell L) M = -1 := by
  intro M
  have ⟨hc_pos, he_nn⟩ := cePell_pos L
  have hc3 : cPell L % 3 = 2 := cePell_odd_mod3 L hL_odd
  have hnorm := cePell_eq L
  have hM_nn : 0 ≤ 4 * ePell L * ePell L + 1 := by
    have hsq := Int.mul_nonneg he_nn he_nn
    rw [show 4 * ePell L * ePell L = 4 * (ePell L * ePell L) by grind]; omega
  have hM_cast : (M : Int) = 4 * ePell L * ePell L + 1 := Int.toNat_of_nonneg hM_nn
  have hM_mod4 : M % 4 = 1 := by
    rw [show (M : Int) = 4 * (ePell L * ePell L) + 1 by rw [hM_cast]; grind] at *; omega
  have hM_odd : M % 2 = 1 := by omega
  let f1 : Nat := ((2 * cPell L - 1) / 3).toNat
  let f2 : Nat := (2 * cPell L + 1).toNat
  have hf1_cast : 3 * (f1 : Int) = 2 * cPell L - 1 := by
    have hdiv : 3 ∣ (2 * cPell L - 1) := by omega
    have hnn : 0 ≤ (2 * cPell L - 1) / 3 := by omega
    have hcast : (f1 : Int) = (2 * cPell L - 1) / 3 := Int.toNat_of_nonneg hnn
    rw [hcast]; omega
  have hf2_cast : (f2 : Int) = 2 * cPell L + 1 := Int.toNat_of_nonneg (by omega)
  have hM_fac : M = f1 * f2 := by
    have hfacZ : (M : Int) = (f1 : Int) * (f2 : Int) := by
      have : 3 * (M : Int) = 3 * ((f1 : Int) * (f2 : Int)) := by
        rw [← Int.mul_assoc, hf1_cast, hf2_cast, hM_cast]; grind
      omega
    exact_mod_cast hfacZ
  have hf1_odd : f1 % 2 = 1 := by omega
  have hf2_odd : f2 % 2 = 1 := by omega
  have hb_eq : bPell L = 2 * cPell L * ePell L := (abPell_eq_cePell L).2
  have hb_f1 : (f1 : Int) ∣ (bPell L - ePell L) := by
    refine ⟨3 * ePell L, ?_⟩; grind
  have hb_f2 : (f2 : Int) ∣ (bPell L + ePell L) := by
    refine ⟨ePell L, ?_⟩; grind
  have hprod_13 : (M : Int) ∣ ((3 + 4 * ePell L) * (3 - 4 * ePell L) - 13) := by
    refine ⟨-4, ?_⟩; grind
  have ⟨hc13_eq, he13_eq⟩ := cePell_mod13_eq L
  have hce13 : cPell L % 13 = 0 ∧ (ePell L % 13 = 2 ∨ ePell L % 13 = 11) := by
    rcases hL_mod12 with h3 | h9
    · rw [h3] at hc13_eq he13_eq
      exact ⟨hc13_eq.trans (by decide), Or.inl (he13_eq.trans (by decide))⟩
    · rw [h9] at hc13_eq he13_eq
      exact ⟨hc13_eq.trans (by decide), Or.inr (he13_eq.trans (by decide))⟩
  have hf2_mod13 : f2 % 13 = 1 := by omega
  have hcop_13_f2 : Nat.gcd 13 f2 = 1 := isPrime_13.gcd_eq_one_of_not_dvd (fun h => by
    have := Nat.mod_eq_zero_of_dvd h; omega)
  have hj13_f2 : jacobi 13 f2 = 1 := by
    have hrec := jacobi_reciprocity (by decide : 13 % 2 = 1) hf2_odd hcop_13_f2
    have hnot4 : ¬ (13 % 4 = 3 ∧ f2 % 4 = 3) := by omega
    simp only [hnot4, ite_false] at hrec
    have hja : jacobi (f2 : Int) 13 = 1 := by
      rw [jacobi_prime (f2 : Int) isPrime_13 (by decide)]
      rw [legendre_congr (show (f2 : Int) % 13 = 1 % 13 by omega)]
      decide
    rw [hja, Int.mul_one] at hrec
    exact hrec
  have h4M_p : (3 + 4 * ePell L) ∣ (4 * (M : Int) - 13) := by
    refine ⟨-3 + 4 * ePell L, ?_⟩; grind
  have hj_3p_M : jacobi (3 + 4 * ePell L) M = -1 := by
    let p : Nat := (3 + 4 * ePell L).toNat
    have hp_cast : (p : Int) = 3 + 4 * ePell L := Int.toNat_of_nonneg (by omega)
    have hp_odd : p % 2 = 1 := by omega
    have hcop_pM : Nat.gcd p M = 1 := by
      -- Any common divisor d divides 4*M - (4eL - 3)*p = 13, so d | 13.
      -- But p % 13 ∈ {11, 8}, so 13 ∤ p!
      have hd_g : Nat.gcd p M ∣ 13 := by
        have h1 : ((Nat.gcd p M : Nat) : Int) ∣ (p : Int) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left p M)
        have h2 : ((Nat.gcd p M : Nat) : Int) ∣ (M : Int) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right p M)
        rw [hp_cast] at h1
        have h3 : ((Nat.gcd p M : Nat) : Int) ∣ (4 * (M : Int) - (4 * (M : Int) - 13)) :=
          Int.dvd_sub (Int.dvd_mul_of_dvd_right h2) (Int.dvd_trans h1 h4M_p)
        have : 4 * (M : Int) - (4 * (M : Int) - 13) = 13 := by omega
        rw [this] at h3
        exact Int.natCast_dvd_natCast.mp h3
      rcases isPrime_13.2 _ hd_g with h1 | h13
      · exact h1
      · exfalso
        have hp13 : 13 ∣ p := h13 ▸ Nat.gcd_dvd_left p M
        have := Nat.mod_eq_zero_of_dvd hp13
        omega
    rw [← hp_cast]
    have hrec := jacobi_reciprocity hp_odd hM_odd hcop_pM
    simp only [hM_mod4] at hrec
    have hj_Mp : jacobi (M : Int) p = -1 := by
      have h4j : jacobi (4 * (M : Int)) p = jacobi (M : Int) p := by
        rw [show (4 : Int) = 2 * 2 by decide, Int.mul_assoc,
            jacobi_mul_left 2 (2 * (M : Int)) hp_odd,
            jacobi_mul_left 2 (M : Int) hp_odd, ← Int.mul_assoc]
        have h2p : jacobi 2 p * jacobi 2 p = 1 := by
          rw [jacobi_two hp_odd]; split <;> decide
        rw [h2p, Int.one_mul]
      rw [← h4j]
      have hcongr : (4 * (M : Int)) % (p : Int) = (13 : Int) % (p : Int) := by
        rw [hp_cast]; exact mod_eq_of_dvd_sub_int h4M_p
      rw [jacobi_congr hp_odd hcongr]
      have hp_mod13 : p % 13 = 11 ∨ p % 13 = 8 := by
        rcases hce13.2 with he2 | he11
        · left
          have h1 : (p : Int) % 13 = 11 := by rw [hp_cast, Int.add_emod, Int.mul_emod, he2]; decide
          omega
        · right
          have h1 : (p : Int) % 13 = 8 := by rw [hp_cast, Int.add_emod, Int.mul_emod, he11]; decide
          omega
      have hcop_13p : Nat.gcd 13 p = 1 :=
        isPrime_13.gcd_eq_one_of_not_dvd (fun h => by
          have h0 := Nat.mod_eq_zero_of_dvd h
          rcases hp_mod13 with hm | hm <;> rw [hm] at h0 <;> exact absurd h0 (by decide))
      have hrec2 := jacobi_reciprocity (by decide : 13 % 2 = 1) hp_odd hcop_13p
      have hnot4_2 : ¬ (13 % 4 = 3 ∧ p % 4 = 3) := fun ⟨h, _⟩ => by revert h; decide
      simp only [hnot4_2, ite_false] at hrec2
      have hp13_neg : jacobi (p : Int) 13 = -1 := by
        rw [jacobi_prime (p : Int) isPrime_13 (by decide)]
        rcases hce13.2 with he2 | he11
        · rw [legendre_congr (show (p : Int) % 13 = 11 % 13 by
            rw [hp_cast, Int.add_emod, Int.mul_emod, he2]; decide)]; decide
        · rw [legendre_congr (show (p : Int) % 13 = 8 % 13 by
            rw [hp_cast, Int.add_emod, Int.mul_emod, he11]; decide)]; decide
      rw [hp13_neg] at hrec2
      have hmul : jacobi 13 p * (-1) = 1 := hrec2
      omega
    rw [hj_Mp] at hrec
    simp at hrec
    omega
  -- Now prove jacobi (3 + 4 bL) M = -1 and jacobi (3 - 4 bL) M = -1!
  have hj_plus : jacobi (3 + 4 * bPell L) M = -1 := by
    rw [hM_fac, jacobi_mul_right (3 + 4 * bPell L) hf1_odd hf2_odd]
    have h1 : (3 + 4 * bPell L) % (f1 : Int) = (3 + 4 * ePell L) % (f1 : Int) := by
      apply mod_eq_of_dvd_sub_int
      have : 3 + 4 * bPell L - (3 + 4 * ePell L) = 4 * (bPell L - ePell L) := by omega
      rw [this]; exact Int.dvd_mul_of_dvd_right hb_f1
    have h2 : (3 + 4 * bPell L) % (f2 : Int) = (3 - 4 * ePell L) % (f2 : Int) := by
      apply mod_eq_of_dvd_sub_int
      have : 3 + 4 * bPell L - (3 - 4 * ePell L) = 4 * (bPell L + ePell L) := by omega
      rw [this]; exact Int.dvd_mul_of_dvd_right hb_f2
    rw [jacobi_congr hf1_odd h1, jacobi_congr hf2_odd h2]
    have h13_mod_f2 : ((3 + 4 * ePell L) * (3 - 4 * ePell L)) % (f2 : Int) = (13 : Int) % (f2 : Int) := by
      apply mod_eq_of_dvd_sub_int
      have hf2_dvd_M : (f2 : Int) ∣ (M : Int) := by
        rw [hM_fac, Int.natCast_mul]; exact Int.dvd_mul_left _ _
      exact Int.dvd_trans hf2_dvd_M hprod_13
    have hprod_j : jacobi (3 + 4 * ePell L) f2 * jacobi (3 - 4 * ePell L) f2 = 1 := by
      rw [← jacobi_mul_left (3 + 4 * ePell L) (3 - 4 * ePell L) hf2_odd,
          jacobi_congr hf2_odd h13_mod_f2, hj13_f2]
    have hj_eq : jacobi (3 - 4 * ePell L) f2 = jacobi (3 + 4 * ePell L) f2 := by
      rcases jacobi_val_cases (3 + 4 * ePell L) f2 with h | h | h <;>
      rcases jacobi_val_cases (3 - 4 * ePell L) f2 with h' | h' | h' <;>
      simp [h, h'] at hprod_j ⊢
    rw [hj_eq, ← jacobi_mul_right (3 + 4 * ePell L) hf1_odd hf2_odd, ← hM_fac, hj_3p_M]
  have hj_minus : jacobi (3 - 4 * bPell L) M = -1 := by
    rw [hM_fac, jacobi_mul_right (3 - 4 * bPell L) hf1_odd hf2_odd]
    have h1 : (3 - 4 * bPell L) % (f1 : Int) = (3 - 4 * ePell L) % (f1 : Int) := by
      apply mod_eq_of_dvd_sub_int
      have : 3 - 4 * bPell L - (3 - 4 * ePell L) = -4 * (bPell L - ePell L) := by omega
      rw [this]; exact Int.dvd_mul_of_dvd_right hb_f1
    have h2 : (3 - 4 * bPell L) % (f2 : Int) = (3 + 4 * ePell L) % (f2 : Int) := by
      apply mod_eq_of_dvd_sub_int
      have : 3 - 4 * bPell L - (3 + 4 * ePell L) = -4 * (bPell L + ePell L) := by omega
      rw [this]; exact Int.dvd_mul_of_dvd_right hb_f2
    rw [jacobi_congr hf1_odd h1, jacobi_congr hf2_odd h2]
    have hf1_mod13 : f1 % 13 = 4 := by
      have hc0 : cPell L % 13 = 0 := hce13.1
      have h3f : (3 * (f1 : Int)) % 13 = 12 := by
        rw [hf1_cast, Int.sub_emod, Int.mul_emod, hc0]; decide
      exact mod13_of_3mul f1 (by exact_mod_cast h3f)
    have hcop_13_f1 : Nat.gcd 13 f1 = 1 := isPrime_13.gcd_eq_one_of_not_dvd (fun h => by
      have := Nat.mod_eq_zero_of_dvd h; omega)
    have hj13_f1 : jacobi 13 f1 = 1 := by
      have hrec := jacobi_reciprocity (by decide : 13 % 2 = 1) hf1_odd hcop_13_f1
      have hnot4_1 : ¬ (13 % 4 = 3 ∧ f1 % 4 = 3) := by omega
      simp only [hnot4_1, ite_false] at hrec
      have hja : jacobi (f1 : Int) 13 = 1 := by
        rw [jacobi_prime (f1 : Int) isPrime_13 (by decide)]
        rw [legendre_congr (show (f1 : Int) % 13 = 4 % 13 by omega)]
        decide
      rw [hja, Int.mul_one] at hrec; exact hrec
    have h13_mod_f1 : ((3 + 4 * ePell L) * (3 - 4 * ePell L)) % (f1 : Int) = (13 : Int) % (f1 : Int) := by
      apply mod_eq_of_dvd_sub_int
      have hf1_dvd_M : (f1 : Int) ∣ (M : Int) := by
        rw [hM_fac, Int.natCast_mul]; exact Int.dvd_mul_right _ _
      exact Int.dvd_trans hf1_dvd_M hprod_13
    have hprod_j : jacobi (3 + 4 * ePell L) f1 * jacobi (3 - 4 * ePell L) f1 = 1 := by
      rw [← jacobi_mul_left (3 + 4 * ePell L) (3 - 4 * ePell L) hf1_odd,
          jacobi_congr hf1_odd h13_mod_f1, hj13_f1]
    have hj_eq : jacobi (3 - 4 * ePell L) f1 = jacobi (3 + 4 * ePell L) f1 := by
      rcases jacobi_val_cases (3 + 4 * ePell L) f1 with h | h | h <;>
      rcases jacobi_val_cases (3 - 4 * ePell L) f1 with h' | h' | h' <;>
      simp [h, h'] at hprod_j ⊢
    rw [hj_eq, ← jacobi_mul_right (3 + 4 * ePell L) hf1_odd hf2_odd, ← hM_fac, hj_3p_M]
  exact ⟨hM_odd, hj_plus, hj_minus⟩

theorem no_sol_div3_pos (t : Nat) (ht_pos : 1 ≤ t) (ht3 : 3 ∣ t) (Y : Int)
    (hY : 4 * Vseq t + 5 = Y * Y) : False := by
  rcases three_adic_split t ht_pos with ⟨r, q, hq3, hsplit⟩
  have hr_pos : 1 ≤ r := by
    by_cases hr0 : r = 0
    · subst hr0; simp at hsplit; subst hsplit
      exact absurd (Nat.mod_eq_zero_of_dvd ht3) hq3
    · omega
  let L := 3 ^ r
  have hL_mod12 : L % 12 = 3 ∨ L % 12 = 9 := three_pow_mod12 r hr_pos
  have hL_odd : L % 2 = 1 := by omega
  have hseq := UV_mod_M_seq L q
  let M : Nat := (4 * ePell L * ePell L + 1).toNat
  have ⟨_, he_nn⟩ := cePell_pos L
  have hM_cast : (M : Int) = 4 * ePell L * ePell L + 1 :=
    Int.toNat_of_nonneg (by
      have hsq := Int.mul_nonneg he_nn he_nn
      rw [show 4 * ePell L * ePell L = 4 * (ePell L * ePell L) by grind]; omega)
  have ⟨hM_odd, hj_plus, hj_minus⟩ := jacobi_3pm4bL_neg1 L hL_odd hL_mod12
  have hq_cases : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq_cases with hq1 | hq2
  · have hdvd := hseq.1 hq1
    rw [← hsplit, ← hM_cast] at hdvd
    have hdvd2 : (M : Int) ∣ (4 * Vseq t + 5 - (3 + 4 * bPell L)) := by
      have : 4 * Vseq t + 5 - (3 + 4 * bPell L) = 2 * (2 * Vseq t + 1 - 2 * bPell L) := by omega
      rw [this]; exact Int.dvd_mul_of_dvd_right hdvd
    have hmod : (Y * Y) % (M : Int) = (3 + 4 * bPell L) % (M : Int) := by
      rw [← hY]; exact mod_eq_of_dvd_sub_int hdvd2
    have hja := jacobi_congr hM_odd hmod
    rw [hj_plus] at hja
    exact jacobi_sq_ne_neg_one Y hM_odd hja
  · have hdvd := hseq.2 hq2
    rw [← hsplit, ← hM_cast] at hdvd
    have hdvd2 : (M : Int) ∣ (4 * Vseq t + 5 - (3 - 4 * bPell L)) := by
      have : 4 * Vseq t + 5 - (3 - 4 * bPell L) = 2 * (2 * Vseq t + 1 + 2 * bPell L) := by omega
      rw [this]; exact Int.dvd_mul_of_dvd_right hdvd
    have hmod : (Y * Y) % (M : Int) = (3 - 4 * bPell L) % (M : Int) := by
      rw [← hY]; exact mod_eq_of_dvd_sub_int hdvd2
    have hja := jacobi_congr hM_odd hmod
    rw [hj_minus] at hja
    exact jacobi_sq_ne_neg_one Y hM_odd hja

/-! ### Part 7: Main Theorems -/

theorem erdos677_k4_iff (n m : Nat) (hnm : n < m) :
    lcm4 n = lcm4 m ↔ n = 1 ∧ m = 2 := by
  constructor
  · intro heq
    have ⟨hm3, hn3, hprod⟩ := lcm4_eq_imp_3mul hnm heq
    let U : Int := ((m + 2) * (m + 3) : Nat) - 1
    let V : Int := ((n + 2) * (n + 3) : Nat) - 1
    have hU_pos : 1 ≤ U := by
      dsimp [U]
      have : (6 : Int) ≤ ((m : Int) + 2) * ((m : Int) + 3) :=
        Int.mul_le_mul (show (2 : Int) ≤ (m : Int) + 2 by omega) (show (3 : Int) ≤ (m : Int) + 3 by omega)
          (by omega) (by omega)
      grind
    have hV_pos : 1 ≤ V := by
      dsimp [V]
      have : (6 : Int) ≤ ((n : Int) + 2) * ((n : Int) + 3) :=
        Int.mul_le_mul (show (2 : Int) ≤ (n : Int) + 2 by omega) (show (3 : Int) ≤ (n : Int) + 3 by omega)
          (by omega) (by omega)
      grind
    have hPm : (prod4 m : Int) = U * U - 1 := by
      unfold prod4; dsimp [U]; grind
    have hPn : (prod4 n : Int) = V * V - 1 := by
      unfold prod4; dsimp [V]; grind
    have hpel : U * U - 3 * (V * V) = -2 := by
      have hpZ : 3 * (prod4 n : Int) = (prod4 m : Int) := by exact_mod_cast hprod
      rw [hPm, hPn] at hpZ
      omega
    have hX : 4 * U + 5 = ((2 * m + 5 : Int) * (2 * m + 5 : Int)) := by
      dsimp [U]; grind
    have hY : 4 * V + 5 = ((2 * n + 5 : Int) * (2 * n + 5 : Int)) := by
      dsimp [V]; grind
    have h9 : (9 : Int) ∣ 4 * U + 5 := by
      rw [hX]
      obtain ⟨q, hq⟩ : ∃ q : Nat, m = 3 * q + 2 := ⟨m / 3, by omega⟩
      subst hq
      have h3 : (3 : Int) ∣ (2 * ((3 * q + 2 : Nat) : Int) + 5) := ⟨2 * (q : Int) + 3, by omega⟩
      exact Int.mul_dvd_mul h3 h3
    rcases pell_neg2_classify U V hU_pos hV_pos hpel with ⟨k, hUk, hVk⟩
    have hkeven : k % 2 = 0 := even_of_nine_dvd_4U5 k (hUk ▸ h9)
    let t := k / 2
    have hkt : k = 2 * t := by omega
    rw [hkt] at hUk hVk
    have hUt : U = Useq t := hUk
    have hVt : V = Vseq t := hVk
    rw [hUt] at hX
    rw [hVt] at hY
    have ht_cases := mod13_prune t (2 * m + 5) (2 * n + 5) hX hY
    by_cases ht0 : t = 0
    · rw [ht0] at hX
      have hU0 : Useq 0 = 1 := by decide
      rw [hU0] at hX
      have h5 : (5 : Int) ≤ 2 * (m : Int) + 5 := by omega
      have : 25 ≤ (2 * (m : Int) + 5) * (2 * (m : Int) + 5) :=
        Int.mul_le_mul h5 h5 (by omega) (by omega)
      omega
    · by_cases ht1 : t = 1
      · rw [ht1] at hX hY
        have hU1 : Useq 1 = 19 := by decide
        have hV1 : Vseq 1 = 11 := by decide
        rw [hU1] at hX
        rw [hV1] at hY
        have hm2 : m = 2 := by
          by_cases hc : m = 2
          · exact hc
          · exfalso
            by_cases hlt : m < 2
            · have hm_hi : 2 * (m : Int) + 5 ≤ 7 := by omega
              have : (2 * (m : Int) + 5) * (2 * (m : Int) + 5) ≤ 49 :=
                Int.mul_le_mul hm_hi hm_hi (by omega) (by omega)
              omega
            · have hm_lo : (11 : Int) ≤ 2 * (m : Int) + 5 := by omega
              have : 121 ≤ (2 * (m : Int) + 5) * (2 * (m : Int) + 5) :=
                Int.mul_le_mul hm_lo hm_lo (by omega) (by omega)
              omega
        have hn1 : n = 1 := by
          by_cases hc : n = 1
          · exact hc
          · exfalso
            by_cases hlt : n < 1
            · have hn_hi : 2 * (n : Int) + 5 ≤ 5 := by omega
              have : (2 * (n : Int) + 5) * (2 * (n : Int) + 5) ≤ 25 :=
                Int.mul_le_mul hn_hi hn_hi (by omega) (by omega)
              omega
            · have hn_lo : (9 : Int) ≤ 2 * (n : Int) + 5 := by omega
              have : 81 ≤ (2 * (n : Int) + 5) * (2 * (n : Int) + 5) :=
                Int.mul_le_mul hn_lo hn_lo (by omega) (by omega)
              omega
        exact ⟨hn1, hm2⟩
      · exfalso
        rcases ht_cases with h0 | h1 | h3
        · exact no_sol_div3_pos t (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (2 * n + 5) hY
        · exact no_sol_odd_ge3 t (by omega) (by omega) (2 * n + 5) hY
        · exact no_sol_odd_ge3 t (by omega) (by omega) (2 * n + 5) hY
  · rintro ⟨rfl, rfl⟩
    decide

theorem erdos677_k4_disjoint (n m : Nat) (h : n + 4 ≤ m) : lcm4 n ≠ lcm4 m := by
  intro heq
  have ⟨hn, hm⟩ := (erdos677_k4_iff n m (by omega)).mp heq
  omega

#print axioms erdos677_k2
#print axioms erdos677_k4_iff
#print axioms erdos677_k4_disjoint

end Erdos677
