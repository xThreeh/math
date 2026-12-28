

namespace ZeilbergerUnfairBet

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

/-- Integer correlation sum `∑_{s=1}^{n} 1[hasShift u v s] · q^{l-s}`. -/
def corrAux (q l : Nat) (u v : Fin l → Fin q) : Nat → Nat
  | 0 => 0
  | s + 1 => corrAux q l u v s + if hasShift u v (s + 1) then q ^ (l - (s + 1)) else 0

def corr (q l : Nat) (u v : Fin l → Fin q) : Nat :=
  corrAux q l u v (l - 1)

/-- `tailSum q k = ∑_{j=1}^{k} q^j`. -/
def tailSum (q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tailSum q k + q ^ (k + 1)

/-- `cMax q l = ∑_{j=1}^{l-1} q^j`. -/
def cMax (q l : Nat) : Nat :=
  tailSum q (l - 1)

/-- Scaled variance denominator `q^l + corr A A + corr B B - corr A B - corr B A`. -/
def denomInt (q l : Nat) (A B : Fin l → Fin q) : Int :=
  (q ^ l : Int) + corr q l A A + corr q l B B - corr q l A B - corr q l B A

/-- Predicate: word `B` is constant. -/
def isConst {l q : Nat} (B : Fin l → Fin q) : Prop :=
  ∀ i j : Fin l, B i = B j

/-- Extremal pairs `(c^{l-1} d, c^l)` and `(d c^{l-1}, c^l)` for distinct `c ≠ d`. -/
def isExtremalPair (l q : Nat) (hl : 2 ≤ l) (A B : Fin l → Fin q) : Prop :=
  ∃ c d : Fin q, c ≠ d ∧ (∀ i : Fin l, B i = c) ∧
    (((∀ i : Fin l, i.val < l - 1 → A i = c) ∧ A ⟨l - 1, by omega⟩ = d) ∨
     (A ⟨0, by omega⟩ = d ∧ (∀ i : Fin l, 0 < i.val → A i = c)))

/-- Full-alphabet denominator `dFull q l = q^l + cMax q l - tailSum q (l - q + 1)`. -/
def dFull (q l : Nat) : Int :=
  (q ^ l : Int) + cMax q l - tailSum q (l - q + 1)

/-- **Theorem 1 (Ekhad-Zeilberger Most Unfair Bet, Universal Bound).** -/
theorem zeilberger_most_unfair_bet {q l : Nat} (hq : 2 ≤ q) (hl : 2 ≤ l)
    (A B : Fin l → Fin q) (hgt : corr q l B B > corr q l A A) :
    0 < denomInt q l A B ∧
    (q ^ l : Int) * ((corr q l B B : Int) - corr q l A A) ^ 2 ≤
      (cMax q l : Int) ^ 2 * denomInt q l A B := by
  sorry

/-- **Theorem 2 (Exact Uniqueness of Extremal Pairs).** -/
theorem zeilberger_most_unfair_bet_eq_iff {q l : Nat} (hq : 2 ≤ q) (hl : 2 ≤ l)
    (A B : Fin l → Fin q) (hgt : corr q l B B > corr q l A A) :
    (q ^ l : Int) * ((corr q l B B : Int) - corr q l A A) ^ 2 =
      (cMax q l : Int) ^ 2 * denomInt q l A B ↔
    isExtremalPair l q hl A B := by
  sorry

/-- **Theorem 3 (Full-Alphabet Most Unfair Bet, matching `Litt.txt`).** -/
theorem zeilberger_full_alphabet_bound {q l : Nat} (hq : 2 ≤ q) (hlq : q ≤ l)
    (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (hgt : corr q l B B > corr q l A A) :
    dFull q l * ((corr q l B B : Int) - corr q l A A) ^ 2 ≤
      (cMax q l : Int) ^ 2 * denomInt q l A B := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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

/-- If the alphabet has at least `2 l` letters, no word of the pair overlaps itself and the bet is fair. -/
theorem very_large_alphabet_fair {l q : Nat} (hl : 2 ≤ l) (hq : 2 * l ≤ q) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x)) :
    corr q l A A = 0 ∧ corr q l B B = 0 := by
  sorry

/-- The most unfair bet that uses the whole alphabet, for `l + 2 ≤ q < 2 l`. -/
theorem large_alphabet_bound {l q : Nat} (h1 : l + 2 ≤ q) (h2 : q < 2 * l) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (hgt : corr q l B B > corr q l A A) :
    ((q ^ l : Int) + blockCorr q l) * ((corr q l B B : Int) - corr q l A A) ^ 2 ≤
      (blockCorr q l : Int) ^ 2 * denomInt q l A B := by
  sorry

/-- Only the pairs of `isBlockPair` attain the bound. -/
theorem large_alphabet_eq_iff {l q : Nat} (h1 : l + 2 ≤ q) (h2 : q < 2 * l) (A B : Fin l → Fin q)
    (hcov : ∀ x : Fin q, (∃ i : Fin l, A i = x) ∨ (∃ i : Fin l, B i = x))
    (hgt : corr q l B B > corr q l A A) :
    ((q ^ l : Int) + blockCorr q l) * ((corr q l B B : Int) - corr q l A A) ^ 2 =
      (blockCorr q l : Int) ^ 2 * denomInt q l A B ↔ isBlockPair A B := by
  sorry

end ZeilbergerUnfairBet
