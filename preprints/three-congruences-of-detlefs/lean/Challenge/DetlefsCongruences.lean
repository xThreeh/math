import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic

namespace DetlefsCongruences

open Finset

/-- The Franel number `∑ C(n, k) ^ 3`. -/
def franel (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.choose k ^ 3

/-- `C(3pm, pm) ≡ C(3m, m)` and `C(4pm, pm) ≡ C(4m, m)` modulo `p`, for every factor `c`. -/
theorem choose_reduce {p : ℕ} (hp : p.Prime) (c m : ℕ) :
    (c * (p * m)).choose (p * m) ≡ (c * m).choose m [MOD p] := by
  sorry

/-- `f(pm) ≡ f(m)` modulo `p` for the Franel numbers. -/
theorem franel_reduce {p : ℕ} (hp : p.Prime) (m : ℕ) : franel (p * m) ≡ franel m [MOD p] := by
  sorry

theorem franel_sieve {n p : ℕ} (h : franel n ≡ 2 [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) :
    franel (n / p) ≡ 2 [MOD p] := by
  sorry

theorem three_sieve {n p : ℕ} (h : (3 * n).choose n ≡ 3 [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) :
    (3 * (n / p)).choose (n / p) ≡ 3 [MOD p] := by
  sorry

theorem four_sieve {n p : ℕ} (h : (4 * n).choose n ≡ 4 [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) :
    (4 * (n / p)).choose (n / p) ≡ 4 [MOD p] := by
  sorry

/-- Every prime satisfies the first congruence. -/
theorem franel_prime {p : ℕ} (hp : p.Prime) : franel p ≡ 2 [MOD p ^ 3] := by
  sorry

end DetlefsCongruences

/-! The program of the search, as in `DetlefsCongruences/Program.lean`. -/

namespace DetlefsCongruences

/-- `acc * b ^ e` modulo `m`. -/
def powMod (m b e acc : Nat) : Nat :=
  if e = 0 then acc % m
  else powMod m (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)
termination_by e
decreasing_by omega

/-- `a = p ^ α * s` with `p ∤ s`. -/
def strip (p a : Nat) : Nat × Nat :=
  if h : 2 ≤ p ∧ 0 < a ∧ a % p = 0 then ((strip p (a / p)).1 + 1, (strip p (a / p)).2) else (0, a)
termination_by a
decreasing_by exact Nat.div_lt_self h.2.1 (by omega)

/-- The least divisor `d' ≥ d` of `n` if `d' * d' ≤ n`, and `n` otherwise. -/
def leastFrom (n d : Nat) : Nat :=
  if n < d * d then n else if n % d = 0 then d else leastFrom n (d + 1)
termination_by n + 1 - d
decreasing_by
  have : d ≤ n := by
    rcases Nat.eq_zero_or_pos d with h | h
    · omega
    · exact Nat.le_trans (Nat.le_mul_of_pos_left d h) (by omega)
  omega

/-- Some primes that divide `n` (all of them while `fuel` lasts). -/
def primesOf : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if 2 ≤ n then leastFrom n 2 :: primesOf fuel (n / Nat.pow (leastFrom n 2) (strip (leastFrom n 2) n).1) else []

/-- `∏_{i < b} (a - i)` modulo `m`. -/
def descMod (m a : Nat) : Nat → Nat
  | 0 => 1 % m
  | i + 1 => descMod m a i * (a - i) % m

/-- `b!` modulo `m`. -/
def factMod (m : Nat) : Nat → Nat
  | 0 => 1 % m
  | i + 1 => factMod m i * (i + 1) % m

/-- `C(a, b)` modulo a prime `p`, for `b < p`. -/
def smallChoose (p a b : Nat) : Nat := descMod p a b * powMod p (factMod p b) (p - 2) 1 % p

/-- `C(A, B)` modulo a prime `p`, by Lucas' theorem. -/
def lucasChoose (p A B : Nat) : Nat :=
  if h : A = 0 ∨ p < 2 then (if B = 0 then 1 % p else 0)
  else smallChoose p (A % p) (B % p) * lucasChoose p (A / p) (B / p) % p
termination_by A
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- After `i` steps, `C(d, i)` and `∑_{k ≤ i} C(d, k) ^ 3` modulo `p`. -/
def franelStep (p d : Nat) : Nat → Nat × Nat
  | 0 => (1 % p, 1 % p)
  | i + 1 =>
    let s := franelStep p d i
    let c := s.1 * (d - i) % p * powMod p (i + 1) (p - 2) 1 % p
    (c, (s.2 + c * c % p * c) % p)

/-- The Franel number `f(d)` modulo a prime `p`, for `d < p`. -/
def smallFranel (p d : Nat) : Nat := (franelStep p d d).2

/-- `f(m)` modulo a prime `p`, digit by digit. -/
def lucasFranel (p m : Nat) : Nat :=
  if h : m = 0 ∨ p < 2 then 1 % p
  else smallFranel p (m % p) * lucasFranel p (m / p) % p
termination_by m
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- `C(A + N, N)` modulo `q`, without inverses. After `i` steps `U` and `V` are the products of the parts prime to `p`
of `A + 1, …, A + i` and of `1, …, i` modulo `q`, and `C(A + i, i) = p ^ e * w` with `w * V ≡ U`. -/
def chooseGo (p q A N i e U V : Nat) : Nat × Nat × Nat :=
  if i < N then
    let a := strip p (A + i + 1)
    let b := strip p (i + 1)
    chooseGo p q A N (i + 1) (e + a.1 - b.1) (U * a.2 % q) (V * b.2 % q)
  else (e, U, V)
termination_by N - i

/-- `f(n)` modulo `q`, without inverses. After `k` steps `C(n, k) = p ^ e * w` with `w * D ≡ N`, and
`S ≡ D ^ 3 * ∑_{i ≤ k} C(n, i) ^ 3`. -/
def franelGo (p q n k e N D S : Nat) : Nat × Nat :=
  if k < n then
    let a := strip p (n - k)
    let b := strip p (k + 1)
    let e' := e + a.1 - b.1
    let N' := N * a.2 % q
    franelGo p q n (k + 1) e' N' (D * b.2 % q)
      ((S * (b.2 * b.2 % q * b.2 % q) + powMod q p (3 * e') 1 * (N' * N' % q * N' % q)) % q)
  else (S, D)
termination_by n - k

/-- `F(m)` modulo `p`: the Franel number for `k = 2`, and `C(k m, m)` for `k = 3, 4`. -/
def modP (k p m : Nat) : Nat := if k = 2 then lucasFranel p m else lucasChoose p (k * m) m

/-- `F(n) ≢ k` modulo `q = p ^ j`. -/
def differs (k p j n : Nat) : Bool :=
  let q := Nat.pow p j
  if k = 2 then
    let r := franelGo p q n 0 0 (1 % q) (1 % q) (1 % q)
    r.1 % q != 2 * (r.2 * r.2 % q * r.2) % q
  else
    let r := chooseGo p q ((k - 1) * n) n 0 0 (1 % q) (1 % q)
    powMod q p r.1 1 * r.2.1 % q != k * r.2.2 % q

/-- `F(n) ≢ k` modulo `n ^ 3`, shown with one prime `p` that divides `n`: modulo `p` with Lucas' theorem, and
otherwise modulo `p ^ (3 v)`, where `p ^ v` is the power of `p` in `n`. -/
def okN (k n : Nat) : Bool :=
  (primesOf 64 n).any (fun p => modP k p (n / p) != k % p) ||
    (primesOf 64 n).any (fun p => differs k p (3 * (strip p n).1) n)

/-- Every `n` with `n ≤ m < hi` is prime or passes the test for the three functions. -/
def checkFrom (hi n : Nat) : Bool :=
  if n < hi then
    if leastFrom n 2 == n || (okN 2 n && okN 3 n && okN 4 n) then checkFrom hi (n + 1) else false
  else true
termination_by hi - n

/-- One of the 100 parts of the search below `10 ^ 7`. -/
def part (i : Nat) : Bool := checkFrom (100000 * (i + 1)) (max 2 (100000 * i))

/-- The first `N` parts of the search; `checkAll 100` is the whole search. It takes `N` so that the compiled program
does not evaluate it when it starts. -/
def checkAll (N : Nat) : Bool := (List.range N).all part

/-- If the program answers `checkAll 100 = true`, no composite `n < 10 ^ 7` satisfies any of the three
congruences. -/
theorem detlefs_of_check (hc : checkAll 100 = true) (n : ℕ) (h2 : 2 ≤ n) (hn : n < 10 ^ 7) (hp : ¬ n.Prime) :
    ¬ franel n ≡ 2 [MOD n ^ 3] ∧ ¬ (3 * n).choose n ≡ 3 [MOD n ^ 3] ∧ ¬ (4 * n).choose n ≡ 4 [MOD n ^ 3] := by
  sorry

end DetlefsCongruences
