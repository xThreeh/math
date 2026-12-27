section

namespace BanLinial

/-- Finite simple graphs on `n` vertices. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ x y, adj x y = adj y x
  irrefl : ∀ x, adj x x = false

/-- Number of neighbours of `x` in the set `p`. -/
def Graph.deg {n} (G : Graph n) (p : Fin n → Bool) (x : Fin n) : Nat :=
  (List.finRange n).countP (fun y => G.adj x y && p y)

def Graph.Regular {n} (G : Graph n) (d : Nat) : Prop := ∀ x, G.deg (fun _ => true) x = d

inductive Graph.Reach {n} (G : Graph n) : Fin n → Fin n → Prop
  | refl (x) : Graph.Reach G x x
  | step {x y z} : Graph.Reach G x y → G.adj y z = true → Graph.Reach G x z

def Graph.Connected {n} (G : Graph n) : Prop := ∀ x y, G.Reach x y

/-- In a `d`-regular graph, the partition `(p, not p)` is `(s/d)`-internal: both parts are nonempty,
each vertex of `p` has at least `s` neighbours in `p`, and each vertex outside `p` has at least
`d - s` neighbours outside `p`. -/
def Graph.Internal {n} (G : Graph n) (d s : Nat) (p : Fin n → Bool) : Prop :=
  (∃ x, p x = true) ∧ (∃ x, p x = false) ∧
  (∀ x, p x = true → s ≤ G.deg p x) ∧ (∀ x, p x = false → d - s ≤ G.deg (fun y => !p y) x)

/-- **Main theorem.** Let `d + 1 = t (2k + 1)` with `t, k ≥ 1`. For every `s ≤ d` with `s < t k` or
`d - s < t k` there are arbitrarily large connected `d`-regular graphs without an
`(s/d)`-internal partition. -/
theorem no_internal_partition (t k s d N : Nat) (ht : 1 ≤ t) (hk : 1 ≤ k) (hd : d + 1 = t * (2 * k + 1))
    (hsd : s ≤ d) (hs : s < t * k ∨ d - s < t * k) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  sorry

/-- Even degree: only `s = d/2` is left out. -/
theorem even_degree (k s N : Nat) (hk : 1 ≤ k) (hs : s ≤ 2 * k) (hne : s ≠ k) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular (2 * k) ∧ G.Connected ∧ ¬ ∃ p, G.Internal (2 * k) s p := by
  sorry

/-- Degree `1` modulo `4`: only `s = (d - 1)/2` and `s = (d + 1)/2` are left out. -/
theorem degree_one_mod_four (k s N : Nat) (hk : 1 ≤ k) (hs : s ≤ 4 * k + 1) (h1 : s ≠ 2 * k) (h2 : s ≠ 2 * k + 1) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular (4 * k + 1) ∧ G.Connected ∧ ¬ ∃ p, G.Internal (4 * k + 1) s p := by
  sorry

end BanLinial

end

section

namespace BanLinial

/-- **Second theorem.** Let `d + 1 = t m` with `m` one of 8, 12, 16, 20, 24, 28 and 32. For every `s ≤ d` with
`s < t (m / 2 - 1)` or `d - s < t (m / 2 - 1)` there are arbitrarily large connected `d`-regular graphs without
an `(s/d)`-internal partition. -/
theorem multiples_of_four (m t s d N : Nat) (hm : m = 8 ∨ m = 12 ∨ m = 16 ∨ m = 20 ∨ m = 24 ∨ m = 28 ∨ m = 32) (ht : 1 ≤ t)
    (hd : d + 1 = t * m) (hsd : s ≤ d) (hs : s < t * (m / 2 - 1) ∨ d - s < t * (m / 2 - 1)) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  sorry

/-- Degree at most 34: only the central thresholds are left out, `d/2` for even `d` and `(d - 1)/2`, `(d + 1)/2`
for odd `d`. -/
theorem small_degrees (d s N : Nat) (hd : d ≤ 34) (h1 : 1 ≤ s) (h2 : s < d) (h3 : 2 * s ≠ d) (h4 : 2 * s + 1 ≠ d)
    (h5 : 2 * s ≠ d + 1) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  sorry

/-- Every degree `d ≥ 10` and every threshold below `5 (d + 1) / 12`. -/
theorem five_twelfths (d s N : Nat) (hd : 10 ≤ d) (hsd : s ≤ d) (hs : 12 * s < 5 * (d + 1) ∨ 12 * (d - s) < 5 * (d + 1)) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  sorry

/-- Every degree `d ≥ 16` and every threshold below `4 (d + 1) / 9`. -/
theorem four_ninths (d s N : Nat) (hd : 16 ≤ d) (hsd : s ≤ d) (hs : 9 * s < 4 * (d + 1) ∨ 9 * (d - s) < 4 * (d + 1)) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  sorry

end BanLinial

end
