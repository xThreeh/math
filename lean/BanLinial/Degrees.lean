import BanLinial.Wide9
import BanLinial.Wide10
import BanLinial.Wide11
import BanLinial.Weighted28
import BanLinial.Weighted32

/-!
# Degrees `d` with `d + 1` divisible by four
-/

namespace BanLinial

/-- **Second theorem.** Let `d + 1 = t m` with `m` one of 8, 12, 16, 20, 24, 28 and 32. For every `s ≤ d` with
`s < t (m / 2 - 1)` or `d - s < t (m / 2 - 1)` there are arbitrarily large connected `d`-regular graphs without
an `(s/d)`-internal partition. -/
theorem multiples_of_four (m t s d N : Nat) (hm : m = 8 ∨ m = 12 ∨ m = 16 ∨ m = 20 ∨ m = 24 ∨ m = 28 ∨ m = 32) (ht : 1 ≤ t)
    (hd : d + 1 = t * m) (hsd : s ≤ d) (hs : s < t * (m / 2 - 1) ∨ d - s < t * (m / 2 - 1)) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  have key : ∀ s, s ≤ d → s < t * (m / 2 - 1) →
      ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ (¬ ∃ p, G.Internal d s p) ∧ ¬ ∃ p, G.Internal d (d - s) p := by
    intro s hsd hs
    -- thresholds covered by the first theorem
    have old : ∀ t' k, 1 ≤ t' → 1 ≤ k → d + 1 = t' * (2 * k + 1) → s < t' * k →
        ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ (¬ ∃ p, G.Internal d s p) ∧ ¬ ∃ p, G.Internal d (d - s) p := by
      intro t' k a b c e
      obtain ⟨n, h1, G, h2, h3, h4⟩ := no_internal_partition t' k s d N a b c hsd (Or.inl e)
      refine ⟨n, h1, G, h2, h3, h4, fun ⟨p, h⟩ => h4 ⟨_, by have := h.swap (by omega); rwa [show d - (d - s) = s by omega] at this⟩⟩
    have dm := Nat.div_add_mod s t
    have ml := Nat.mod_lt s (show 0 < t by omega)
    have q : s / t < m / 2 - 1 := Nat.div_lt_of_lt_mul hs
    generalize hc : s / t = c at dm q
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact large_graphs (by omega) good8 table8 checked8_1 ht hd (by omega) hsd N
      · exact large_graphs (by omega) good8 table8 checked8_2 ht hd (by omega) hsd N
      · exact large_graphs (by omega) good8 table8 checked8_3 ht hd (by omega) hsd N
    · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact old (4 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact large_graphs (by omega) good12 table12 checked12_5 ht hd (by omega) hsd N
    · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact large_graphs (by omega) good16 table16 checked16_1 ht hd (by omega) hsd N
      · exact large_graphs (by omega) good16 table16 checked16_2 ht hd (by omega) hsd N
      · exact large_graphs (by omega) good16 table16 checked16_3 ht hd (by omega) hsd N
      · exact large_graphs (by omega) good16 table16 checked16_4 ht hd (by omega) hsd N
      · exact large_graphs (by omega) good16 table16 checked16_5 ht hd (by omega) hsd N
      · exact large_graphs (by omega) good16 table16 checked16_6 ht hd (by omega) hsd N
      · exact large_graphs (by omega) good16 table16 checked16_7 ht hd (by omega) hsd N
    · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact old (4 * t) 2 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 2 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 2 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 2 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 2 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 2 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 2 (by omega) (by omega) (by omega) (by omega)
      · exact old (4 * t) 2 (by omega) (by omega) (by omega) (by omega)
      · exact large_graphs (by omega) good20 table20 checked20_9 ht hd (by omega) hsd N
    · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact old (8 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (8 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (8 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (8 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (8 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (8 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (8 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact old (8 * t) 1 (by omega) (by omega) (by omega) (by omega)
      · exact large_graphs_of (by omega) good24 table24 (rigid24 ends24_9 holds24_9) ht hd (by omega) hsd N
      · exact large_graphs_of (by omega) good24 table24 (rigid24 ends24_10 holds24_10) ht hd (by omega) hsd N
      · exact large_graphs_of (by omega) good24 table24 (rigid24 ends24_11 holds24_11) ht hd (by omega) hsd N
    · by_cases hlt : c < 12
      · have hs12 : s < (4 * t) * 3 := by
          have : t * c + t ≤ t * 12 := by
            have := Nat.mul_le_mul_left t (show c + 1 ≤ 12 by omega)
            rwa [Nat.mul_add, Nat.mul_one] at this
          omega
        exact old (4 * t) 3 (by omega) (by omega) (by omega) hs12
      · have : c = 12 := by omega
        exact degree28_blow t s d N ht hd (by omega) hsd
    · by_cases hlt : c < 14
      · have t2 : 1 ≤ 2 * t := by omega
        have hd2 : d + 1 = (2 * t) * 16 := by omega
        have hs14 : s < (2 * t) * 7 := by
          have : t * c + t ≤ t * 14 := by
            have := Nat.mul_le_mul_left t (show c + 1 ≤ 14 by omega)
            rwa [Nat.mul_add, Nat.mul_one] at this
          omega
        have h16 : s / (2 * t) < 7 := Nat.div_lt_of_lt_mul hs14
        generalize hq_val : s / (2 * t) = q16 at h16
        have : q16 = 0 ∨ q16 = 1 ∨ q16 = 2 ∨ q16 = 3 ∨ q16 = 4 ∨ q16 = 5 ∨ q16 = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact large_graphs (by omega) good16 table16 checked16_1 t2 hd2 (by omega) hsd N
        · exact large_graphs (by omega) good16 table16 checked16_2 t2 hd2 (by omega) hsd N
        · exact large_graphs (by omega) good16 table16 checked16_3 t2 hd2 (by omega) hsd N
        · exact large_graphs (by omega) good16 table16 checked16_4 t2 hd2 (by omega) hsd N
        · exact large_graphs (by omega) good16 table16 checked16_5 t2 hd2 (by omega) hsd N
        · exact large_graphs (by omega) good16 table16 checked16_6 t2 hd2 (by omega) hsd N
        · exact large_graphs (by omega) good16 table16 checked16_7 t2 hd2 (by omega) hsd N
      · have : c = 14 := by omega
        exact degree32_blow t s d N ht hd (by omega) hsd
  rcases hs with h | h
  · obtain ⟨n, a, G, b, c, e, _⟩ := key s hsd h
    exact ⟨n, a, G, b, c, e⟩
  · obtain ⟨n, a, G, b, c, _, e⟩ := key (d - s) (by omega) h
    rw [show d - (d - s) = s by omega] at e
    exact ⟨n, a, G, b, c, e⟩

/-- Degree at most 34: only the central thresholds are left out, `d/2` for even `d` and `(d - 1)/2`, `(d + 1)/2`
for odd `d`. -/
theorem small_degrees (d s N : Nat) (hd : d ≤ 34) (h1 : 1 ≤ s) (h2 : s < d) (h3 : 2 * s ≠ d) (h4 : 2 * s + 1 ≠ d)
    (h5 : 2 * s ≠ d + 1) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  by_cases e : d % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
    exact even_degree k s N (by omega) (by omega) (by omega)
  by_cases e' : d % 4 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, d = 4 * k + 1 := ⟨d / 4, by omega⟩
    exact degree_one_mod_four k s N (by omega) (by omega) (by omega) (by omega)
  have : d = 7 ∨ d = 11 ∨ d = 15 ∨ d = 19 ∨ d = 23 ∨ d = 27 ∨ d = 31 := by omega
  exact multiples_of_four (d + 1) 1 s d N (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Every degree `d ≥ 10` and every threshold below `5 (d + 1) / 12`. -/
theorem five_twelfths (d s N : Nat) (hd : 10 ≤ d) (hsd : s ≤ d) (hs : 12 * s < 5 * (d + 1) ∨ 12 * (d - s) < 5 * (d + 1)) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  by_cases h1 : (d + 1) % 12 = 0
  · exact multiples_of_four 12 ((d + 1) / 12) s d N (by omega) (by omega) (by omega) hsd (by omega)
  by_cases h2 : (d + 1) % 16 = 0
  · exact multiples_of_four 16 ((d + 1) / 16) s d N (by omega) (by omega) (by omega) hsd (by omega)
  by_cases h3 : (d + 1) % 20 = 0
  · exact multiples_of_four 20 ((d + 1) / 20) s d N (by omega) (by omega) (by omega) hsd (by omega)
  have first : ∀ t k, 1 ≤ t → d + 1 = t * (2 * k + 1) → (k = 1 ∨ k = 2 ∨ 3 ≤ k) → (3 ≤ k ∨ t ≤ 2) →
      ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
    intro t k ht e hk h
    have e' : d + 1 = 2 * (t * k) + t := by rw [e, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    have : 3 ≤ k := by
      rcases hk with rfl | rfl | hk <;> omega
    have := Nat.mul_le_mul_left t this
    exact no_internal_partition t k s d N ht (by omega) e hsd (by omega)
  by_cases a : (d + 1) % 2 = 1
  · exact first 1 (d / 2) (by omega) (by omega) (by omega) (by omega)
  by_cases b : (d + 1) % 4 = 2
  · exact first 2 (d / 4) (by omega) (by omega) (by omega) (by omega)
  by_cases c : (d + 1) % 8 = 4
  · obtain ⟨k, hk⟩ : ∃ k, d + 1 = 4 * (2 * k + 1) := ⟨d / 8, by omega⟩
    have : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by omega
    exact first 4 k (by omega) hk (by omega) (by omega)
  · obtain ⟨k, hk⟩ : ∃ k, d + 1 = 8 * (2 * k + 1) := ⟨d / 16, by omega⟩
    have : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> omega
    exact first 8 k (by omega) hk (by omega) (by omega)

/-- Every degree `d ≥ 16` and every threshold below `4 (d + 1) / 9`. -/
theorem four_ninths (d s N : Nat) (hd : 16 ≤ d) (hsd : s ≤ d) (hs : 9 * s < 4 * (d + 1) ∨ 9 * (d - s) < 4 * (d + 1)) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
  by_cases h1 : (d + 1) % 20 = 0
  · exact multiples_of_four 20 ((d + 1) / 20) s d N (by omega) (by omega) (by omega) hsd (by omega)
  by_cases h2 : (d + 1) % 24 = 0
  · exact multiples_of_four 24 ((d + 1) / 24) s d N (by omega) (by omega) (by omega) hsd (by omega)
  by_cases h3 : (d + 1) % 28 = 0
  · exact multiples_of_four 28 ((d + 1) / 28) s d N (by omega) (by omega) (by omega) hsd (by omega)
  by_cases h4 : (d + 1) % 32 = 0
  · exact multiples_of_four 32 ((d + 1) / 32) s d N (by omega) (by omega) (by omega) hsd (by omega)
  by_cases a : (d + 1) % 2 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
    exact even_degree k s N (by omega) (by omega) (by omega)
  by_cases b : (d + 1) % 4 = 2
  · obtain ⟨k, rfl⟩ : ∃ k, d = 4 * k + 1 := ⟨d / 4, by omega⟩
    exact degree_one_mod_four k s N (by omega) (by omega) (by omega) (by omega)
  have first : ∀ t k, 1 ≤ t → d + 1 = t * (2 * k + 1) → 4 ≤ k →
      ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧ ¬ ∃ p, G.Internal d s p := by
    intro t k ht e hk
    have e' : d + 1 = 2 * (t * k) + t := by rw [e, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    have : 4 * t ≤ t * k := by rw [Nat.mul_comm t k]; exact Nat.mul_le_mul_right t hk
    exact no_internal_partition t k s d N ht (by omega) e hsd (by omega)
  by_cases c : (d + 1) % 8 = 4
  · obtain ⟨k, hk⟩ : ∃ k, d + 1 = 4 * (2 * k + 1) := ⟨d / 8, by omega⟩
    have : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> omega
    exact first 4 k (by omega) hk (by omega)
  by_cases e16 : (d + 1) % 16 = 8
  · obtain ⟨k, hk⟩ : ∃ k, d + 1 = 8 * (2 * k + 1) := ⟨d / 16, by omega⟩
    have : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> omega
    exact first 8 k (by omega) hk (by omega)
  · obtain ⟨k, hk⟩ : ∃ k, d + 1 = 16 * (2 * k + 1) := ⟨d / 32, by omega⟩
    have : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> omega
    exact first 16 k (by omega) hk (by omega)

end BanLinial
