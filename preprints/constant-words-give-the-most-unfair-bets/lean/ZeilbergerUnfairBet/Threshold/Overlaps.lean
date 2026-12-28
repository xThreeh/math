/-!
# Short overlaps of two long words

`Shift l u v s` says that `s` is in `Θ(u, v)`: the last `l - s` letters of `u` are the first `l - s` letters of `v`.
Only the values of the words below `l` matter. The theorems give the shape of all the shifts that are at most `l / 6`.
-/

namespace LittThreshold

variable {α : Type}

/-- `s` is a shift of overlap of `u` with `v`, both of length `l`. -/
def Shift (l : Nat) (u v : Nat → α) (s : Nat) : Prop := ∀ i, i + s < l → u (i + s) = v i

/-- `p` is the smallest positive period of `u`. -/
def MinPeriod (l : Nat) (u : Nat → α) (p : Nat) : Prop :=
  0 < p ∧ Shift l u u p ∧ ∀ s, 0 < s → Shift l u u s → p ≤ s

theorem shift_mul {l : Nat} {u : Nat → α} {p : Nat} (h : Shift l u u p) (k : Nat) : Shift l u u (p * k) := by
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    rw [Nat.mul_succ] at hi ⊢
    have h1 := h (i + p * k) (by omega)
    have h2 := ih i (by omega)
    rw [← Nat.add_assoc, h1, h2]

theorem shift_sub {l : Nat} {u : Nat → α} {p s : Nat} (hp : Shift l u u p) (hs : Shift l u u s) (hps : p ≤ s)
    (hl : p + s ≤ l) : Shift l u u (s - p) := by
  intro i hi
  by_cases h : i + s < l
  · have h1 := hs i h
    have h2 := hp (i + (s - p)) (by omega)
    rw [show i + (s - p) + p = i + s by omega] at h2
    rw [← h2, h1]
  · have h1 := hs (i - p) (by omega)
    have h2 := hp (i - p) (by omega)
    rw [show i - p + s = i + (s - p) by omega] at h1
    rw [show i - p + p = i by omega] at h2
    rw [h1, h2]

/-- The theorem of Fine and Wilf, in the form used here. -/
theorem shift_mod {l : Nat} {u : Nat → α} {p s : Nat} (hp : Shift l u u p) (hs : Shift l u u s)
    (hl : p + s ≤ l) : Shift l u u (s % p) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : p ≤ s ∧ 0 < p
    · have := ih (s - p) (by omega) (shift_sub hp hs h.1 hl) (by omega)
      rwa [Nat.mod_eq_sub_mod h.1]
    · by_cases h0 : p = 0
      · subst h0; simpa using hs
      · rwa [Nat.mod_eq_of_lt (by omega)]

/-- (a) The short periods are the multiples of the smallest one. -/
theorem short_periods {l : Nat} {u : Nat → α} {p s : Nat} (hp : MinPeriod l u p) (hl : p + s ≤ l) :
    Shift l u u s ↔ p ∣ s := by
  constructor
  · intro hs
    have h := shift_mod hp.2.1 hs hl
    by_cases h0 : s % p = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · have := hp.2.2 _ (by omega) h
      have := Nat.mod_lt s hp.1
      omega
  · rintro ⟨k, rfl⟩
    exact shift_mul hp.2.1 k

theorem shift_trans {l : Nat} {u v w : Nat → α} {s t : Nat} (h : Shift l u v s) (h' : Shift l v w t) :
    Shift l u w (s + t) := by
  intro i hi
  have h1 := h (i + t) (by omega)
  have h2 := h' i (by omega)
  rw [show i + (s + t) = i + t + s by omega, h1, h2]

/-- (b) If `u` overlaps `v` at `s` and `v` overlaps `u` at `t`, both short, the two words have the same smallest period
`p`, which divides `s + t`, and the short shifts from `u` to `v` are the ones congruent to `s` modulo `p`. -/
theorem both_overlap {l : Nat} {u v : Nat → α} {s t p : Nat} (hs : Shift l u v s) (ht : Shift l v u t)
    (hp : MinPeriod l u p) (hst : 0 < s + t) (hl : 3 * (s + t) ≤ l) :
    p ∣ s + t ∧ Shift l v v p ∧ ∀ s', s' + t + p ≤ l → (Shift l u v s' ↔ p ∣ s' + t) := by
  have huu : Shift l u u (s + t) := shift_trans hs ht
  have hle : p ≤ s + t := hp.2.2 _ hst huu
  have hd : p ∣ s + t := (short_periods hp (by omega)).1 huu
  have hv : Shift l v v (s + t) := by have := shift_trans ht hs; rwa [Nat.add_comm] at this
  have hvp : Shift l v v p := by
    intro i hi
    -- both letters are read in `u`, after moving `i` below `l - s - p` with the period `s + t` of `v`
    have key : ∀ j, j + p + s < l → v (j + p) = v j := by
      intro j hj
      have h1 := hs (j + p) (by omega)
      have h2 := hs j (by omega)
      have h3 := hp.2.1 (j + s) (by omega)
      rw [← h1, ← h2, ← h3]
      congr 1; omega
    by_cases h : i + p + s < l
    · exact key i h
    · have h1 := hv (i + p - (s + t)) (by omega)
      have h2 := hv (i - (s + t)) (by omega)
      have h3 := key (i - (s + t)) (by omega)
      rw [show i + p - (s + t) + (s + t) = i + p by omega] at h1
      rw [show i - (s + t) + (s + t) = i by omega] at h2
      rw [show i - (s + t) + p = i + p - (s + t) by omega] at h3
      rw [h1, h2, h3]
  refine ⟨hd, hvp, fun s' hs' => ⟨fun h => (short_periods hp (by omega)).1 (shift_trans h ht), fun hdv => ?_⟩⟩
  intro i hi
  -- `s'` and `s` differ by a multiple of `p`
  have hu : ∀ a b, a ≤ b → b < l → p ∣ b - a → u b = u a := by
    rintro a b hab hb ⟨k, hk⟩
    have := shift_mul hp.2.1 k a (by omega)
    rwa [show a + p * k = b by omega] at this
  have hvv : ∀ a b, a ≤ b → b < l → p ∣ b - a → v b = v a := by
    rintro a b hab hb ⟨k, hk⟩
    have := shift_mul hvp k a (by omega)
    rwa [show a + p * k = b by omega] at this
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hdv
  by_cases h : i + s < l
  · rw [← hs i h]
    rcases Nat.le_total s s' with h' | h'
    · exact hu _ _ (by omega) hi ⟨b - a, by rw [Nat.mul_sub]; omega⟩
    · exact (hu _ _ (by omega) h ⟨a - b, by rw [Nat.mul_sub]; omega⟩).symm
  · -- move `i` down by `s + t`, a multiple of `p`
    have h1 := hs (i - (s + t)) (by omega)
    rw [hvv (i - (s + t)) i (by omega) (by omega) ⟨a, by omega⟩, ← h1]
    exact hu _ _ (by omega) hi ⟨b, by omega⟩

/-- (c) If `v` has the smallest period `b` and `u` overlaps `v` at `s`, then `u` overlaps `v` at every `s + b k`, and
every short overlap after `s` is one of these. -/
theorem one_overlap {l : Nat} {u v : Nat → α} {s b : Nat} (hs : Shift l u v s) (hb : MinPeriod l v b) :
    (∀ k, Shift l u v (s + b * k)) ∧
    ∀ s', s ≤ s' → Shift l u v s' → s' + 2 * b ≤ l → 2 * s' + b ≤ l → b ∣ s' - s := by
  refine ⟨fun k => shift_trans hs (shift_mul hb.2.1 k), fun s' hss h' hl hl' => ?_⟩
  have hd : Shift (l - s) v v (s' - s) := by
    intro i hi
    have h1 := h' i (by omega)
    have h2 := hs (i + (s' - s)) (by omega)
    rw [← h1, ← h2]
    congr 1; omega
  have hbs : Shift (l - s) v v b := fun i hi => hb.2.1 i (by omega)
  have hm := shift_mod hbs hd (by omega)
  -- a period of the first `l - s` letters smaller than `b` is a period of the whole word
  by_cases h0 : (s' - s) % b = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · have hlt := Nat.mod_lt (s' - s) hb.1
    have : Shift l v v ((s' - s) % b) := by
      intro i hi
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases h : i + (s' - s) % b < l - s
        · exact hm i h
        · have h1 := ih (i - b) (by have := hb.1; omega) (by omega)
          have h2 := hb.2.1 (i - b) (by omega)
          have h3 := hb.2.1 (i - b + (s' - s) % b) (by omega)
          rw [show i - b + b = i by omega] at h2
          rw [show i - b + (s' - s) % b + b = i + (s' - s) % b by omega] at h3
          rw [h3, h2, h1]
    have := hb.2.2 _ (by omega) this
    omega

end LittThreshold

#print axioms LittThreshold.short_periods
#print axioms LittThreshold.both_overlap
#print axioms LittThreshold.one_overlap
