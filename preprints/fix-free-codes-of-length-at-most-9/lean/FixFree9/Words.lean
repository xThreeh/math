import FixFree9.Sound
import FixFree9.Basic

/-! From numbers to lists of bits. -/

namespace FixFree9

/-- The last `l` binary digits of `v`. -/
def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | l + 1, v => bits l (v / 2) ++ [v.testBit 0]

@[simp] theorem length_bits (l v : ℕ) : (bits l v).length = l := by
  induction l generalizing v with
  | zero => rfl
  | succ l ih => simp [bits, ih]

theorem bits_inj {l : ℕ} : ∀ {u v : ℕ}, bits l u = bits l v → u % 2 ^ l = v % 2 ^ l := by
  induction l with
  | zero => intro u v _; simp [Nat.mod_one]
  | succ l ih =>
    intro u v h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have h1 := ih h1
    have h2 : u % 2 = v % 2 := by
      simp only [Nat.testBit_zero, List.cons.injEq, and_true, decide_eq_decide] at h2
      omega
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, h1, h2]

theorem bits_prefix (l d : ℕ) : ∀ v, bits l (v / 2 ^ d) <+: bits (l + d) v := by
  induction d with
  | zero => intro v; simp
  | succ d ih =>
    intro v
    have := ih (v / 2)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at this
    exact this.trans (List.prefix_append _ _)

theorem bits_suffix (l d : ℕ) : ∀ v, bits l v <:+ bits (l + d) v := by
  induction l with
  | zero => intro v; exact List.nil_suffix
  | succ l ih =>
    intro v
    obtain ⟨t, ht⟩ := ih (v / 2)
    refine ⟨t, ?_⟩
    rw [show l + 1 + d = l + d + 1 by omega]
    simp only [bits, ← List.append_assoc, ht]

/-- The word that the number `v` stands for. -/
def word (v : ℕ) : List Bool := bits v.log2 v

theorem conf_of_prefix {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (h : word u <+: word v) : Conf u v := by
  have hl : u.log2 ≤ v.log2 := by simpa [word] using h.length_le
  have a1 := Nat.log2_self_le hu
  have a2 : u < 2 ^ (u.log2 + 1) := Nat.lt_log2_self
  have b1 := Nat.log2_self_le hv
  have b2 : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self
  refine ⟨u.log2, v.log2, hl, a1, a2, b1, b2, .inl ?_⟩
  have p := bits_prefix u.log2 (v.log2 - u.log2) v
  rw [Nat.add_sub_cancel' hl] at p
  have e := bits_inj ((List.prefix_of_prefix_length_le h p (by simp [word])).eq_of_length (by simp [word]))
  have c1 : 2 ^ u.log2 ≤ v / 2 ^ (v.log2 - u.log2) := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, Nat.add_sub_cancel' hl]; exact b1
  have c2 : v / 2 ^ (v.log2 - u.log2) < 2 ^ (u.log2 + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show u.log2 + 1 + (v.log2 - u.log2) = v.log2 + 1 by omega]
    exact b2
  have m : ∀ x, 2 ^ u.log2 ≤ x → x < 2 ^ (u.log2 + 1) → x % 2 ^ u.log2 = x - 2 ^ u.log2 := fun x p q => by
    rw [Nat.mod_eq_sub_mod p, Nat.mod_eq_of_lt]; rw [pow_succ] at q; omega
  rw [m _ a1 a2, m _ c1 c2] at e
  omega

theorem conf_of_suffix {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (h : word u <:+ word v) : Conf u v := by
  have hl : u.log2 ≤ v.log2 := by simpa [word] using h.length_le
  have a1 := Nat.log2_self_le hu
  have a2 : u < 2 ^ (u.log2 + 1) := Nat.lt_log2_self
  refine ⟨u.log2, v.log2, hl, a1, a2, Nat.log2_self_le hv, Nat.lt_log2_self, .inr ?_⟩
  have p := bits_suffix u.log2 (v.log2 - u.log2) v
  rw [Nat.add_sub_cancel' hl] at p
  have e := bits_inj ((List.suffix_of_suffix_length_le h p (by simp [word])).eq_of_length (by simp [word]))
  rw [← e, Nat.mod_eq_sub_mod a1, Nat.mod_eq_of_lt]
  rw [pow_succ] at a2; omega

theorem Good.code {ns : List ℕ} (h : Good ns) :
    ∃ C : List (List Bool), FixFree.IsFixFree C ∧ C.map List.length = lens ns := by
  obtain ⟨C, h2, hd, hf, hh⟩ := h
  have ne : ∀ v ∈ C, v ≠ 0 := fun v hv => by have := h2 v hv; omega
  refine ⟨C.map word, ⟨List.Nodup.map_on (fun u hu v hv e => ?_) hd, ?_⟩, ?_⟩
  · exact hf u hu v hv (conf_of_prefix (ne u hu) (ne v hv) (e ▸ List.prefix_rfl))
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
    exact ⟨fun p => hab (congrArg word (hf u hu v hv (conf_of_prefix (ne u hu) (ne v hv) p))),
      fun p => hab (congrArg word (hf u hu v hv (conf_of_suffix (ne u hu) (ne v hv) p)))⟩
  · rw [← hh, List.map_map]
    exact List.map_congr_left fun v _ => by simp [word]

theorem exists_perm_map {α β : Type*} (f : α → β) : ∀ (ls : List β) (C : List α), (C.map f).Perm ls →
    ∃ C' : List α, C'.Perm C ∧ C'.map f = ls
  | [], C, h => ⟨[], by have := h.eq_nil; simp at this; simp [this], rfl⟩
  | a :: ls, C, h => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (h.mem_iff.2 List.mem_cons_self)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hc
    have p : (s ++ c :: t).Perm (c :: (s ++ t)) := List.perm_middle
    obtain ⟨C', q, e⟩ := exists_perm_map f ls (s ++ t) (((p.map f).symm.trans h).cons_inv)
    exact ⟨c :: C', (q.cons c).trans p.symm, by simp [e]⟩

theorem fixFree_perm {C C' : List (List Bool)} (p : C'.Perm C) (h : FixFree.IsFixFree C) :
    FixFree.IsFixFree C' :=
  ⟨p.nodup_iff.2 h.1, fun u hu v hv => h.2 u (p.mem_iff.1 hu) v (p.mem_iff.1 hv)⟩

/-- If every count of words of lengths 1 to 9 with Kraft sum 3/4 has a code, so has every list of lengths. -/
theorem code_of_good (H : ∀ n1 n2 n3 n4 n5 n6 n7 n8 n9 : ℕ,
      256 * n1 + 128 * n2 + 64 * n3 + 32 * n4 + 16 * n5 + 8 * n6 + 4 * n7 + 2 * n8 + n9 = 384 →
        Good [n9, n8, n7, n6, n5, n4, n3, n2, n1])
    (ls : List ℕ) (hb : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ 9) (hk : FixFree.kraftNum 9 ls ≤ 3 * 2 ^ (9 - 2)) :
    ∃ C : List (List Bool), FixFree.IsFixFree C ∧ C.map List.length = ls := by
  refine FixFree.fixFree_of_exact_threeQuarters 9 (by norm_num) (fun ls hb hk => ?_) ls hb hk
  have p : (lens [ls.count 9, ls.count 8, ls.count 7, ls.count 6, ls.count 5, ls.count 4, ls.count 3,
      ls.count 2, ls.count 1]).Perm ls := by
    refine List.perm_iff_count.2 fun a => ?_
    by_cases ha : a ∈ ls
    · obtain ⟨h1, h9⟩ := hb a ha
      interval_cases a <;> simp [lens, List.count_replicate]
    · rw [List.count_eq_zero.2 ha, List.count_eq_zero]
      intro h
      simp only [lens, List.length_cons, List.length_nil, List.mem_append, List.mem_replicate, List.not_mem_nil,
        or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h <;>
        exact h.1 (List.count_eq_zero.2 (by obtain ⟨_, e⟩ := h; subst e; exact ha))
  have hs : FixFree.kraftNum 9 ls = _ := ((p.map fun l => 2 ^ (9 - l)).sum_eq).symm
  rw [hk] at hs
  simp only [lens, List.length_cons, List.length_nil, List.map_append, List.map_replicate, List.sum_append,
    List.sum_replicate, List.map_nil, List.sum_nil, smul_eq_mul] at hs
  norm_num at hs
  obtain ⟨C, hC, hl⟩ := (H (ls.count 1) (ls.count 2) (ls.count 3) (ls.count 4) (ls.count 5) (ls.count 6)
    (ls.count 7) (ls.count 8) (ls.count 9) (by omega)).code
  obtain ⟨C', q, e⟩ := exists_perm_map List.length ls C (hl ▸ p)
  exact ⟨C', fixFree_perm q hC, e⟩

end FixFree9
