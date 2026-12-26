import FixFree9.Starts
import FixFree9.Words

/-! The 3/4 conjecture for binary fix-free codes with words of length at most 9. -/

namespace FixFree9

set_option maxRecDepth 100000 in
theorem starts_length : ∀ s ∈ starts, s.length = 5 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every choice of the counts of lengths 1 to 5 is one of the starts. -/
theorem starts_cover_bool : ((List.range 2).all fun n1 => (List.range 4).all fun n2 => (List.range 7).all fun n3 =>
    (List.range 13).all fun n4 => (List.range 25).all fun n5 =>
      Nat.blt 384 (256 * n1 + 128 * n2 + 64 * n3 + 32 * n4 + 16 * n5) ||
        (starts.map counts).any fun p => p == [n5, n4, n3, n2, n1]) = true := by decide +kernel

theorem starts_cover (n1 n2 n3 n4 n5 : ℕ) (h : 256 * n1 + 128 * n2 + 64 * n3 + 32 * n4 + 16 * n5 ≤ 384) :
    [n5, n4, n3, n2, n1] ∈ starts.map counts := by
  have a := List.all_eq_true.1 starts_cover_bool n1 (List.mem_range.2 (by omega))
  have a := List.all_eq_true.1 a n2 (List.mem_range.2 (by omega))
  have a := List.all_eq_true.1 a n3 (List.mem_range.2 (by omega))
  have a := List.all_eq_true.1 a n4 (List.mem_range.2 (by omega))
  have a := List.all_eq_true.1 a n5 (List.mem_range.2 (by omega))
  rcases Bool.or_eq_true_iff.1 a with a | a
  · have := Nat.le_of_ble_eq_true a
    omega
  · obtain ⟨p, hp, e⟩ := List.any_eq_true.1 a
    exact eq_of_beq e ▸ hp

theorem good_of_exception {ns : List ℕ} (h : ns ∈ E) : Good ns := by
  rw [← codesE_profiles] at h
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 h
  exact chkCode_sound (List.all_eq_true.1 codesE_ok P hP)

theorem weight_counts {P : List (List ℕ)} {n1 n2 n3 n4 n5 : ℕ} (h : counts P = [n5, n4, n3, n2, n1]) :
    weight 1 P = 256 * n1 + 128 * n2 + 64 * n3 + 32 * n4 + 16 * n5 := by
  have h : P.map List.length = [n1, n2, n3, n4, n5] := by
    have := congrArg List.reverse h; simpa [counts] using this
  match P, h with
  | [a, b, c, d, e], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    simp only [weight, h]
    norm_num
    omega

theorem good_all (n1 n2 n3 n4 n5 n6 n7 n8 n9 : ℕ)
    (h : 256 * n1 + 128 * n2 + 64 * n3 + 32 * n4 + 16 * n5 + 8 * n6 + 4 * n7 + 2 * n8 + n9 = 384) :
    Good [n9, n8, n7, n6, n5, n4, n3, n2, n1] := by
  obtain ⟨P, hP, e⟩ := List.mem_map.1 (starts_cover n1 n2 n3 n4 n5 (by omega))
  obtain ⟨d, hd⟩ := starts_ok P hP
  have := chkStart_sound (starts_length P hP) hd n6 n7 n8 n9 (by rw [weight_counts e]; omega)
  rw [e] at this
  exact this.elim id good_of_exception

theorem kraft_eq (ls : List ℕ) (h : ∀ l ∈ ls, l ≤ 9) :
    (FixFree.kraftNum 9 ls : ℚ) = 512 * (ls.map fun l => (1 / 2 : ℚ) ^ l).sum := by
  induction ls with
  | nil => simp [FixFree.kraftNum]
  | cons a ls ih =>
    have ha : a ≤ 9 := h a List.mem_cons_self
    have ih := ih fun l hl => h l (List.mem_cons_of_mem a hl)
    simp only [FixFree.kraftNum, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih, mul_add]
    congr 1
    interval_cases a <;> norm_num

/-- **The 3/4 conjecture for maximum length 9.** Every list of lengths between 1 and 9 with Kraft sum at most 3/4
is the list of the lengths of a binary fix-free code. -/
theorem threeQuarters_nine (ls : List ℕ) (hb : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ 9)
    (hk : (ls.map fun l => (1 / 2 : ℚ) ^ l).sum ≤ 3 / 4) :
    ∃ C : List (List Bool), FixFree.IsFixFree C ∧ C.map List.length = ls := by
  refine code_of_good good_all ls hb ?_
  have e := kraft_eq ls fun l hl => (hb l hl).2
  have : (FixFree.kraftNum 9 ls : ℚ) ≤ 384 := by rw [e]; linarith
  exact_mod_cast this

end FixFree9
