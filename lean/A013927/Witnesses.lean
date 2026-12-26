import A013927.Basic
import A013927.LowerBound

namespace A013927

theorem applyMoves_append (s s1 s2 : List (Nat × Nat)) (m1 m2 : List Move)
    (h1 : applyMoves s m1 = some s1) (h2 : applyMoves s1 m2 = some s2) :
    applyMoves s (m1 ++ m2) = some s2 := by
  induction m1 generalizing s with
  | nil =>
    simp [applyMoves] at h1
    subst h1; exact h2
  | cons m ms ih =>
    simp only [List.cons_append, applyMoves] at h1 ⊢
    cases hm : stepMove s m with
    | none => simp [hm] at h1
    | some s' =>
      simp [hm] at h1
      exact ih s' h1

/-! ### Explicit optimal witness for n = 24, a(24) = 376 (61 waves) -/
private def state24_0 : List (Nat × Nat) := [(24, 24), (23, 23), (22, 22), (21, 21), (20, 20), (19, 19), (18, 18), (17, 17), (16, 16), (15, 15), (14, 14), (13, 13), (12, 12), (11, 11), (10, 10), (9, 9), (8, 8), (7, 7), (6, 6), (5, 5), (4, 4), (3, 3), (2, 2), (1, 1)]
private theorem init24_eq : initState 24 = state24_0 := by decide
private def state24_1 : List (Nat × Nat) := [(23, 24), (22, 23), (21, 22), (20, 21), (19, 20), (18, 19), (17, 18), (16, 17), (24, 16), (15, 15), (14, 14), (13, 13), (12, 12), (11, 11), (10, 10), (9, 9), (8, 8), (7, 7), (6, 6), (5, 5), (4, 4), (3, 3), (2, 2), (1, 1)]
private def chunk24_0 : List Move := [{ boundary := 0, leftSecond := false, rightSecond := false }, { boundary := 1, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }]
private theorem len24_0 : chunk24_0.length = 8 := by decide
private theorem step24_0 : applyMoves state24_0 chunk24_0 = some state24_1 := by decide
private def state24_2 : List (Nat × Nat) := [(23, 24), (22, 23), (21, 22), (20, 21), (19, 20), (18, 19), (17, 18), (16, 17), (15, 16), (14, 15), (13, 14), (12, 13), (11, 12), (10, 11), (9, 10), (8, 9), (24, 8), (7, 7), (6, 6), (5, 5), (4, 4), (3, 3), (2, 2), (1, 1)]
private def chunk24_1 : List Move := [{ boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }]
private theorem len24_1 : chunk24_1.length = 8 := by decide
private theorem step24_1 : applyMoves state24_1 chunk24_1 = some state24_2 := by decide
private def state24_3 : List (Nat × Nat) := [(22, 23), (24, 23), (21, 22), (20, 21), (19, 20), (18, 19), (17, 18), (16, 17), (15, 16), (14, 15), (13, 14), (12, 13), (11, 12), (10, 11), (9, 10), (8, 9), (7, 8), (6, 7), (5, 6), (4, 5), (3, 4), (2, 3), (1, 2), (24, 1)]
private def chunk24_2 : List Move := [{ boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 21, leftSecond := false, rightSecond := false }, { boundary := 22, leftSecond := false, rightSecond := false }, { boundary := 0, leftSecond := true, rightSecond := false }]
private theorem len24_2 : chunk24_2.length = 8 := by decide
private theorem step24_2 : applyMoves state24_2 chunk24_2 = some state24_3 := by decide
private def state24_4 : List (Nat × Nat) := [(22, 23), (21, 23), (20, 22), (19, 21), (18, 20), (17, 19), (16, 18), (15, 17), (14, 16), (24, 15), (13, 14), (12, 13), (11, 12), (10, 11), (9, 10), (8, 9), (7, 8), (6, 7), (5, 6), (4, 5), (3, 4), (2, 3), (1, 2), (24, 1)]
private def chunk24_3 : List Move := [{ boundary := 1, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }]
private theorem len24_3 : chunk24_3.length = 8 := by decide
private theorem step24_3 : applyMoves state24_3 chunk24_3 = some state24_4 := by decide
private def state24_5 : List (Nat × Nat) := [(22, 23), (21, 23), (20, 22), (19, 21), (18, 20), (17, 19), (16, 18), (15, 17), (14, 16), (13, 15), (12, 14), (11, 13), (10, 12), (9, 11), (8, 10), (7, 9), (6, 8), (24, 7), (5, 6), (4, 5), (3, 4), (2, 3), (1, 2), (24, 1)]
private def chunk24_4 : List Move := [{ boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }]
private theorem len24_4 : chunk24_4.length = 8 := by decide
private theorem step24_4 : applyMoves state24_4 chunk24_4 = some state24_5 := by decide
private def state24_6 : List (Nat × Nat) := [(22, 23), (21, 23), (20, 22), (19, 21), (18, 20), (17, 19), (16, 18), (15, 17), (14, 16), (13, 15), (12, 14), (11, 13), (10, 12), (9, 11), (8, 10), (7, 9), (6, 8), (5, 7), (4, 6), (1, 3), (5, 2), (4, 3), (1, 2), (24, 24)]
private def chunk24_5 : List Move := [{ boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 21, leftSecond := false, rightSecond := false }, { boundary := 22, leftSecond := false, rightSecond := true }, { boundary := 20, leftSecond := true, rightSecond := false }, { boundary := 19, leftSecond := true, rightSecond := false }]
private theorem len24_5 : chunk24_5.length = 8 := by decide
private theorem step24_5 : applyMoves state24_5 chunk24_5 = some state24_6 := by decide
private def state24_7 : List (Nat × Nat) := [(22, 23), (21, 23), (20, 22), (19, 21), (18, 20), (17, 19), (16, 18), (15, 17), (14, 16), (13, 15), (12, 14), (1, 11), (13, 10), (12, 9), (11, 8), (10, 7), (9, 6), (8, 5), (7, 4), (6, 3), (5, 2), (4, 3), (1, 2), (24, 24)]
private def chunk24_6 : List Move := [{ boundary := 18, leftSecond := true, rightSecond := false }, { boundary := 17, leftSecond := true, rightSecond := false }, { boundary := 16, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := true, rightSecond := false }, { boundary := 13, leftSecond := true, rightSecond := false }, { boundary := 12, leftSecond := true, rightSecond := false }, { boundary := 11, leftSecond := true, rightSecond := false }]
private theorem len24_6 : chunk24_6.length = 8 := by decide
private theorem step24_6 : applyMoves state24_6 chunk24_6 = some state24_7 := by decide
private def state24_8 : List (Nat × Nat) := [(22, 23), (21, 23), (20, 22), (1, 19), (21, 18), (20, 17), (19, 16), (18, 15), (17, 14), (16, 13), (15, 12), (14, 11), (13, 10), (12, 9), (11, 8), (10, 7), (9, 6), (8, 5), (7, 4), (6, 3), (5, 2), (4, 3), (1, 2), (24, 24)]
private def chunk24_7 : List Move := [{ boundary := 10, leftSecond := true, rightSecond := false }, { boundary := 9, leftSecond := true, rightSecond := false }, { boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := true, rightSecond := false }, { boundary := 5, leftSecond := true, rightSecond := false }, { boundary := 4, leftSecond := true, rightSecond := false }, { boundary := 3, leftSecond := true, rightSecond := false }]
private theorem len24_7 : chunk24_7.length = 8 := by decide
private theorem step24_7 : applyMoves state24_7 chunk24_7 = some state24_8 := by decide
private def state24_9 : List (Nat × Nat) := [(1, 22), (23, 21), (23, 20), (22, 19), (21, 18), (20, 17), (19, 16), (18, 15), (17, 14), (16, 13), (15, 12), (14, 11), (13, 10), (12, 9), (11, 8), (10, 7), (9, 6), (1, 5), (8, 4), (7, 3), (6, 2), (5, 3), (4, 2), (24, 24)]
private def chunk24_8 : List Move := [{ boundary := 2, leftSecond := true, rightSecond := false }, { boundary := 1, leftSecond := true, rightSecond := false }, { boundary := 0, leftSecond := true, rightSecond := false }, { boundary := 21, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }]
private theorem len24_8 : chunk24_8.length = 8 := by decide
private theorem step24_8 : applyMoves state24_8 chunk24_8 = some state24_9 := by decide
private def state24_10 : List (Nat × Nat) := [(1, 22), (23, 21), (23, 20), (22, 19), (21, 18), (20, 17), (19, 16), (18, 15), (17, 14), (1, 13), (16, 12), (15, 11), (14, 10), (13, 9), (12, 8), (11, 7), (10, 6), (9, 5), (8, 4), (7, 3), (6, 2), (5, 3), (4, 2), (24, 24)]
private def chunk24_9 : List Move := [{ boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }]
private theorem len24_9 : chunk24_9.length = 8 := by decide
private theorem step24_9 : applyMoves state24_9 chunk24_9 = some state24_10 := by decide
private def state24_11 : List (Nat × Nat) := [(1, 22), (1, 21), (23, 20), (23, 19), (22, 18), (21, 17), (20, 16), (19, 15), (18, 14), (17, 13), (16, 12), (15, 11), (14, 10), (13, 9), (12, 8), (11, 7), (10, 6), (9, 5), (8, 4), (7, 3), (6, 2), (5, 3), (4, 2), (24, 24)]
private def chunk24_10 : List Move := [{ boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := false }, { boundary := 1, leftSecond := false, rightSecond := false }]
private theorem len24_10 : chunk24_10.length = 8 := by decide
private theorem step24_10 : applyMoves state24_10 chunk24_10 = some state24_11 := by decide
private def state24_12 : List (Nat × Nat) := [(1, 1), (22, 21), (23, 20), (23, 19), (22, 18), (21, 17), (20, 16), (19, 15), (18, 14), (17, 13), (16, 12), (15, 11), (14, 10), (2, 9), (13, 8), (12, 7), (11, 6), (10, 5), (9, 4), (8, 3), (7, 6), (5, 3), (4, 2), (24, 24)]
private def chunk24_11 : List Move := [{ boundary := 0, leftSecond := true, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }]
private theorem len24_11 : chunk24_11.length = 8 := by decide
private theorem step24_11 : applyMoves state24_11 chunk24_11 = some state24_12 := by decide
private def state24_13 : List (Nat × Nat) := [(1, 1), (22, 21), (23, 20), (23, 19), (22, 18), (2, 17), (21, 16), (20, 15), (19, 14), (18, 13), (17, 12), (16, 11), (15, 10), (14, 9), (13, 8), (12, 7), (11, 6), (10, 5), (9, 4), (8, 3), (7, 6), (5, 3), (4, 2), (24, 24)]
private def chunk24_12 : List Move := [{ boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }]
private theorem len24_12 : chunk24_12.length = 8 := by decide
private theorem step24_12 : applyMoves state24_12 chunk24_12 = some state24_13 := by decide
private def state24_14 : List (Nat × Nat) := [(1, 1), (2, 21), (22, 20), (23, 19), (17, 18), (16, 22), (15, 21), (14, 20), (23, 19), (18, 13), (17, 12), (16, 11), (15, 10), (14, 9), (13, 8), (12, 7), (11, 6), (10, 5), (9, 4), (8, 3), (7, 6), (5, 3), (4, 2), (24, 24)]
private def chunk24_13 : List Move := [{ boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := false }, { boundary := 1, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := true }, { boundary := 5, leftSecond := false, rightSecond := true }, { boundary := 6, leftSecond := false, rightSecond := true }, { boundary := 7, leftSecond := false, rightSecond := true }]
private theorem len24_13 : chunk24_13.length = 8 := by decide
private theorem step24_13 : applyMoves state24_13 chunk24_13 = some state24_14 := by decide
private def state24_15 : List (Nat × Nat) := [(1, 1), (2, 21), (22, 20), (23, 19), (17, 18), (16, 22), (15, 21), (14, 20), (13, 19), (12, 18), (11, 17), (10, 16), (9, 15), (8, 14), (7, 13), (6, 12), (23, 11), (10, 5), (9, 4), (8, 3), (7, 6), (5, 3), (4, 2), (24, 24)]
private def chunk24_14 : List Move := [{ boundary := 8, leftSecond := false, rightSecond := true }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := true }, { boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := false, rightSecond := true }, { boundary := 13, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := false, rightSecond := true }, { boundary := 15, leftSecond := false, rightSecond := true }]
private theorem len24_14 : chunk24_14.length = 8 := by decide
private theorem step24_14 : applyMoves state24_14 chunk24_14 = some state24_15 := by decide
private def state24_16 : List (Nat × Nat) := [(1, 1), (2, 21), (22, 20), (17, 19), (16, 18), (23, 22), (15, 21), (14, 20), (13, 19), (12, 18), (11, 17), (10, 16), (9, 15), (8, 14), (7, 13), (6, 12), (5, 11), (4, 10), (3, 9), (6, 8), (3, 7), (2, 5), (23, 4), (24, 24)]
private def chunk24_15 : List Move := [{ boundary := 16, leftSecond := false, rightSecond := true }, { boundary := 17, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := true }, { boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 21, leftSecond := false, rightSecond := true }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }]
private theorem len24_15 : chunk24_15.length = 8 := by decide
private theorem step24_15 : applyMoves state24_15 chunk24_15 = some state24_16 := by decide
private def state24_17 : List (Nat × Nat) := [(1, 1), (2, 21), (22, 20), (17, 19), (16, 18), (15, 22), (14, 21), (13, 20), (12, 19), (11, 18), (10, 17), (9, 16), (8, 15), (23, 14), (7, 13), (6, 12), (5, 11), (4, 10), (3, 9), (6, 8), (3, 7), (2, 5), (23, 4), (24, 24)]
private def chunk24_16 : List Move := [{ boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }]
private theorem len24_16 : chunk24_16.length = 8 := by decide
private theorem step24_16 : applyMoves state24_16 chunk24_16 = some state24_17 := by decide
private def state24_18 : List (Nat × Nat) := [(1, 1), (2, 21), (22, 20), (17, 19), (16, 18), (15, 22), (14, 21), (13, 20), (12, 19), (11, 18), (10, 17), (9, 16), (8, 15), (7, 14), (6, 13), (5, 12), (4, 11), (3, 10), (6, 9), (3, 8), (2, 7), (23, 5), (23, 4), (24, 24)]
private def chunk24_17 : List Move := [{ boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }]
private theorem len24_17 : chunk24_17.length = 8 := by decide
private theorem step24_17 : applyMoves state24_17 chunk24_17 = some state24_18 := by decide
private def state24_19 : List (Nat × Nat) := [(1, 1), (2, 21), (22, 20), (17, 19), (16, 18), (15, 22), (14, 21), (13, 20), (12, 19), (11, 18), (10, 17), (9, 16), (8, 15), (2, 7), (14, 6), (13, 5), (12, 4), (11, 3), (10, 6), (9, 3), (8, 7), (4, 5), (23, 23), (24, 24)]
private def chunk24_18 : List Move := [{ boundary := 21, leftSecond := false, rightSecond := true }, { boundary := 19, leftSecond := true, rightSecond := false }, { boundary := 18, leftSecond := true, rightSecond := false }, { boundary := 17, leftSecond := true, rightSecond := false }, { boundary := 16, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := true, rightSecond := false }, { boundary := 13, leftSecond := true, rightSecond := false }]
private theorem len24_18 : chunk24_18.length = 8 := by decide
private theorem step24_18 : applyMoves state24_18 chunk24_18 = some state24_19 := by decide
private def state24_20 : List (Nat × Nat) := [(1, 1), (2, 21), (22, 20), (17, 19), (16, 18), (2, 15), (22, 14), (21, 13), (20, 12), (19, 11), (18, 10), (17, 9), (16, 8), (15, 7), (14, 6), (13, 5), (12, 4), (11, 3), (10, 6), (9, 3), (8, 7), (4, 5), (23, 23), (24, 24)]
private def chunk24_19 : List Move := [{ boundary := 12, leftSecond := true, rightSecond := false }, { boundary := 11, leftSecond := true, rightSecond := false }, { boundary := 10, leftSecond := true, rightSecond := false }, { boundary := 9, leftSecond := true, rightSecond := false }, { boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := true, rightSecond := false }, { boundary := 5, leftSecond := true, rightSecond := false }]
private theorem len24_19 : chunk24_19.length = 8 := by decide
private theorem step24_19 : applyMoves state24_19 chunk24_19 = some state24_20 := by decide
private def state24_21 : List (Nat × Nat) := [(1, 1), (2, 2), (21, 20), (22, 17), (19, 16), (18, 15), (22, 14), (21, 13), (20, 12), (19, 11), (18, 10), (17, 9), (16, 8), (3, 7), (15, 6), (14, 5), (13, 4), (12, 11), (10, 6), (9, 3), (8, 7), (4, 5), (23, 23), (24, 24)]
private def chunk24_20 : List Move := [{ boundary := 4, leftSecond := true, rightSecond := false }, { boundary := 3, leftSecond := true, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := false }, { boundary := 1, leftSecond := true, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := true }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }]
private theorem len24_20 : chunk24_20.length = 8 := by decide
private theorem step24_20 : applyMoves state24_20 chunk24_20 = some state24_21 := by decide
private def state24_22 : List (Nat × Nat) := [(1, 1), (2, 2), (21, 20), (22, 17), (19, 16), (3, 15), (18, 14), (22, 13), (21, 12), (20, 11), (19, 10), (18, 9), (17, 8), (16, 7), (15, 6), (14, 5), (13, 4), (12, 11), (10, 6), (9, 3), (8, 7), (4, 5), (23, 23), (24, 24)]
private def chunk24_21 : List Move := [{ boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }]
private theorem len24_21 : chunk24_21.length = 8 := by decide
private theorem step24_21 : applyMoves state24_21 chunk24_21 = some state24_22 := by decide
private def state24_23 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 20), (21, 17), (22, 16), (19, 15), (18, 14), (22, 13), (21, 12), (20, 11), (19, 10), (18, 9), (17, 8), (16, 7), (3, 6), (15, 5), (14, 4), (13, 11), (12, 6), (10, 9), (8, 7), (4, 5), (23, 23), (24, 24)]
private def chunk24_22 : List Move := [{ boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := true }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }]
private theorem len24_22 : chunk24_22.length = 8 := by decide
private theorem step24_22 : applyMoves state24_22 chunk24_22 = some state24_23 := by decide
private def state24_24 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 20), (21, 17), (22, 16), (19, 15), (3, 14), (18, 13), (22, 12), (21, 11), (20, 10), (19, 9), (18, 8), (17, 7), (16, 6), (15, 5), (14, 4), (13, 11), (12, 6), (10, 9), (8, 7), (4, 5), (23, 23), (24, 24)]
private def chunk24_23 : List Move := [{ boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }]
private theorem len24_23 : chunk24_23.length = 8 := by decide
private theorem step24_23 : applyMoves state24_23 chunk24_23 = some state24_24 := by decide
private def state24_25 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (20, 17), (21, 16), (22, 15), (19, 14), (18, 13), (22, 12), (21, 11), (20, 10), (19, 9), (4, 8), (18, 7), (17, 6), (16, 5), (15, 14), (13, 11), (12, 6), (10, 9), (8, 7), (4, 5), (23, 23), (24, 24)]
private def chunk24_24 : List Move := [{ boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }]
private theorem len24_24 : chunk24_24.length = 8 := by decide
private theorem step24_24 : applyMoves state24_24 chunk24_24 = some state24_25 := by decide
private def state24_26 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (20, 17), (4, 16), (21, 15), (22, 14), (19, 13), (18, 12), (22, 11), (21, 10), (20, 9), (19, 8), (18, 7), (17, 6), (16, 5), (15, 14), (13, 11), (12, 6), (10, 9), (8, 7), (4, 5), (23, 23), (24, 24)]
private def chunk24_25 : List Move := [{ boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }]
private theorem len24_25 : chunk24_25.length = 8 := by decide
private theorem step24_25 : applyMoves state24_25 chunk24_25 = some state24_26 := by decide
private def state24_27 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 17), (20, 16), (21, 15), (22, 14), (19, 13), (18, 12), (22, 11), (21, 10), (20, 9), (19, 8), (18, 7), (4, 6), (17, 5), (16, 14), (15, 11), (13, 6), (12, 9), (10, 7), (8, 5), (23, 23), (24, 24)]
private def chunk24_26 : List Move := [{ boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }]
private theorem len24_26 : chunk24_26.length = 8 := by decide
private theorem step24_26 : applyMoves state24_26 chunk24_26 = some state24_27 := by decide
private def state24_28 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 17), (20, 16), (21, 15), (4, 14), (22, 13), (19, 12), (18, 11), (22, 10), (21, 9), (20, 8), (19, 7), (18, 6), (17, 5), (16, 14), (15, 11), (13, 6), (12, 9), (10, 7), (8, 5), (23, 23), (24, 24)]
private def chunk24_27 : List Move := [{ boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }]
private theorem len24_27 : chunk24_27.length = 8 := by decide
private theorem step24_27 : applyMoves state24_27 chunk24_27 = some state24_28 := by decide
private def state24_29 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (17, 16), (20, 15), (21, 14), (22, 13), (19, 12), (18, 11), (5, 10), (22, 9), (21, 8), (20, 7), (19, 6), (18, 17), (16, 14), (15, 11), (13, 6), (12, 9), (10, 7), (8, 5), (23, 23), (24, 24)]
private def chunk24_28 : List Move := [{ boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := true }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }]
private theorem len24_28 : chunk24_28.length = 8 := by decide
private theorem step24_28 : applyMoves state24_28 chunk24_28 = some state24_29 := by decide
private def state24_30 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 16), (17, 15), (20, 14), (21, 13), (22, 12), (19, 11), (18, 10), (22, 9), (21, 8), (20, 7), (19, 6), (18, 17), (16, 14), (15, 11), (13, 6), (5, 9), (12, 7), (10, 8), (23, 23), (24, 24)]
private def chunk24_29 : List Move := [{ boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 19, leftSecond := false, rightSecond := false }]
private theorem len24_29 : chunk24_29.length = 8 := by decide
private theorem step24_29 : applyMoves state24_29 chunk24_29 = some state24_30 := by decide
private def state24_31 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 16), (17, 15), (20, 14), (21, 13), (22, 12), (19, 11), (18, 10), (5, 9), (22, 8), (21, 7), (20, 6), (19, 17), (18, 14), (16, 11), (15, 6), (13, 9), (12, 7), (10, 8), (23, 23), (24, 24)]
private def chunk24_30 : List Move := [{ boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }]
private theorem len24_30 : chunk24_30.length = 8 := by decide
private theorem step24_30 : applyMoves state24_30 chunk24_30 = some state24_31 := by decide
private def state24_32 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (16, 15), (17, 14), (20, 13), (21, 12), (22, 11), (19, 10), (18, 9), (22, 8), (21, 7), (20, 6), (19, 17), (11, 14), (18, 16), (15, 6), (13, 9), (12, 7), (10, 8), (23, 23), (24, 24)]
private def chunk24_31 : List Move := [{ boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := true, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := true }]
private theorem len24_31 : chunk24_31.length = 8 := by decide
private theorem step24_31 : applyMoves state24_31 chunk24_31 = some state24_32 := by decide
private def state24_33 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (16, 15), (17, 14), (20, 13), (21, 12), (22, 11), (19, 10), (18, 9), (7, 8), (6, 21), (11, 20), (14, 17), (16, 19), (6, 18), (9, 15), (22, 13), (12, 7), (10, 8), (23, 23), (24, 24)]
private def chunk24_32 : List Move := [{ boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := true }, { boundary := 13, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := true }, { boundary := 16, leftSecond := false, rightSecond := true }, { boundary := 17, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := true }]
private theorem len24_32 : chunk24_32.length = 8 := by decide
private theorem step24_32 : applyMoves state24_32 chunk24_32 = some state24_33 := by decide
private def state24_34 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (16, 15), (7, 14), (17, 13), (20, 12), (21, 11), (22, 10), (19, 9), (18, 8), (6, 21), (11, 20), (14, 17), (16, 19), (6, 18), (9, 15), (7, 13), (8, 12), (22, 10), (23, 23), (24, 24)]
private def chunk24_33 : List Move := [{ boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }]
private theorem len24_33 : chunk24_33.length = 8 := by decide
private theorem step24_33 : applyMoves state24_33 chunk24_33 = some state24_34 := by decide
private def state24_35 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (16, 15), (7, 14), (17, 13), (9, 12), (20, 11), (21, 10), (8, 19), (6, 18), (11, 21), (22, 20), (14, 17), (6, 16), (9, 18), (19, 15), (7, 13), (8, 12), (22, 10), (23, 23), (24, 24)]
private def chunk24_34 : List Move := [{ boundary := 10, leftSecond := false, rightSecond := true }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := true, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }]
private theorem len24_34 : chunk24_34.length = 8 := by decide
private theorem step24_34 : applyMoves state24_34 chunk24_34 = some state24_35 := by decide
private def state24_36 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (16, 15), (7, 14), (17, 13), (9, 12), (20, 11), (21, 10), (6, 8), (19, 18), (11, 21), (14, 20), (6, 17), (9, 16), (15, 18), (7, 19), (8, 13), (10, 12), (22, 22), (23, 23), (24, 24)]
private def chunk24_35 : List Move := [{ boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 11, leftSecond := true, rightSecond := false }]
private theorem len24_35 : chunk24_35.length = 8 := by decide
private theorem step24_35 : applyMoves state24_35 chunk24_35 = some state24_36 := by decide
private def state24_37 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 15), (16, 7), (14, 13), (17, 9), (12, 11), (20, 10), (21, 8), (19, 18), (6, 11), (21, 14), (20, 17), (9, 16), (15, 18), (7, 19), (8, 13), (10, 12), (22, 22), (23, 23), (24, 24)]
private def chunk24_36 : List Move := [{ boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := true, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := true, rightSecond := false }, { boundary := 13, leftSecond := true, rightSecond := false }]
private theorem len24_36 : chunk24_36.length = 8 := by decide
private theorem step24_36 : applyMoves state24_36 chunk24_36 = some state24_37 := by decide
private def state24_38 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (15, 7), (16, 13), (14, 9), (17, 11), (12, 10), (20, 8), (21, 18), (19, 11), (21, 14), (20, 17), (9, 16), (15, 18), (7, 19), (8, 13), (10, 12), (22, 22), (23, 23), (24, 24)]
private def chunk24_37 : List Move := [{ boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := true, rightSecond := false }]
private theorem len24_37 : chunk24_37.length = 8 := by decide
private theorem step24_37 : applyMoves state24_37 chunk24_37 = some state24_38 := by decide
private def state24_39 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (15, 7), (16, 13), (14, 9), (17, 11), (12, 10), (20, 8), (11, 18), (9, 19), (21, 14), (16, 17), (15, 20), (7, 18), (8, 19), (21, 13), (10, 12), (22, 22), (23, 23), (24, 24)]
private def chunk24_38 : List Move := [{ boundary := 12, leftSecond := false, rightSecond := true }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := true }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }]
private theorem len24_38 : chunk24_38.length = 8 := by decide
private theorem step24_38 : applyMoves state24_38 chunk24_38 = some state24_39 := by decide
private def state24_40 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (15, 7), (16, 13), (14, 9), (17, 11), (7, 10), (12, 8), (20, 11), (18, 9), (19, 14), (21, 16), (17, 15), (20, 18), (8, 19), (10, 13), (21, 12), (22, 22), (23, 23), (24, 24)]
private def chunk24_39 : List Move := [{ boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := true, rightSecond := false }, { boundary := 12, leftSecond := true, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }]
private theorem len24_39 : chunk24_39.length = 8 := by decide
private theorem step24_39 : applyMoves state24_39 chunk24_39 = some state24_40 := by decide
private def state24_41 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (15, 13), (16, 9), (14, 11), (17, 10), (12, 8), (20, 11), (18, 9), (19, 14), (15, 16), (8, 17), (21, 18), (10, 19), (20, 13), (21, 12), (22, 22), (23, 23), (24, 24)]
private def chunk24_40 : List Move := [{ boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := true }, { boundary := 16, leftSecond := false, rightSecond := false }]
private theorem len24_40 : chunk24_40.length = 8 := by decide
private theorem step24_40 : applyMoves state24_40 chunk24_40 = some state24_41 := by decide
private def state24_42 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 13), (15, 9), (16, 11), (14, 10), (17, 12), (9, 11), (20, 18), (19, 14), (15, 16), (8, 17), (10, 18), (13, 19), (12, 20), (21, 21), (22, 22), (23, 23), (24, 24)]
private def chunk24_41 : List Move := [{ boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := true }, { boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := true }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := true }]
private theorem len24_41 : chunk24_41.length = 8 := by decide
private theorem step24_41 : applyMoves state24_41 chunk24_41 = some state24_42 := by decide
private def state24_43 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 13), (15, 9), (16, 11), (14, 10), (17, 12), (9, 11), (14, 18), (8, 15), (10, 16), (19, 17), (13, 18), (12, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24)]
private def chunk24_42 : List Move := [{ boundary := 13, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }]
private theorem len24_42 : chunk24_42.length = 8 := by decide
private theorem step24_42 : applyMoves state24_42 chunk24_42 = some state24_43 := by decide
private def state24_44 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 13), (15, 9), (16, 11), (14, 10), (9, 12), (8, 11), (17, 14), (10, 15), (13, 16), (12, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24)]
private def chunk24_43 : List Move := [{ boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }]
private theorem len24_43 : chunk24_43.length = 8 := by decide
private theorem step24_43 : applyMoves state24_43 chunk24_43 = some state24_44 := by decide
private def state24_45 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 13), (15, 9), (10, 11), (9, 14), (8, 12), (10, 11), (13, 14), (16, 15), (12, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24)]
private def chunk24_44 : List Move := [{ boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }]
private theorem len24_44 : chunk24_44.length = 8 := by decide
private theorem step24_44 : applyMoves state24_44 chunk24_44 = some state24_45 := by decide
private def state24_46 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (13, 10), (15, 11), (10, 12), (14, 11), (13, 14), (12, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24)]
private def chunk24_45 : List Move := [{ boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := true, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := true, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 8, leftSecond := false, rightSecond := false }]
private theorem len24_45 : chunk24_45.length = 8 := by decide
private theorem step24_45 : applyMoves state24_45 chunk24_45 = some state24_46 := by decide
private def state24_47 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24)]
private def chunk24_46 : List Move := [{ boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := true, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }]
private theorem len24_46 : chunk24_46.length = 8 := by decide
private theorem step24_46 : applyMoves state24_46 chunk24_46 = some state24_47 := by decide
private theorem goal24_eq : state24_47 = goalState 24 := by decide

def witness24 : List Move :=
  chunk24_0 ++ chunk24_1 ++ chunk24_2 ++ chunk24_3 ++ chunk24_4 ++ chunk24_5 ++ chunk24_6 ++ chunk24_7 ++ chunk24_8 ++ chunk24_9 ++ chunk24_10 ++ chunk24_11 ++ chunk24_12 ++ chunk24_13 ++ chunk24_14 ++ chunk24_15 ++ chunk24_16 ++ chunk24_17 ++ chunk24_18 ++ chunk24_19 ++ chunk24_20 ++ chunk24_21 ++ chunk24_22 ++ chunk24_23 ++ chunk24_24 ++ chunk24_25 ++ chunk24_26 ++ chunk24_27 ++ chunk24_28 ++ chunk24_29 ++ chunk24_30 ++ chunk24_31 ++ chunk24_32 ++ chunk24_33 ++ chunk24_34 ++ chunk24_35 ++ chunk24_36 ++ chunk24_37 ++ chunk24_38 ++ chunk24_39 ++ chunk24_40 ++ chunk24_41 ++ chunk24_42 ++ chunk24_43 ++ chunk24_44 ++ chunk24_45 ++ chunk24_46

theorem witness24_length : witness24.length = 376 := by
  unfold witness24
  simp only [List.length_append, len24_0, len24_1, len24_2, len24_3, len24_4, len24_5, len24_6, len24_7, len24_8, len24_9, len24_10, len24_11, len24_12, len24_13, len24_14, len24_15, len24_16, len24_17, len24_18, len24_19, len24_20, len24_21, len24_22, len24_23, len24_24, len24_25, len24_26, len24_27, len24_28, len24_29, len24_30, len24_31, len24_32, len24_33, len24_34, len24_35, len24_36, len24_37, len24_38, len24_39, len24_40, len24_41, len24_42, len24_43, len24_44, len24_45, len24_46]

theorem witness24_reaches : ReachesGoal 24 witness24 := by
  unfold ReachesGoal witness24
  rw [init24_eq, ← goal24_eq]
  apply applyMoves_append _ _ _ _ _ step24_0
  apply applyMoves_append _ _ _ _ _ step24_1
  apply applyMoves_append _ _ _ _ _ step24_2
  apply applyMoves_append _ _ _ _ _ step24_3
  apply applyMoves_append _ _ _ _ _ step24_4
  apply applyMoves_append _ _ _ _ _ step24_5
  apply applyMoves_append _ _ _ _ _ step24_6
  apply applyMoves_append _ _ _ _ _ step24_7
  apply applyMoves_append _ _ _ _ _ step24_8
  apply applyMoves_append _ _ _ _ _ step24_9
  apply applyMoves_append _ _ _ _ _ step24_10
  apply applyMoves_append _ _ _ _ _ step24_11
  apply applyMoves_append _ _ _ _ _ step24_12
  apply applyMoves_append _ _ _ _ _ step24_13
  apply applyMoves_append _ _ _ _ _ step24_14
  apply applyMoves_append _ _ _ _ _ step24_15
  apply applyMoves_append _ _ _ _ _ step24_16
  apply applyMoves_append _ _ _ _ _ step24_17
  apply applyMoves_append _ _ _ _ _ step24_18
  apply applyMoves_append _ _ _ _ _ step24_19
  apply applyMoves_append _ _ _ _ _ step24_20
  apply applyMoves_append _ _ _ _ _ step24_21
  apply applyMoves_append _ _ _ _ _ step24_22
  apply applyMoves_append _ _ _ _ _ step24_23
  apply applyMoves_append _ _ _ _ _ step24_24
  apply applyMoves_append _ _ _ _ _ step24_25
  apply applyMoves_append _ _ _ _ _ step24_26
  apply applyMoves_append _ _ _ _ _ step24_27
  apply applyMoves_append _ _ _ _ _ step24_28
  apply applyMoves_append _ _ _ _ _ step24_29
  apply applyMoves_append _ _ _ _ _ step24_30
  apply applyMoves_append _ _ _ _ _ step24_31
  apply applyMoves_append _ _ _ _ _ step24_32
  apply applyMoves_append _ _ _ _ _ step24_33
  apply applyMoves_append _ _ _ _ _ step24_34
  apply applyMoves_append _ _ _ _ _ step24_35
  apply applyMoves_append _ _ _ _ _ step24_36
  apply applyMoves_append _ _ _ _ _ step24_37
  apply applyMoves_append _ _ _ _ _ step24_38
  apply applyMoves_append _ _ _ _ _ step24_39
  apply applyMoves_append _ _ _ _ _ step24_40
  apply applyMoves_append _ _ _ _ _ step24_41
  apply applyMoves_append _ _ _ _ _ step24_42
  apply applyMoves_append _ _ _ _ _ step24_43
  apply applyMoves_append _ _ _ _ _ step24_44
  apply applyMoves_append _ _ _ _ _ step24_45
  exact step24_46

/-- Exact value OEIS A013927(24) = 376: constructive witness plus Winkler lower bound. -/
theorem exact_a_24 :
    (∃ seq, ReachesGoal 24 seq ∧ seq.length = 376) ∧
    (∀ seq, ReachesGoal 24 seq → 376 ≤ seq.length) := by
  constructor
  · exact ⟨witness24, witness24_reaches, witness24_length⟩
  · intro seq h
    have hlb := winkler_lower_bound 24 (by decide) seq h
    omega

/-! ### Explicit optimal witness for n = 26, a(26) = 442 (66 waves) -/
private def state26_0 : List (Nat × Nat) := [(26, 26), (25, 25), (24, 24), (23, 23), (22, 22), (21, 21), (20, 20), (19, 19), (18, 18), (17, 17), (16, 16), (15, 15), (14, 14), (13, 13), (12, 12), (11, 11), (10, 10), (9, 9), (8, 8), (7, 7), (6, 6), (5, 5), (4, 4), (3, 3), (2, 2), (1, 1)]
private theorem init26_eq : initState 26 = state26_0 := by decide
private def state26_1 : List (Nat × Nat) := [(26, 26), (25, 25), (24, 24), (23, 23), (22, 22), (21, 21), (20, 20), (19, 19), (18, 18), (17, 17), (16, 16), (15, 15), (14, 14), (13, 13), (12, 12), (11, 11), (10, 10), (1, 9), (9, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (3, 2), (2, 1)]
private def chunk26_0 : List Move := [{ boundary := 24, leftSecond := false, rightSecond := false }, { boundary := 23, leftSecond := false, rightSecond := false }, { boundary := 22, leftSecond := false, rightSecond := false }, { boundary := 21, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }]
private theorem len26_0 : chunk26_0.length = 8 := by decide
private theorem step26_0 : applyMoves state26_0 chunk26_0 = some state26_1 := by decide
private def state26_2 : List (Nat × Nat) := [(26, 26), (25, 25), (24, 24), (23, 23), (22, 22), (21, 21), (20, 20), (19, 19), (18, 18), (1, 17), (17, 16), (16, 15), (15, 14), (14, 13), (13, 12), (12, 11), (11, 10), (10, 9), (9, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (3, 2), (2, 1)]
private def chunk26_1 : List Move := [{ boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }]
private theorem len26_1 : chunk26_1.length = 8 := by decide
private theorem step26_1 : applyMoves state26_1 chunk26_1 = some state26_2 := by decide
private def state26_3 : List (Nat × Nat) := [(26, 26), (1, 25), (25, 24), (24, 23), (23, 22), (22, 21), (21, 20), (20, 19), (19, 18), (18, 17), (17, 16), (16, 15), (15, 14), (14, 13), (13, 12), (12, 11), (11, 10), (10, 9), (9, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (3, 2), (2, 1)]
private def chunk26_2 : List Move := [{ boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := false }, { boundary := 1, leftSecond := false, rightSecond := false }]
private theorem len26_2 : chunk26_2.length = 8 := by decide
private theorem step26_2 : applyMoves state26_2 chunk26_2 = some state26_3 := by decide
private def state26_4 : List (Nat × Nat) := [(1, 26), (24, 25), (23, 25), (22, 24), (21, 23), (20, 22), (19, 21), (18, 20), (26, 19), (18, 17), (17, 16), (16, 15), (15, 14), (14, 13), (13, 12), (12, 11), (11, 10), (10, 9), (9, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (3, 2), (2, 1)]
private def chunk26_3 : List Move := [{ boundary := 0, leftSecond := false, rightSecond := false }, { boundary := 1, leftSecond := false, rightSecond := true }, { boundary := 2, leftSecond := false, rightSecond := true }, { boundary := 3, leftSecond := false, rightSecond := true }, { boundary := 4, leftSecond := false, rightSecond := true }, { boundary := 5, leftSecond := false, rightSecond := true }, { boundary := 6, leftSecond := false, rightSecond := true }, { boundary := 7, leftSecond := false, rightSecond := true }]
private theorem len26_3 : chunk26_3.length = 8 := by decide
private theorem step26_3 : applyMoves state26_3 chunk26_3 = some state26_4 := by decide
private def state26_5 : List (Nat × Nat) := [(1, 26), (24, 25), (23, 25), (22, 24), (21, 23), (20, 22), (19, 21), (18, 20), (17, 19), (16, 18), (15, 17), (14, 16), (13, 15), (12, 14), (11, 13), (10, 12), (26, 11), (10, 9), (9, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (3, 2), (2, 1)]
private def chunk26_4 : List Move := [{ boundary := 8, leftSecond := false, rightSecond := true }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := true }, { boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := false, rightSecond := true }, { boundary := 13, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := false, rightSecond := true }, { boundary := 15, leftSecond := false, rightSecond := true }]
private theorem len26_4 : chunk26_4.length = 8 := by decide
private theorem step26_4 : applyMoves state26_4 chunk26_4 = some state26_5 := by decide
private def state26_6 : List (Nat × Nat) := [(1, 26), (24, 25), (23, 25), (22, 24), (21, 23), (20, 22), (19, 21), (18, 20), (17, 19), (16, 18), (15, 17), (14, 16), (13, 15), (12, 14), (11, 13), (10, 12), (9, 11), (8, 10), (7, 9), (6, 8), (5, 7), (4, 6), (3, 5), (2, 4), (26, 3), (2, 1)]
private def chunk26_5 : List Move := [{ boundary := 16, leftSecond := false, rightSecond := true }, { boundary := 17, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := true }, { boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 21, leftSecond := false, rightSecond := true }, { boundary := 22, leftSecond := false, rightSecond := true }, { boundary := 23, leftSecond := false, rightSecond := true }]
private theorem len26_5 : chunk26_5.length = 8 := by decide
private theorem step26_5 : applyMoves state26_5 chunk26_5 = some state26_6 := by decide
private def state26_7 : List (Nat × Nat) := [(1, 26), (24, 25), (23, 25), (22, 24), (21, 23), (20, 22), (19, 21), (18, 20), (17, 19), (16, 18), (15, 17), (14, 16), (13, 15), (12, 14), (11, 13), (10, 12), (9, 11), (1, 8), (10, 7), (9, 6), (8, 5), (7, 4), (6, 3), (5, 2), (4, 3), (26, 2)]
private def chunk26_6 : List Move := [{ boundary := 24, leftSecond := false, rightSecond := true }, { boundary := 23, leftSecond := true, rightSecond := false }, { boundary := 22, leftSecond := true, rightSecond := false }, { boundary := 21, leftSecond := true, rightSecond := false }, { boundary := 20, leftSecond := true, rightSecond := false }, { boundary := 19, leftSecond := true, rightSecond := false }, { boundary := 18, leftSecond := true, rightSecond := false }, { boundary := 17, leftSecond := true, rightSecond := false }]
private theorem len26_6 : chunk26_6.length = 8 := by decide
private theorem step26_6 : applyMoves state26_6 chunk26_6 = some state26_7 := by decide
private def state26_8 : List (Nat × Nat) := [(1, 26), (24, 25), (23, 25), (22, 24), (21, 23), (20, 22), (19, 21), (18, 20), (17, 19), (1, 16), (18, 15), (17, 14), (16, 13), (15, 12), (14, 11), (13, 10), (12, 9), (11, 8), (10, 7), (9, 6), (8, 5), (7, 4), (6, 3), (5, 2), (4, 3), (26, 2)]
private def chunk26_7 : List Move := [{ boundary := 16, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := true, rightSecond := false }, { boundary := 13, leftSecond := true, rightSecond := false }, { boundary := 12, leftSecond := true, rightSecond := false }, { boundary := 11, leftSecond := true, rightSecond := false }, { boundary := 10, leftSecond := true, rightSecond := false }, { boundary := 9, leftSecond := true, rightSecond := false }]
private theorem len26_7 : chunk26_7.length = 8 := by decide
private theorem step26_7 : applyMoves state26_7 chunk26_7 = some state26_8 := by decide
private def state26_9 : List (Nat × Nat) := [(1, 26), (1, 24), (25, 23), (25, 22), (24, 21), (23, 20), (22, 19), (21, 18), (20, 17), (19, 16), (18, 15), (17, 14), (16, 13), (15, 12), (14, 11), (13, 10), (12, 9), (11, 8), (10, 7), (9, 6), (8, 5), (7, 4), (6, 3), (5, 2), (4, 3), (26, 2)]
private def chunk26_8 : List Move := [{ boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := true, rightSecond := false }, { boundary := 5, leftSecond := true, rightSecond := false }, { boundary := 4, leftSecond := true, rightSecond := false }, { boundary := 3, leftSecond := true, rightSecond := false }, { boundary := 2, leftSecond := true, rightSecond := false }, { boundary := 1, leftSecond := true, rightSecond := false }]
private theorem len26_8 : chunk26_8.length = 8 := by decide
private theorem step26_8 : applyMoves state26_8 chunk26_8 = some state26_9 := by decide
private def state26_10 : List (Nat × Nat) := [(1, 1), (26, 24), (25, 23), (25, 22), (24, 21), (23, 20), (22, 19), (21, 18), (20, 17), (19, 16), (18, 15), (17, 14), (16, 13), (15, 12), (14, 11), (13, 10), (2, 9), (12, 8), (11, 7), (10, 6), (9, 5), (8, 4), (7, 3), (6, 5), (4, 3), (26, 2)]
private def chunk26_9 : List Move := [{ boundary := 0, leftSecond := true, rightSecond := false }, { boundary := 22, leftSecond := false, rightSecond := true }, { boundary := 21, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }]
private theorem len26_9 : chunk26_9.length = 8 := by decide
private theorem step26_9 : applyMoves state26_9 chunk26_9 = some state26_10 := by decide
private def state26_11 : List (Nat × Nat) := [(1, 1), (26, 24), (25, 23), (25, 22), (24, 21), (23, 20), (22, 19), (21, 18), (2, 17), (20, 16), (19, 15), (18, 14), (17, 13), (16, 12), (15, 11), (14, 10), (13, 9), (12, 8), (11, 7), (10, 6), (9, 5), (8, 4), (7, 3), (6, 5), (4, 3), (26, 2)]
private def chunk26_10 : List Move := [{ boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }]
private theorem len26_10 : chunk26_10.length = 8 := by decide
private theorem step26_10 : applyMoves state26_10 chunk26_10 = some state26_11 := by decide
private def state26_12 : List (Nat × Nat) := [(1, 1), (2, 24), (22, 23), (26, 25), (25, 21), (24, 20), (23, 19), (22, 18), (21, 17), (20, 16), (19, 15), (18, 14), (17, 13), (16, 12), (15, 11), (14, 10), (13, 9), (12, 8), (11, 7), (10, 6), (9, 5), (8, 4), (7, 3), (6, 5), (4, 3), (26, 2)]
private def chunk26_11 : List Move := [{ boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := false }, { boundary := 1, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := true }]
private theorem len26_11 : chunk26_11.length = 8 := by decide
private theorem step26_11 : applyMoves state26_11 chunk26_11 = some state26_12 := by decide
private def state26_13 : List (Nat × Nat) := [(1, 1), (2, 24), (22, 23), (21, 25), (20, 25), (19, 24), (18, 23), (17, 22), (16, 21), (15, 20), (14, 19), (26, 18), (17, 13), (16, 12), (15, 11), (14, 10), (13, 9), (12, 8), (11, 7), (10, 6), (9, 5), (8, 4), (7, 3), (6, 5), (4, 3), (26, 2)]
private def chunk26_12 : List Move := [{ boundary := 3, leftSecond := false, rightSecond := true }, { boundary := 4, leftSecond := false, rightSecond := true }, { boundary := 5, leftSecond := false, rightSecond := true }, { boundary := 6, leftSecond := false, rightSecond := true }, { boundary := 7, leftSecond := false, rightSecond := true }, { boundary := 8, leftSecond := false, rightSecond := true }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := true }]
private theorem len26_12 : chunk26_12.length = 8 := by decide
private theorem step26_12 : applyMoves state26_12 chunk26_12 = some state26_13 := by decide
private def state26_14 : List (Nat × Nat) := [(1, 1), (2, 24), (22, 23), (21, 25), (20, 25), (19, 24), (18, 23), (17, 22), (16, 21), (15, 20), (14, 19), (13, 18), (12, 17), (11, 16), (10, 15), (9, 14), (8, 13), (7, 12), (6, 11), (26, 10), (9, 5), (8, 4), (7, 3), (6, 5), (4, 3), (26, 2)]
private def chunk26_13 : List Move := [{ boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := false, rightSecond := true }, { boundary := 13, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := false, rightSecond := true }, { boundary := 15, leftSecond := false, rightSecond := true }, { boundary := 16, leftSecond := false, rightSecond := true }, { boundary := 17, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := true }]
private theorem len26_13 : chunk26_13.length = 8 := by decide
private theorem step26_13 : applyMoves state26_13 chunk26_13 = some state26_14 := by decide
private def state26_15 : List (Nat × Nat) := [(1, 1), (2, 24), (22, 23), (21, 25), (20, 25), (19, 24), (18, 23), (17, 22), (16, 21), (15, 20), (14, 19), (13, 18), (12, 17), (11, 16), (10, 15), (9, 14), (8, 13), (7, 12), (6, 11), (5, 10), (4, 9), (3, 8), (2, 5), (7, 3), (6, 4), (26, 26)]
private def chunk26_14 : List Move := [{ boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 21, leftSecond := false, rightSecond := true }, { boundary := 22, leftSecond := false, rightSecond := true }, { boundary := 23, leftSecond := false, rightSecond := true }, { boundary := 24, leftSecond := false, rightSecond := true }, { boundary := 23, leftSecond := true, rightSecond := false }, { boundary := 22, leftSecond := true, rightSecond := false }]
private theorem len26_14 : chunk26_14.length = 8 := by decide
private theorem step26_14 : applyMoves state26_14 chunk26_14 = some state26_15 := by decide
private def state26_16 : List (Nat × Nat) := [(1, 1), (2, 24), (22, 23), (21, 25), (20, 25), (19, 24), (18, 23), (17, 22), (16, 21), (15, 20), (14, 19), (13, 18), (12, 17), (11, 16), (2, 10), (15, 9), (14, 8), (13, 7), (12, 6), (11, 5), (10, 4), (9, 3), (8, 5), (7, 3), (6, 4), (26, 26)]
private def chunk26_15 : List Move := [{ boundary := 21, leftSecond := true, rightSecond := false }, { boundary := 20, leftSecond := true, rightSecond := false }, { boundary := 19, leftSecond := true, rightSecond := false }, { boundary := 18, leftSecond := true, rightSecond := false }, { boundary := 17, leftSecond := true, rightSecond := false }, { boundary := 16, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := true, rightSecond := false }]
private theorem len26_15 : chunk26_15.length = 8 := by decide
private theorem step26_15 : applyMoves state26_15 chunk26_15 = some state26_16 := by decide
private def state26_17 : List (Nat × Nat) := [(1, 1), (2, 24), (22, 23), (21, 25), (20, 25), (19, 24), (2, 18), (23, 17), (22, 16), (21, 15), (20, 14), (19, 13), (18, 12), (17, 11), (16, 10), (15, 9), (14, 8), (13, 7), (12, 6), (11, 5), (10, 4), (9, 3), (8, 5), (7, 3), (6, 4), (26, 26)]
private def chunk26_16 : List Move := [{ boundary := 13, leftSecond := true, rightSecond := false }, { boundary := 12, leftSecond := true, rightSecond := false }, { boundary := 11, leftSecond := true, rightSecond := false }, { boundary := 10, leftSecond := true, rightSecond := false }, { boundary := 9, leftSecond := true, rightSecond := false }, { boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := true, rightSecond := false }]
private theorem len26_16 : chunk26_16.length = 8 := by decide
private theorem step26_16 : applyMoves state26_16 chunk26_16 = some state26_17 := by decide
private def state26_18 : List (Nat × Nat) := [(1, 1), (2, 2), (24, 22), (23, 21), (25, 20), (18, 19), (17, 24), (16, 23), (25, 22), (21, 15), (20, 14), (19, 13), (18, 12), (17, 11), (16, 10), (15, 9), (14, 8), (13, 7), (12, 6), (11, 5), (10, 4), (9, 3), (8, 5), (7, 3), (6, 4), (26, 26)]
private def chunk26_17 : List Move := [{ boundary := 5, leftSecond := true, rightSecond := false }, { boundary := 4, leftSecond := true, rightSecond := false }, { boundary := 3, leftSecond := true, rightSecond := false }, { boundary := 2, leftSecond := true, rightSecond := false }, { boundary := 1, leftSecond := true, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := true }, { boundary := 6, leftSecond := false, rightSecond := true }, { boundary := 7, leftSecond := false, rightSecond := true }]
private theorem len26_17 : chunk26_17.length = 8 := by decide
private theorem step26_17 : applyMoves state26_17 chunk26_17 = some state26_18 := by decide
private def state26_19 : List (Nat × Nat) := [(1, 1), (2, 2), (24, 22), (23, 21), (25, 20), (18, 19), (17, 24), (16, 23), (15, 22), (14, 21), (13, 20), (12, 19), (11, 18), (10, 17), (9, 16), (8, 15), (25, 14), (13, 7), (12, 6), (11, 5), (10, 4), (9, 3), (8, 5), (7, 3), (6, 4), (26, 26)]
private def chunk26_18 : List Move := [{ boundary := 8, leftSecond := false, rightSecond := true }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := true }, { boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := false, rightSecond := true }, { boundary := 13, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := false, rightSecond := true }, { boundary := 15, leftSecond := false, rightSecond := true }]
private theorem len26_18 : chunk26_18.length = 8 := by decide
private theorem step26_18 : applyMoves state26_18 chunk26_18 = some state26_19 := by decide
private def state26_20 : List (Nat × Nat) := [(1, 1), (2, 2), (24, 22), (23, 21), (25, 20), (18, 19), (17, 24), (16, 23), (15, 22), (14, 21), (13, 20), (12, 19), (11, 18), (10, 17), (9, 16), (8, 15), (7, 14), (6, 13), (5, 12), (4, 11), (3, 10), (5, 9), (3, 8), (4, 7), (25, 6), (26, 26)]
private def chunk26_19 : List Move := [{ boundary := 16, leftSecond := false, rightSecond := true }, { boundary := 17, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := true }, { boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 21, leftSecond := false, rightSecond := true }, { boundary := 22, leftSecond := false, rightSecond := true }, { boundary := 23, leftSecond := false, rightSecond := true }]
private theorem len26_19 : chunk26_19.length = 8 := by decide
private theorem step26_19 : applyMoves state26_19 chunk26_19 = some state26_20 := by decide
private def state26_21 : List (Nat × Nat) := [(1, 1), (2, 2), (24, 22), (23, 21), (25, 20), (18, 19), (17, 24), (16, 23), (15, 22), (14, 21), (13, 20), (12, 19), (3, 11), (18, 10), (17, 9), (16, 8), (15, 7), (14, 6), (13, 5), (12, 4), (11, 10), (5, 9), (3, 8), (4, 7), (25, 6), (26, 26)]
private def chunk26_20 : List Move := [{ boundary := 19, leftSecond := true, rightSecond := false }, { boundary := 18, leftSecond := true, rightSecond := false }, { boundary := 17, leftSecond := true, rightSecond := false }, { boundary := 16, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := true, rightSecond := false }, { boundary := 13, leftSecond := true, rightSecond := false }, { boundary := 12, leftSecond := true, rightSecond := false }]
private theorem len26_20 : chunk26_20.length = 8 := by decide
private theorem step26_20 : applyMoves state26_20 chunk26_20 = some state26_21 := by decide
private def state26_22 : List (Nat × Nat) := [(1, 1), (2, 2), (24, 22), (23, 21), (3, 20), (25, 18), (19, 17), (24, 16), (23, 15), (22, 14), (21, 13), (20, 12), (19, 11), (18, 10), (17, 9), (16, 8), (15, 7), (14, 6), (13, 5), (12, 4), (11, 10), (5, 9), (3, 8), (4, 7), (25, 6), (26, 26)]
private def chunk26_21 : List Move := [{ boundary := 11, leftSecond := true, rightSecond := false }, { boundary := 10, leftSecond := true, rightSecond := false }, { boundary := 9, leftSecond := true, rightSecond := false }, { boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := true, rightSecond := false }, { boundary := 5, leftSecond := true, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }]
private theorem len26_21 : chunk26_21.length = 8 := by decide
private theorem step26_21 : applyMoves state26_21 chunk26_21 = some state26_22 := by decide
private def state26_23 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 22), (24, 21), (23, 20), (25, 18), (19, 17), (24, 16), (23, 15), (22, 14), (21, 13), (20, 12), (19, 11), (18, 10), (17, 9), (16, 8), (3, 7), (15, 6), (14, 5), (13, 4), (12, 10), (11, 5), (9, 8), (4, 7), (25, 6), (26, 26)]
private def chunk26_22 : List Move := [{ boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := false, rightSecond := false }, { boundary := 21, leftSecond := true, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }]
private theorem len26_22 : chunk26_22.length = 8 := by decide
private theorem step26_22 : applyMoves state26_22 chunk26_22 = some state26_23 := by decide
private def state26_24 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 22), (24, 21), (23, 20), (25, 18), (19, 17), (24, 16), (3, 15), (23, 14), (22, 13), (21, 12), (20, 11), (19, 10), (18, 9), (17, 8), (16, 7), (15, 6), (14, 5), (13, 4), (12, 10), (11, 5), (9, 8), (4, 7), (25, 6), (26, 26)]
private def chunk26_23 : List Move := [{ boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }]
private theorem len26_23 : chunk26_23.length = 8 := by decide
private theorem step26_23 : applyMoves state26_23 chunk26_23 = some state26_24 := by decide
private def state26_25 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (22, 21), (24, 20), (23, 18), (16, 17), (15, 19), (25, 24), (23, 14), (22, 13), (21, 12), (20, 11), (19, 10), (18, 9), (17, 8), (16, 7), (15, 6), (14, 5), (13, 4), (12, 10), (11, 5), (9, 8), (4, 7), (25, 6), (26, 26)]
private def chunk26_24 : List Move := [{ boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 2, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := true }, { boundary := 7, leftSecond := false, rightSecond := true }]
private theorem len26_24 : chunk26_24.length = 8 := by decide
private theorem step26_24 : applyMoves state26_24 chunk26_24 = some state26_25 := by decide
private def state26_26 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (22, 21), (24, 20), (23, 18), (16, 17), (15, 19), (14, 24), (13, 23), (12, 22), (11, 21), (10, 20), (9, 19), (8, 18), (7, 17), (25, 16), (15, 6), (14, 5), (13, 4), (12, 10), (11, 5), (9, 8), (4, 7), (25, 6), (26, 26)]
private def chunk26_25 : List Move := [{ boundary := 8, leftSecond := false, rightSecond := true }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := true }, { boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := false, rightSecond := true }, { boundary := 13, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := false, rightSecond := true }, { boundary := 15, leftSecond := false, rightSecond := true }]
private theorem len26_25 : chunk26_25.length = 8 := by decide
private theorem step26_25 : applyMoves state26_25 chunk26_25 = some state26_26 := by decide
private def state26_27 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (22, 21), (24, 20), (23, 18), (16, 17), (15, 19), (14, 24), (13, 23), (12, 22), (11, 21), (10, 20), (9, 19), (8, 18), (7, 17), (6, 16), (5, 15), (4, 14), (10, 13), (5, 12), (8, 11), (4, 9), (6, 7), (25, 25), (26, 26)]
private def chunk26_26 : List Move := [{ boundary := 16, leftSecond := false, rightSecond := true }, { boundary := 17, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := true }, { boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 21, leftSecond := false, rightSecond := true }, { boundary := 22, leftSecond := false, rightSecond := false }, { boundary := 23, leftSecond := false, rightSecond := true }]
private theorem len26_26 : chunk26_26.length = 8 := by decide
private theorem step26_26 : applyMoves state26_26 chunk26_26 = some state26_27 := by decide
private def state26_28 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (22, 21), (24, 20), (23, 18), (16, 17), (15, 19), (13, 14), (12, 23), (11, 22), (10, 21), (9, 20), (8, 19), (7, 18), (6, 17), (24, 16), (5, 15), (4, 14), (10, 13), (5, 12), (8, 11), (4, 9), (6, 7), (25, 25), (26, 26)]
private def chunk26_27 : List Move := [{ boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }]
private theorem len26_27 : chunk26_27.length = 8 := by decide
private theorem step26_27 : applyMoves state26_27 chunk26_27 = some state26_28 := by decide
private def state26_29 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (22, 21), (18, 20), (24, 23), (16, 17), (15, 19), (13, 14), (12, 23), (11, 22), (10, 21), (9, 20), (8, 19), (7, 18), (6, 17), (5, 16), (4, 15), (10, 14), (5, 13), (8, 12), (4, 11), (6, 9), (24, 7), (25, 25), (26, 26)]
private def chunk26_28 : List Move := [{ boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 21, leftSecond := false, rightSecond := false }, { boundary := 22, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := true }]
private theorem len26_28 : chunk26_28.length = 8 := by decide
private theorem step26_28 : applyMoves state26_28 chunk26_28 = some state26_29 := by decide
private def state26_30 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (22, 21), (18, 20), (16, 23), (15, 17), (13, 19), (12, 14), (11, 23), (10, 22), (9, 21), (8, 20), (24, 19), (7, 18), (6, 17), (5, 16), (4, 15), (10, 14), (5, 13), (8, 12), (4, 11), (6, 9), (24, 7), (25, 25), (26, 26)]
private def chunk26_29 : List Move := [{ boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }]
private theorem len26_29 : chunk26_29.length = 8 := by decide
private theorem step26_29 : applyMoves state26_29 chunk26_29 = some state26_30 := by decide
private def state26_31 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (22, 21), (18, 20), (16, 23), (15, 17), (13, 19), (12, 14), (11, 23), (10, 22), (9, 21), (8, 20), (7, 19), (6, 18), (5, 17), (4, 16), (10, 15), (5, 14), (8, 13), (4, 12), (24, 11), (6, 9), (24, 7), (25, 25), (26, 26)]
private def chunk26_30 : List Move := [{ boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 20, leftSecond := false, rightSecond := false }]
private theorem len26_30 : chunk26_30.length = 8 := by decide
private theorem step26_30 : applyMoves state26_30 chunk26_30 = some state26_31 := by decide
private def state26_32 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (22, 21), (18, 20), (16, 23), (15, 17), (13, 19), (12, 14), (11, 23), (4, 10), (22, 9), (21, 8), (20, 7), (19, 6), (18, 5), (17, 16), (10, 15), (5, 14), (8, 13), (4, 12), (6, 11), (7, 9), (24, 24), (25, 25), (26, 26)]
private def chunk26_31 : List Move := [{ boundary := 21, leftSecond := false, rightSecond := false }, { boundary := 22, leftSecond := false, rightSecond := true }, { boundary := 15, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := true, rightSecond := false }, { boundary := 13, leftSecond := true, rightSecond := false }, { boundary := 12, leftSecond := true, rightSecond := false }, { boundary := 11, leftSecond := true, rightSecond := false }, { boundary := 10, leftSecond := true, rightSecond := false }]
private theorem len26_31 : chunk26_31.length = 8 := by decide
private theorem step26_31 : applyMoves state26_31 chunk26_31 = some state26_32 := by decide
private def state26_33 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 21), (22, 18), (20, 16), (23, 15), (17, 13), (19, 12), (14, 11), (23, 10), (22, 9), (21, 8), (20, 7), (19, 6), (18, 5), (17, 16), (10, 15), (5, 14), (4, 8), (13, 12), (6, 11), (7, 9), (24, 24), (25, 25), (26, 26)]
private def chunk26_32 : List Move := [{ boundary := 9, leftSecond := true, rightSecond := false }, { boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := true, rightSecond := false }, { boundary := 5, leftSecond := true, rightSecond := false }, { boundary := 4, leftSecond := true, rightSecond := false }, { boundary := 3, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := true, rightSecond := false }]
private theorem len26_32 : chunk26_32.length = 8 := by decide
private theorem step26_32 : applyMoves state26_32 chunk26_32 = some state26_33 := by decide
private def state26_34 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 21), (22, 18), (20, 16), (23, 15), (17, 13), (19, 12), (14, 11), (23, 10), (4, 9), (22, 8), (21, 7), (20, 6), (19, 5), (18, 16), (17, 10), (15, 5), (14, 8), (13, 12), (6, 11), (7, 9), (24, 24), (25, 25), (26, 26)]
private def chunk26_33 : List Move := [{ boundary := 18, leftSecond := true, rightSecond := false }, { boundary := 17, leftSecond := true, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }]
private theorem len26_33 : chunk26_33.length = 8 := by decide
private theorem step26_33 : applyMoves state26_33 chunk26_33 = some state26_34 := by decide
private def state26_35 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (21, 18), (22, 16), (20, 15), (23, 13), (17, 12), (19, 11), (14, 10), (23, 9), (22, 8), (21, 7), (20, 6), (19, 5), (18, 16), (17, 10), (15, 5), (14, 8), (13, 12), (6, 11), (7, 9), (24, 24), (25, 25), (26, 26)]
private def chunk26_34 : List Move := [{ boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 3, leftSecond := true, rightSecond := false }]
private theorem len26_34 : chunk26_34.length = 8 := by decide
private theorem step26_34 : applyMoves state26_34 chunk26_34 = some state26_35 := by decide
private def state26_36 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (21, 18), (22, 16), (20, 15), (23, 13), (17, 12), (19, 11), (14, 10), (8, 9), (7, 22), (6, 21), (5, 20), (16, 19), (10, 18), (5, 17), (8, 15), (23, 14), (13, 12), (6, 11), (7, 9), (24, 24), (25, 25), (26, 26)]
private def chunk26_35 : List Move := [{ boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := false, rightSecond := true }, { boundary := 13, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := false, rightSecond := true }, { boundary := 15, leftSecond := false, rightSecond := true }, { boundary := 16, leftSecond := false, rightSecond := true }, { boundary := 17, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := true }]
private theorem len26_35 : chunk26_35.length = 8 := by decide
private theorem step26_35 : applyMoves state26_35 chunk26_35 = some state26_36 := by decide
private def state26_37 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (21, 18), (22, 16), (20, 15), (12, 13), (11, 17), (10, 19), (8, 14), (7, 9), (23, 22), (6, 21), (5, 20), (16, 19), (10, 18), (5, 17), (8, 15), (12, 14), (6, 13), (7, 11), (23, 9), (24, 24), (25, 25), (26, 26)]
private def chunk26_36 : List Move := [{ boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 21, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := true }, { boundary := 8, leftSecond := false, rightSecond := true }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }]
private theorem len26_36 : chunk26_36.length = 8 := by decide
private theorem step26_36 : applyMoves state26_36 chunk26_36 = some state26_37 := by decide
private def state26_38 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (21, 18), (22, 16), (20, 15), (12, 13), (11, 17), (10, 19), (8, 14), (7, 9), (6, 22), (5, 21), (16, 20), (10, 19), (5, 18), (8, 17), (12, 15), (6, 14), (23, 13), (7, 11), (23, 9), (24, 24), (25, 25), (26, 26)]
private def chunk26_37 : List Move := [{ boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }]
private theorem len26_37 : chunk26_37.length = 8 := by decide
private theorem step26_37 : applyMoves state26_37 chunk26_37 = some state26_38 := by decide
private def state26_39 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (21, 18), (22, 16), (20, 15), (12, 13), (11, 17), (10, 19), (8, 14), (7, 9), (6, 22), (5, 21), (10, 16), (5, 19), (8, 18), (12, 17), (6, 15), (7, 14), (20, 13), (9, 11), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_38 : List Move := [{ boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 21, leftSecond := false, rightSecond := true }, { boundary := 14, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }]
private theorem len26_38 : chunk26_38.length = 8 := by decide
private theorem step26_38 : applyMoves state26_38 chunk26_38 = some state26_39 := by decide
private def state26_40 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (21, 18), (22, 16), (5, 15), (20, 12), (13, 11), (17, 10), (19, 8), (14, 7), (9, 6), (22, 21), (10, 16), (5, 19), (8, 18), (12, 17), (6, 15), (7, 14), (9, 13), (20, 11), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_39 : List Move := [{ boundary := 20, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := true, rightSecond := false }, { boundary := 11, leftSecond := true, rightSecond := false }, { boundary := 10, leftSecond := true, rightSecond := false }, { boundary := 9, leftSecond := true, rightSecond := false }, { boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }]
private theorem len26_39 : chunk26_39.length = 8 := by decide
private theorem step26_39 : applyMoves state26_39 chunk26_39 = some state26_40 := by decide
private def state26_41 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 18), (21, 16), (6, 15), (22, 12), (20, 11), (13, 10), (17, 8), (19, 7), (14, 9), (22, 21), (10, 16), (5, 19), (8, 18), (12, 17), (6, 15), (7, 14), (9, 13), (20, 11), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_40 : List Move := [{ boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 4, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }]
private theorem len26_40 : chunk26_40.length = 8 := by decide
private theorem step26_40 : applyMoves state26_40 chunk26_40 = some state26_41 := by decide
private def state26_42 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 18), (6, 16), (21, 15), (22, 12), (20, 11), (13, 10), (17, 8), (19, 7), (14, 9), (10, 21), (5, 16), (8, 19), (12, 18), (6, 17), (7, 15), (9, 14), (22, 13), (20, 11), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_41 : List Move := [{ boundary := 5, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }]
private theorem len26_41 : chunk26_41.length = 8 := by decide
private theorem step26_41 : applyMoves state26_41 chunk26_41 = some state26_42 := by decide
private def state26_43 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 18), (6, 16), (21, 15), (22, 12), (20, 11), (13, 10), (17, 8), (19, 7), (14, 9), (5, 10), (8, 16), (12, 19), (6, 18), (7, 17), (9, 15), (11, 14), (21, 13), (22, 20), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_42 : List Move := [{ boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 13, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }]
private theorem len26_42 : chunk26_42.length = 8 := by decide
private theorem step26_42 : applyMoves state26_42 chunk26_42 = some state26_43 := by decide
private def state26_44 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 18), (5, 6), (16, 15), (21, 12), (22, 11), (20, 10), (13, 8), (17, 7), (19, 9), (14, 10), (8, 16), (12, 19), (6, 18), (7, 17), (9, 15), (11, 14), (21, 13), (22, 20), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_43 : List Move := [{ boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := true, rightSecond := false }]
private theorem len26_43 : chunk26_43.length = 8 := by decide
private theorem step26_43 : applyMoves state26_43 chunk26_43 = some state26_44 := by decide
private def state26_45 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (18, 6), (16, 15), (21, 12), (22, 11), (8, 10), (7, 13), (9, 17), (10, 19), (20, 14), (8, 16), (6, 12), (7, 18), (9, 17), (19, 15), (11, 14), (21, 13), (22, 20), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_44 : List Move := [{ boundary := 4, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := true, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := true }, { boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := false, rightSecond := true }]
private theorem len26_44 : chunk26_44.length = 8 := by decide
private theorem step26_44 : applyMoves state26_44 chunk26_44 = some state26_45 := by decide
private def state26_46 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (18, 6), (16, 15), (21, 12), (8, 11), (7, 10), (22, 13), (9, 17), (10, 19), (8, 14), (6, 16), (7, 12), (9, 18), (15, 17), (11, 19), (20, 14), (21, 13), (22, 20), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_45 : List Move := [{ boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := true }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }]
private theorem len26_45 : chunk26_45.length = 8 := by decide
private theorem step26_45 : applyMoves state26_45 chunk26_45 = some state26_46 := by decide
private def state26_47 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (18, 6), (16, 15), (21, 12), (8, 11), (7, 10), (9, 13), (10, 17), (8, 19), (6, 14), (7, 16), (9, 12), (15, 18), (11, 17), (22, 19), (20, 14), (21, 13), (22, 20), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_46 : List Move := [{ boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }]
private theorem len26_46 : chunk26_46.length = 8 := by decide
private theorem step26_46 : applyMoves state26_46 chunk26_46 = some state26_47 := by decide
private def state26_48 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (18, 6), (16, 15), (21, 12), (8, 11), (7, 10), (6, 9), (13, 10), (17, 8), (7, 14), (9, 16), (19, 12), (15, 18), (11, 17), (14, 19), (13, 20), (20, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_47 : List Move := [{ boundary := 18, leftSecond := false, rightSecond := true }, { boundary := 19, leftSecond := false, rightSecond := true }, { boundary := 20, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := true, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := true, rightSecond := false }, { boundary := 10, leftSecond := true, rightSecond := false }]
private theorem len26_47 : chunk26_47.length = 8 := by decide
private theorem step26_47 : applyMoves state26_47 chunk26_47 = some state26_48 := by decide
private def state26_49 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (18, 6), (16, 15), (21, 12), (7, 8), (6, 10), (11, 9), (7, 10), (13, 8), (9, 14), (11, 16), (17, 12), (19, 15), (18, 17), (14, 19), (13, 20), (20, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_48 : List Move := [{ boundary := 8, leftSecond := true, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := true, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }]
private theorem len26_48 : chunk26_48.length = 8 := by decide
private theorem step26_48 : applyMoves state26_48 chunk26_48 = some state26_49 := by decide
private def state26_50 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (18, 6), (16, 15), (7, 12), (6, 8), (9, 10), (7, 11), (8, 10), (9, 13), (11, 14), (12, 16), (21, 17), (19, 15), (18, 17), (14, 19), (13, 20), (20, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_49 : List Move := [{ boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := true }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := true }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := true }]
private theorem len26_49 : chunk26_49.length = 8 := by decide
private theorem step26_49 : applyMoves state26_49 chunk26_49 = some state26_50 := by decide
private def state26_51 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (18, 15), (16, 7), (12, 8), (9, 10), (7, 11), (8, 10), (9, 13), (11, 14), (12, 16), (15, 17), (17, 19), (14, 18), (13, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_50 : List Move := [{ boundary := 15, leftSecond := false, rightSecond := true }, { boundary := 16, leftSecond := false, rightSecond := true }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 18, leftSecond := false, rightSecond := false }, { boundary := 19, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := false }, { boundary := 5, leftSecond := false, rightSecond := false }]
private theorem len26_50 : chunk26_50.length = 8 := by decide
private theorem step26_50 : applyMoves state26_50 chunk26_50 = some state26_51 := by decide
private def state26_52 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 15), (8, 16), (9, 12), (7, 10), (8, 11), (9, 10), (18, 13), (11, 14), (12, 16), (15, 17), (14, 17), (13, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_51 : List Move := [{ boundary := 16, leftSecond := true, rightSecond := false }, { boundary := 17, leftSecond := false, rightSecond := false }, { boundary := 6, leftSecond := false, rightSecond := true }, { boundary := 7, leftSecond := false, rightSecond := true }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }]
private theorem len26_51 : chunk26_51.length = 8 := by decide
private theorem step26_51 : applyMoves state26_51 chunk26_51 = some state26_52 := by decide
private def state26_53 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 15), (8, 16), (7, 9), (12, 10), (8, 11), (9, 10), (11, 13), (12, 14), (13, 15), (16, 14), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_52 : List Move := [{ boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := false, rightSecond := false }, { boundary := 16, leftSecond := false, rightSecond := false }, { boundary := 15, leftSecond := true, rightSecond := false }, { boundary := 14, leftSecond := true, rightSecond := false }, { boundary := 8, leftSecond := true, rightSecond := false }]
private theorem len26_52 : chunk26_52.length = 8 := by decide
private theorem step26_52 : applyMoves state26_52 chunk26_52 = some state26_53 := by decide
private def state26_54 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (15, 10), (16, 11), (12, 10), (11, 13), (12, 14), (13, 15), (16, 14), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_53 : List Move := [{ boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := true, rightSecond := false }, { boundary := 6, leftSecond := true, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }, { boundary := 7, leftSecond := false, rightSecond := false }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 8, leftSecond := false, rightSecond := false }]
private theorem len26_53 : chunk26_53.length = 8 := by decide
private theorem step26_53 : applyMoves state26_53 chunk26_53 = some state26_54 := by decide
private def state26_55 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 13), (13, 14), (14, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_54 : List Move := [{ boundary := 10, leftSecond := false, rightSecond := true }, { boundary := 9, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 10, leftSecond := false, rightSecond := false }, { boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 11, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }, { boundary := 14, leftSecond := false, rightSecond := true }]
private theorem len26_54 : chunk26_54.length = 8 := by decide
private theorem step26_54 : applyMoves state26_54 chunk26_54 = some state26_55 := by decide
private def state26_56 : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]
private def chunk26_55 : List Move := [{ boundary := 12, leftSecond := false, rightSecond := false }, { boundary := 13, leftSecond := false, rightSecond := false }]
private theorem len26_55 : chunk26_55.length = 2 := by decide
private theorem step26_55 : applyMoves state26_55 chunk26_55 = some state26_56 := by decide
private theorem goal26_eq : state26_56 = goalState 26 := by decide

def witness26 : List Move :=
  chunk26_0 ++ chunk26_1 ++ chunk26_2 ++ chunk26_3 ++ chunk26_4 ++ chunk26_5 ++ chunk26_6 ++ chunk26_7 ++ chunk26_8 ++ chunk26_9 ++ chunk26_10 ++ chunk26_11 ++ chunk26_12 ++ chunk26_13 ++ chunk26_14 ++ chunk26_15 ++ chunk26_16 ++ chunk26_17 ++ chunk26_18 ++ chunk26_19 ++ chunk26_20 ++ chunk26_21 ++ chunk26_22 ++ chunk26_23 ++ chunk26_24 ++ chunk26_25 ++ chunk26_26 ++ chunk26_27 ++ chunk26_28 ++ chunk26_29 ++ chunk26_30 ++ chunk26_31 ++ chunk26_32 ++ chunk26_33 ++ chunk26_34 ++ chunk26_35 ++ chunk26_36 ++ chunk26_37 ++ chunk26_38 ++ chunk26_39 ++ chunk26_40 ++ chunk26_41 ++ chunk26_42 ++ chunk26_43 ++ chunk26_44 ++ chunk26_45 ++ chunk26_46 ++ chunk26_47 ++ chunk26_48 ++ chunk26_49 ++ chunk26_50 ++ chunk26_51 ++ chunk26_52 ++ chunk26_53 ++ chunk26_54 ++ chunk26_55

theorem witness26_length : witness26.length = 442 := by
  unfold witness26
  simp only [List.length_append, len26_0, len26_1, len26_2, len26_3, len26_4, len26_5, len26_6, len26_7, len26_8, len26_9, len26_10, len26_11, len26_12, len26_13, len26_14, len26_15, len26_16, len26_17, len26_18, len26_19, len26_20, len26_21, len26_22, len26_23, len26_24, len26_25, len26_26, len26_27, len26_28, len26_29, len26_30, len26_31, len26_32, len26_33, len26_34, len26_35, len26_36, len26_37, len26_38, len26_39, len26_40, len26_41, len26_42, len26_43, len26_44, len26_45, len26_46, len26_47, len26_48, len26_49, len26_50, len26_51, len26_52, len26_53, len26_54, len26_55]

theorem witness26_reaches : ReachesGoal 26 witness26 := by
  unfold ReachesGoal witness26
  rw [init26_eq, ← goal26_eq]
  apply applyMoves_append _ _ _ _ _ step26_0
  apply applyMoves_append _ _ _ _ _ step26_1
  apply applyMoves_append _ _ _ _ _ step26_2
  apply applyMoves_append _ _ _ _ _ step26_3
  apply applyMoves_append _ _ _ _ _ step26_4
  apply applyMoves_append _ _ _ _ _ step26_5
  apply applyMoves_append _ _ _ _ _ step26_6
  apply applyMoves_append _ _ _ _ _ step26_7
  apply applyMoves_append _ _ _ _ _ step26_8
  apply applyMoves_append _ _ _ _ _ step26_9
  apply applyMoves_append _ _ _ _ _ step26_10
  apply applyMoves_append _ _ _ _ _ step26_11
  apply applyMoves_append _ _ _ _ _ step26_12
  apply applyMoves_append _ _ _ _ _ step26_13
  apply applyMoves_append _ _ _ _ _ step26_14
  apply applyMoves_append _ _ _ _ _ step26_15
  apply applyMoves_append _ _ _ _ _ step26_16
  apply applyMoves_append _ _ _ _ _ step26_17
  apply applyMoves_append _ _ _ _ _ step26_18
  apply applyMoves_append _ _ _ _ _ step26_19
  apply applyMoves_append _ _ _ _ _ step26_20
  apply applyMoves_append _ _ _ _ _ step26_21
  apply applyMoves_append _ _ _ _ _ step26_22
  apply applyMoves_append _ _ _ _ _ step26_23
  apply applyMoves_append _ _ _ _ _ step26_24
  apply applyMoves_append _ _ _ _ _ step26_25
  apply applyMoves_append _ _ _ _ _ step26_26
  apply applyMoves_append _ _ _ _ _ step26_27
  apply applyMoves_append _ _ _ _ _ step26_28
  apply applyMoves_append _ _ _ _ _ step26_29
  apply applyMoves_append _ _ _ _ _ step26_30
  apply applyMoves_append _ _ _ _ _ step26_31
  apply applyMoves_append _ _ _ _ _ step26_32
  apply applyMoves_append _ _ _ _ _ step26_33
  apply applyMoves_append _ _ _ _ _ step26_34
  apply applyMoves_append _ _ _ _ _ step26_35
  apply applyMoves_append _ _ _ _ _ step26_36
  apply applyMoves_append _ _ _ _ _ step26_37
  apply applyMoves_append _ _ _ _ _ step26_38
  apply applyMoves_append _ _ _ _ _ step26_39
  apply applyMoves_append _ _ _ _ _ step26_40
  apply applyMoves_append _ _ _ _ _ step26_41
  apply applyMoves_append _ _ _ _ _ step26_42
  apply applyMoves_append _ _ _ _ _ step26_43
  apply applyMoves_append _ _ _ _ _ step26_44
  apply applyMoves_append _ _ _ _ _ step26_45
  apply applyMoves_append _ _ _ _ _ step26_46
  apply applyMoves_append _ _ _ _ _ step26_47
  apply applyMoves_append _ _ _ _ _ step26_48
  apply applyMoves_append _ _ _ _ _ step26_49
  apply applyMoves_append _ _ _ _ _ step26_50
  apply applyMoves_append _ _ _ _ _ step26_51
  apply applyMoves_append _ _ _ _ _ step26_52
  apply applyMoves_append _ _ _ _ _ step26_53
  apply applyMoves_append _ _ _ _ _ step26_54
  exact step26_55

/-- Exact value OEIS A013927(26) = 442: constructive witness plus Winkler lower bound. -/
theorem exact_a_26 :
    (∃ seq, ReachesGoal 26 seq ∧ seq.length = 442) ∧
    (∀ seq, ReachesGoal 26 seq → 442 ≤ seq.length) := by
  constructor
  · exact ⟨witness26, witness26_reaches, witness26_length⟩
  · intro seq h
    have hlb := winkler_lower_bound 26 (by decide) seq h
    omega

end A013927
