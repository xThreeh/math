import EighteenLines.Main

namespace EighteenLines
open Finset

/-- Eighteen of the twenty lines of the root system `D₅`, with entries `0` and `±1`. The two that are missing are
spanned by `(1,0,1,0,0)` and `(0,1,0,-1,0)`. -/
def roots : Fin 18 → Fin 5 → ℤ :=
  ![![1,1,0,0,0], ![1,-1,0,0,0], ![1,0,-1,0,0], ![1,0,0,1,0], ![1,0,0,-1,0], ![1,0,0,0,1],
    ![1,0,0,0,-1], ![0,1,1,0,0], ![0,1,-1,0,0], ![0,1,0,1,0], ![0,1,0,0,1], ![0,1,0,0,-1],
    ![0,0,1,1,0], ![0,0,1,-1,0], ![0,0,1,0,1], ![0,0,1,0,-1], ![0,0,0,1,1], ![0,0,0,1,-1]]

def first : Fin 5 → ℤ := ![0,1,0,-1,0]
def second : Fin 5 → ℤ := ![9,0,9,0,4]

def idot (x y : Fin 5 → ℤ) : ℤ := ∑ i, x i * y i

theorem dot_scaled (a b : ℝ) (x y : Fin 5 → ℤ) :
    dot (fun c => a * (x c : ℝ)) (fun c => b * (y c : ℝ)) = a * b * (idot x y : ℝ) := by
  unfold dot idot
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **The constant cannot reach `0.478`.** There are eighteen unit vectors with pairwise inner products of absolute
value at most `1/2` and a plane on which every projection has squared length at most `85/178`. -/
theorem constant_le : ∃ (x : Fin 18 → V) (e1 e2 : V), (∀ i, dot (x i) (x i) = 1) ∧
    (∀ i j, i ≠ j → |dot (x i) (x j)| ≤ 1/2) ∧ dot e1 e1 = 1 ∧ dot e2 e2 = 1 ∧ dot e1 e2 = 0 ∧
    ∀ i, dot (x i) e1 ^ 2 + dot (x i) e2 ^ 2 ≤ 85/178 := by
  have hr : (√(1/2) : ℝ) * √(1/2) = 1/2 := Real.mul_self_sqrt (by norm_num)
  have hq : (√(1/178) : ℝ) * √(1/178) = 1/178 := Real.mul_self_sqrt (by norm_num)
  set r : ℝ := √(1/2)
  set q : ℝ := √(1/178)
  refine ⟨fun i c => r * (roots i c : ℝ), fun c => r * (first c : ℝ), fun c => q * (second c : ℝ),
    fun i => ?_, fun i j h => ?_, ?_, ?_, ?_, fun i => ?_⟩
  · have h : idot (roots i) (roots i) = 2 := by revert i; decide
    rw [dot_scaled, hr, h]; norm_num
  · have h : |idot (roots i) (roots j)| ≤ 1 := by revert i j; decide
    have h' : |(idot (roots i) (roots j) : ℝ)| ≤ 1 := by exact_mod_cast h
    rw [dot_scaled, hr, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  · have h : idot first first = 2 := by decide
    rw [dot_scaled, hr, h]; norm_num
  · have h : idot second second = 178 := by decide
    rw [dot_scaled, hq, h]; norm_num
  · have h : idot first second = 0 := by decide
    rw [dot_scaled, h]; norm_num
  · have h : 89 * idot (roots i) first ^ 2 + idot (roots i) second ^ 2 ≤ 170 := by revert i; decide
    have h' : 89 * (idot (roots i) first : ℝ) ^ 2 + (idot (roots i) second : ℝ) ^ 2 ≤ 170 := by exact_mod_cast h
    rw [dot_scaled, dot_scaled, hr]
    have e : (r * q * (idot (roots i) second : ℝ)) ^ 2 = 1/356 * (idot (roots i) second : ℝ) ^ 2 := by
      calc _ = (r * r) * (q * q) * (idot (roots i) second : ℝ) ^ 2 := by ring
        _ = _ := by rw [hr, hq]; ring
    rw [e]
    linarith

end EighteenLines
