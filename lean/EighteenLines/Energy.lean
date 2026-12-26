import EighteenLines.Scalar

namespace EighteenLines
set_option maxHeartbeats 1500000
open Finset

abbrev V := Fin 5 → ℝ
abbrev W := Fin 14 → ℝ

def dot (x y : V) : ℝ := ∑ i, x i * y i
noncomputable def wt : W := ![1/2,1/6,1/12,1/20,2,2,2,2,2,2,2,2,2,2]
def liftV (x : V) : W :=
  ![x 0 ^ 2 - 1 * x 1 ^ 2, x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2,
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 3 * x 3 ^ 2,
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 4 * x 4 ^ 2,
    x 0 * x 1, x 0 * x 2, x 0 * x 3, x 0 * x 4, x 1 * x 2, x 1 * x 3, x 1 * x 4,
    x 2 * x 3, x 2 * x 4, x 3 * x 4]
noncomputable def ip (x y : W) : ℝ := ∑ a, wt a * x a * y a
noncomputable def f (t : ℝ) : ℝ := t ^ 4 - t ^ 2 / 4

theorem dot_comm (x y : V) : dot x y = dot y x := by
  unfold dot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem lift_id (x y : V) :
    ip (liftV x) (liftV y) = dot x y ^ 2 - dot x x * dot y y / 5 := by
  simp [ip, wt, liftV, dot, Fin.sum_univ_succ]
  ring

theorem wpos (a : Fin 14) : 0 < wt a := by
  fin_cases a <;> norm_num [wt]

theorem ip_self_nonneg (x : W) : 0 ≤ ip x x :=
  Finset.sum_nonneg fun a _ => by
    have := (wpos a).le
    have : 0 ≤ wt a * (x a * x a) := mul_nonneg this (mul_self_nonneg _)
    linarith [show wt a * x a * x a = wt a * (x a * x a) by ring]

/-- Weighted Cauchy-Schwarz. -/
theorem ip_cs (x y : W) : ip x y ^ 2 ≤ ip x x * ip y y := by
  unfold ip
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro a _; have := (wpos a).le; nlinarith [mul_self_nonneg (x a)]
  · intro a _; have := (wpos a).le; nlinarith [mul_self_nonneg (y a)]
  · intro a _; exact le_of_eq (by ring)

theorem ip_sum_right {ι : Type*} [Fintype ι] (x : W) (L : ι → W) :
    ip x (fun a => ∑ i, L i a) = ∑ i, ip x (L i) := by
  unfold ip; simp only [Finset.mul_sum]; exact Finset.sum_comm

theorem ip_sum_left {ι : Type*} [Fintype ι] (L : ι → W) (y : W) :
    ip (fun a => ∑ i, L i a) y = ∑ i, ip (L i) y := by
  unfold ip; simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_comm

theorem ip_add_left (x z y : W) : ip (fun a => x a + z a) y = ip x y + ip z y := by
  unfold ip; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring

theorem ip_add_right (x y z : W) : ip x (fun a => y a + z a) = ip x y + ip x z := by
  unfold ip; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring

/-- The sum of squared Gram entries is at least the squared trace over the dimension 14. -/
theorem gram_bound {ι : Type*} [Fintype ι] (L : ι → W) :
    (∑ i, ip (L i) (L i)) ^ 2 / 14 ≤ ∑ i, ∑ j, ip (L i) (L j) ^ 2 := by
  set z : Fin 14 → ℝ := fun a => wt a * ∑ i, L i a * L i a
  have hz : ∑ i, ip (L i) (L i) = ∑ a, z a := by
    simp only [z, ip, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  have expand : ∑ i, ∑ j, ip (L i) (L j) ^ 2 =
      ∑ a, ∑ b, wt a * wt b * (∑ i, L i a * L i b) ^ 2 := by
    have lhs : ∀ i j, ip (L i) (L j) ^ 2 =
        ∑ a, ∑ b, wt a * wt b * (L i a * L i b) * (L j a * L j b) := by
      intro i j; unfold ip; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have rhs : ∀ a b, wt a * wt b * (∑ i, L i a * L i b) ^ 2 =
        ∑ i, ∑ j, wt a * wt b * (L i a * L i b) * (L j a * L j b) := by
      intro a b; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [lhs, rhs]
    calc (∑ i, ∑ j, ∑ a, ∑ b, wt a * wt b * (L i a * L i b) * (L j a * L j b))
        = ∑ i, ∑ a, ∑ b, ∑ j, wt a * wt b * (L i a * L i b) * (L j a * L j b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i, ∑ j, wt a * wt b * (L i a * L i b) * (L j a * L j b) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have diag : ∑ a, z a ^ 2 ≤ ∑ a, ∑ b, wt a * wt b * (∑ i, L i a * L i b) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have h := Finset.single_le_sum (f := fun b => wt a * wt b * (∑ i, L i a * L i b) ^ 2)
      (fun b _ => mul_nonneg (mul_nonneg (wpos a).le (wpos b).le) (sq_nonneg _)) (Finset.mem_univ a)
    refine le_trans (le_of_eq ?_) h
    simp only [z]; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at cs
  rw [hz, expand]
  have : (∑ a, z a) ^ 2 / 14 ≤ ∑ a, z a ^ 2 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 14)]; push_cast at cs; linarith
  linarith

/-- Lower bound on the energy of any family of unit vectors in dimension five. -/
theorem lower {ι : Type*} [Fintype ι] (v : ι → V) (hv : ∀ i, dot (v i) (v i) = 1) :
    (4/5 * (Fintype.card ι : ℝ)) ^ 2 / 14 - (Fintype.card ι : ℝ) ^ 2 / 100
      + 3/20 * ip (fun a => ∑ i, liftV (v i) a) (fun a => ∑ i, liftV (v i) a)
      ≤ ∑ i, ∑ j, f (dot (v i) (v j)) := by
  have hg : ∀ i j, f (dot (v i) (v j)) =
      ip (liftV (v i)) (liftV (v j)) ^ 2 + 3/20 * ip (liftV (v i)) (liftV (v j)) - 1/100 := by
    intro i j; rw [lift_id, hv, hv]; unfold f; ring
  have tr : ∑ i, ip (liftV (v i)) (liftV (v i)) = 4/5 * (Fintype.card ι : ℝ) := by
    simp [lift_id, hv]; ring
  have hh : ip (fun a => ∑ i, liftV (v i) a) (fun a => ∑ i, liftV (v i) a)
      = ∑ i, ∑ j, ip (liftV (v i)) (liftV (v j)) := by
    rw [ip_sum_left]; exact Finset.sum_congr rfl fun i _ => ip_sum_right _ _
  have gb := gram_bound (fun i => liftV (v i))
  simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [hh]; rw [tr] at gb
  nlinarith [gb]

end EighteenLines
