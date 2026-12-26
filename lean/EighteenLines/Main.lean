import EighteenLines.Energy

namespace EighteenLines
set_option maxHeartbeats 1500000
open Finset

theorem dot_lin (x e1 e2 : V) (a b : ℝ) :
    dot x (fun c => a * e1 c + b * e2 c) = a * dot x e1 + b * dot x e2 := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem lin_dot (y e1 e2 : V) (a b : ℝ) :
    dot (fun c => a * e1 c + b * e2 c) y = a * dot e1 y + b * dot e2 y := by
  rw [dot_comm, dot_lin, dot_comm y, dot_comm y]

theorem f_nonpos {t : ℝ} (h : |t| ≤ 1/2) : f t ≤ 0 := by
  have h2 : t ^ 2 ≤ 1/4 := by
    have := sq_abs t; nlinarith [abs_nonneg t]
  unfold f; nlinarith [sq_nonneg t]

section Plane
variable (x : Fin 18 → V) (e1 e2 : V) (r : ℝ)

noncomputable def ca : Fin 3 → ℝ := ![1, 1/2, -1/2]
noncomputable def sb (r : ℝ) : Fin 3 → ℝ := ![0, r/2, r/2]
noncomputable def newv (k : Fin 3) : V := fun c => ca k * e1 c + sb r k * e2 c
noncomputable def fam : Fin 18 ⊕ Fin 3 → V
  | Sum.inl i => x i
  | Sum.inr k => newv e1 e2 r k
noncomputable def pr (i : Fin 18) : ℝ := dot (x i) e1 ^ 2 + dot (x i) e2 ^ 2

theorem dot_newv (y : V) (k : Fin 3) :
    dot y (newv e1 e2 r k) = ca k * dot y e1 + sb r k * dot y e2 := by
  unfold newv; exact dot_lin _ _ _ _ _

theorem newv_dot (y : V) (k : Fin 3) :
    dot (newv e1 e2 r k) y = ca k * dot e1 y + sb r k * dot e2 y := by
  unfold newv; exact lin_dot _ _ _ _ _

theorem ca0 : ca 0 = 1 := rfl
theorem ca1 : ca 1 = 1/2 := rfl
theorem ca2 : ca 2 = -1/2 := rfl
theorem sb0 : sb r 0 = 0 := rfl
theorem sb1 : sb r 1 = r/2 := rfl
theorem sb2 : sb r 2 = r/2 := rfl

theorem upper (hx : ∀ i, dot (x i) (x i) = 1)
    (hxx : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ 1/2)
    (h11 : dot e1 e1 = 1) (h22 : dot e2 e2 = 1) (h12 : dot e1 e2 = 0) (hr : r ^ 2 = 3) :
    ∑ a, ∑ b, f (dot (fam x e1 e2 r a) (fam x e1 e2 r b))
      ≤ 63/4 + 3/4 * ∑ i, (3 * pr x e1 e2 i ^ 2 - pr x e1 e2 i) := by
  have h21 : dot e2 e1 = 0 := by rw [dot_comm]; exact h12
  have old : ∀ i j, f (dot (x i) (x j)) ≤ if i = j then 3/4 else 0 := by
    intro i j; split_ifs with h
    · subst h; rw [hx]; norm_num [f]
    · exact f_nonpos (hxx i j h)
  have oldsum : ∑ i, ∑ j, f (dot (x i) (x j)) ≤ 27/2 := by
    calc _ ≤ ∑ i : Fin 18, ∑ j : Fin 18, (if i = j then (3/4 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => old i j
      _ = 27/2 := by simp; norm_num
  have cross : ∀ i, ∑ k, f (dot (x i) (newv e1 e2 r k))
      = 9/8 * pr x e1 e2 i ^ 2 - 3/8 * pr x e1 e2 i := by
    intro i; simp only [dot_newv, pr, Fin.sum_univ_three, ca0, ca1, ca2, sb0, sb1, sb2]
    unfold f
    set α := dot (x i) e1; set β := dot (x i) e2
    linear_combination (β ^ 2 * (6 * α ^ 2 + β ^ 2 * r ^ 2 + 3 * β ^ 2 - 1) / 8) * hr
  have cross' : ∀ i, ∑ k, f (dot (newv e1 e2 r k) (x i))
      = 9/8 * pr x e1 e2 i ^ 2 - 3/8 * pr x e1 e2 i := by
    intro i; rw [← cross]; exact Finset.sum_congr rfl fun k _ => by rw [dot_comm]
  have nn : ∑ k, ∑ l, f (dot (newv e1 e2 r k) (newv e1 e2 r l)) = 9/4 := by
    simp only [dot_newv, newv_dot, h11, h22, h12, h21, Fin.sum_univ_three,
      ca0, ca1, ca2, sb0, sb1, sb2]
    unfold f
    linear_combination (r^6/64 + 3*r^4/64 + 11*r^2/64 + 33/64) * hr
  simp only [Fintype.sum_sum_type, fam, Finset.sum_add_distrib]
  rw [nn]
  have e1' : ∑ i, ∑ k, f (dot (x i) (newv e1 e2 r k))
      = ∑ i, (9/8 * pr x e1 e2 i ^ 2 - 3/8 * pr x e1 e2 i) := Finset.sum_congr rfl fun i _ => cross i
  have e2' : ∑ k, ∑ i, f (dot (newv e1 e2 r k) (x i))
      = ∑ i, (9/8 * pr x e1 e2 i ^ 2 - 3/8 * pr x e1 e2 i) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => cross' i
  rw [e1', e2']
  have : 3/4 * ∑ i, (3 * pr x e1 e2 i ^ 2 - pr x e1 e2 i)
      = ∑ i, (9/8 * pr x e1 e2 i ^ 2 - 3/8 * pr x e1 e2 i)
        + ∑ i, (9/8 * pr x e1 e2 i ^ 2 - 3/8 * pr x e1 e2 i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; linarith [oldsum]

end Plane

/-- **Eighteen lines and a plane.** If eighteen unit vectors in `ℝ⁵` have pairwise
inner products of absolute value at most `1/2`, then every 2-plane spanned by an
orthonormal pair `e1, e2` receives a projection of squared length above `2500/7499`
from one of them. -/
theorem eighteen_lines_plane (x : Fin 18 → V) (hx : ∀ i, dot (x i) (x i) = 1)
    (hxx : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ 1/2) (e1 e2 : V)
    (h11 : dot e1 e1 = 1) (h22 : dot e2 e2 = 1) (h12 : dot e1 e2 = 0) :
    ∃ i, cap < dot (x i) e1 ^ 2 + dot (x i) e2 ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h21 : dot e2 e1 = 0 := by rw [dot_comm]; exact h12
  set r := Real.sqrt 3 with hrdef
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have csq : ∀ k : Fin 3, ca k ^ 2 + sb r k ^ 2 = 1 := by
    intro k; fin_cases k <;> simp [ca, sb] <;> nlinarith [hr]
  have hunit : ∀ a, dot (fam x e1 e2 r a) (fam x e1 e2 r a) = 1 := by
    intro a; cases a with
    | inl i => exact hx i
    | inr k =>
      simp only [fam]; rw [newv_dot, dot_newv, dot_newv, h11, h12, h21, h22]
      linear_combination csq k
  have L := lower (fam x e1 e2 r) hunit
  have U := upper x e1 e2 r hx hxx h11 h22 h12 hr
  have card : (Fintype.card (Fin 18 ⊕ Fin 3) : ℝ) = 21 := by simp
  rw [card] at L
  set H : W := fun a => ∑ b, liftV (fam x e1 e2 r b) a with hH
  set T := ∑ i, (3 * pr x e1 e2 i ^ 2 - pr x e1 e2 i) with hT
  have HH : ip H H ≤ 5 * T := by nlinarith [L, U]
  set M : W := fun a => liftV e1 a + liftV e2 a with hM
  have MM : ip M M = 6/5 := by
    rw [hM, ip_add_left, ip_add_right, ip_add_right, lift_id, lift_id, lift_id, lift_id,
      h11, h22, h12, h21]
    norm_num
  have each : ∀ b, ip M (liftV (fam x e1 e2 r b))
      = dot e1 (fam x e1 e2 r b) ^ 2 + dot e2 (fam x e1 e2 r b) ^ 2 - 2/5 := by
    intro b; rw [hM, ip_add_left, lift_id, lift_id, hunit, h11, h22]; ring
  have MH : ip M H = ∑ i, pr x e1 e2 i - 27/5 := by
    have hn : ∀ k, dot e1 (newv e1 e2 r k) ^ 2 + dot e2 (newv e1 e2 r k) ^ 2 - 2/5 = 3/5 := by
      intro k; rw [dot_newv, dot_newv, h11, h12, h21, h22]; linear_combination csq k
    have a1 : ∀ i, ip M (liftV (fam x e1 e2 r (Sum.inl i))) = pr x e1 e2 i - 2/5 := by
      intro i; rw [each]; simp only [fam, pr]; rw [dot_comm e1, dot_comm e2]
    have a2 : ∀ k, ip M (liftV (fam x e1 e2 r (Sum.inr k))) = 3/5 := by
      intro k; rw [each]; exact hn k
    rw [hH, ip_sum_right, Fintype.sum_sum_type, Finset.sum_congr rfl (fun i _ => a1 i),
      Finset.sum_congr rfl (fun k _ => a2 k), Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have cs := ip_cs M H
  rw [MM, MH] at cs
  have key : (∑ i, pr x e1 e2 i - 27/5) ^ 2 ≤ 6 * T := by nlinarith [cs, HH]
  have po := plane_obstruction (List.ofFn (pr x e1 e2))
    (by
      intro y hy
      rw [List.mem_ofFn] at hy
      obtain ⟨i, rfl⟩ := hy
      exact ⟨by unfold pr; positivity, hcon i⟩)
    (by simp)
  rw [List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at po
  have : (∑ i, (term ∘ pr x e1 e2) i) = T := by
    rw [hT]; exact Finset.sum_congr rfl fun i _ => by simp [term]
  rw [this] at po
  linarith

end EighteenLines
