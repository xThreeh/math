import HamiltonSquares.Product
import HamiltonSquares.Family9
import HamiltonSquares.Family13
import HamiltonSquares.Family17
import HamiltonSquares.Family25
import HamiltonSquares.Family29
import HamiltonSquares.Family37

namespace HamiltonSquares

/-! # The products, for the six certificates with four levels

`Cert.prod` turns every good order `n ≥ 11` prime to `m` into a partition of `K_{mn}`, and
`Cert.good` makes `mn` good again when the certificate has the straight squares of slope `a` at
step 1 and of slope `4a` at step 4. The certificates for 13, 17, 29 and 37 have them. -/

theorem sqDec_9_good {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 9) : SqDec (9 * n) :=
  cert9.prod hg h11 hq
theorem sqDec_13_good {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 13) : SqDec (13 * n) :=
  cert13.prod hg h11 hq
theorem sqDec_17_good {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 17) : SqDec (17 * n) :=
  cert17.prod hg h11 hq
theorem sqDec_25_good {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 25) : SqDec (25 * n) :=
  cert25.prod hg h11 hq
theorem sqDec_29_good {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 29) : SqDec (29 * n) :=
  cert29.prod hg h11 hq
theorem sqDec_37_good {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 37) : SqDec (37 * n) :=
  cert37.prod hg h11 hq

theorem good_13_mul {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 13) : Good (13 * n) :=
  cert13.good (a := 8) (f1 := ![8]) (f4 := ![6]) (by decide)
    (by unfold one13; exact List.mem_cons_self)
    (fun i => (Matrix.cons_val_fin_one _ _ i).trans (by decide))
    (by unfold four13; exact List.mem_cons_self)
    (fun i => (Matrix.cons_val_fin_one _ _ i).trans (by decide)) hg h11 hq
theorem good_17_mul {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 17) : Good (17 * n) :=
  cert17.good (a := 16) (f1 := ![16]) (f4 := ![13]) (by decide)
    (by unfold one17; exact List.mem_cons_self)
    (fun i => (Matrix.cons_val_fin_one _ _ i).trans (by decide))
    (by unfold four17; exact List.mem_cons_self)
    (fun i => (Matrix.cons_val_fin_one _ _ i).trans (by decide)) hg h11 hq
theorem good_29_mul {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 29) : Good (29 * n) :=
  cert29.good (a := 24) (f1 := ![24]) (f4 := ![9]) (by decide)
    (by unfold one29; exact List.mem_cons_self)
    (fun i => (Matrix.cons_val_fin_one _ _ i).trans (by decide))
    (by unfold four29; exact List.mem_cons_self)
    (fun i => (Matrix.cons_val_fin_one _ _ i).trans (by decide)) hg h11 hq
theorem good_37_mul {n : ℕ} (hg : Good n) (h11 : 11 ≤ n) (hq : n.Coprime 37) : Good (37 * n) :=
  cert37.good (a := 23) (f1 := ![23]) (f4 := ![18]) (by decide)
    (by unfold one37; exact List.mem_cons_self)
    (fun i => (Matrix.cons_val_fin_one _ _ i).trans (by decide))
    (by unfold four37; exact List.mem_cons_self)
    (fun i => (Matrix.cons_val_fin_one _ _ i).trans (by decide)) hg h11 hq

theorem good_13 : Good 13 :=
  good_prime (by norm_num) (by norm_num)
    (by rw [(orderOf_eq_iff (by norm_num)).2 (⟨by decide, by decide⟩ :
      (2 : ZMod 13) ^ 12 = 1 ∧ ∀ k < 12, 0 < k → (2 : ZMod 13) ^ k ≠ 1)]; norm_num)
theorem good_29 : Good 29 :=
  good_prime (by norm_num) (by norm_num)
    (by rw [(orderOf_eq_iff (by norm_num)).2 (⟨by decide, by decide⟩ :
      (2 : ZMod 29) ^ 28 = 1 ∧ ∀ k < 28, 0 < k → (2 : ZMod 29) ^ k ≠ 1)]; norm_num)

/-- The two examples of the notes: `K_6409`, `6409 = 13 · 17 · 29`, and `K_1989`,
`1989 = 9 · 17 · 13`. -/
theorem sqDec_6409 : SqDec 6409 :=
  sqDec_13_good (good_17_mul good_29 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
theorem sqDec_1989 : SqDec 1989 :=
  sqDec_9_good (good_17_mul good_13 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_6409
open HamiltonSquares in
#print axioms good_37_mul
