import HamiltonSquares.Blowup

open Equiv Finset

namespace HamiltonSquares

/-- One step: from `n` points to `13 n` points. -/
theorem Dec.mul13 {V : Type*} [Fintype V] (h : Dec V) (h9 : 9 ≤ Fintype.card V) :
    Dec (V × ZMod 13) := by
  obtain ⟨k, S, hk, ht, hc⟩ := h
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  rw [hn] at hk h9
  have : NeZero n := ⟨by omega⟩
  choose e he using fun i => (ht i).coord (n := n) (by omega) hn
  obtain ⟨F, hF, cF⟩ := full (n := n) ⟨2 * (k + 1), by omega⟩ h9
  obtain ⟨H, hH, cH⟩ := hollow (n := n) (by omega)
  let E : Fin (k + 1) → ZMod n × ZMod 13 ≃ V × ZMod 13 := fun i => (e i).prodCongr (Equiv.refl _)
  let I := (ZMod 13 ⊕ ZMod 3) ⊕ (Fin k × ZMod 13)
  let T : I → Perm (V × ZMod 13) := Sum.elim (fun a => (E 0).permCongr (F a))
    (fun p => (E p.1.succ).permCongr (H p.2))
  have hI : Fintype.card I = 16 + k * 13 := by simp [I]
  -- a pair at distance 1 or 2 in cycle `i` of the small decomposition
  have key : ∀ i (u v : V) (y y' : ZMod 13), (S i u = v ∨ S i (S i u) = v) →
      ∃ a, Near (T a) (u, y) (v, y') := by
    intro i u v y y' h
    have hv : v = e i ((e i).symm u + 1) ∨ v = e i ((e i).symm u + 2) := by
      rcases h with h | h
      · left; rw [he, Equiv.apply_symm_apply, h]
      · right
        rw [show (e i).symm u + 2 = (e i).symm u + 1 + 1 from by ring, he, he,
          Equiv.apply_symm_apply, h]
    induction i using Fin.cases with
    | zero =>
      obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := cF ((e 0).symm u) y y'
      rcases hv with hv | hv
      · exact ⟨Sum.inl a, Near.conj (E 0) (by simpa [E, hv] using ha)⟩
      · exact ⟨Sum.inl b, Near.conj (E 0) (by simpa [E, hv] using hb)⟩
    | succ i =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := cH ((e i.succ).symm u) y y'
      rcases hv with hv | hv
      · exact ⟨Sum.inr (i, a), Near.conj (E i.succ) (by simpa [E, hv] using ha)⟩
      · exact ⟨Sum.inr (i, b), Near.conj (E i.succ) (by simpa [E, hv] using hb)⟩
  have cov : ∀ u v : V × ZMod 13, u ≠ v → ∃ a, Near (T a) u v := by
    rintro ⟨u, y⟩ ⟨v, y'⟩ huv
    by_cases h : u = v
    · subst h
      obtain ⟨a, ha⟩ := (cF ((e 0).symm u) y y').1 (fun hy => huv (by rw [hy]))
      exact ⟨Sum.inl a, Near.conj (E 0) (by simpa [E] using ha)⟩
    · obtain ⟨i, hi⟩ := hc u v h
      rcases hi with hi | hi | hi | hi
      · exact key i u v y y' (Or.inl hi)
      · exact key i u v y y' (Or.inr hi)
      · obtain ⟨a, ha⟩ := key i v u y' y (Or.inl hi); exact ⟨a, ha.symm⟩
      · obtain ⟨a, ha⟩ := key i v u y' y (Or.inr hi); exact ⟨a, ha.symm⟩
  have tr : ∀ a, Trans (T a) := by
    rintro (a | p)
    · exact (hF a).conj _
    · exact (hH p.2).conj _
  let q := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => T (q i), ?_, fun i => tr _, fun u v huv => ?_⟩
  · rw [hI, Fintype.card_prod, hn, ZMod.card]; omega
  · obtain ⟨a, ha⟩ := cov u v huv
    exact ⟨q.symm a, by simpa using ha⟩

/-! ### The two forms of the definition agree -/

theorem Dec.sqDec {N : ℕ} [NeZero N] (h5 : 5 ≤ N) {V : Type*} [Fintype V] (hV : Fintype.card V = N)
    (h : Dec V) : SqDec N := by
  classical
  obtain ⟨k, S, hk, ht, hc⟩ := h
  choose e he using fun i => (ht i).coord (n := N) (by omega) hV
  let g : V ≃ ZMod N := Fintype.equivOfCardEq (by rw [hV, ZMod.card])
  let h : Fin k → ZMod N → ZMod N := fun i x => g (e i x)
  let f : Fin k × ZMod N × Fin 2 → Sym2 (ZMod N) :=
    fun p => s(h p.1 p.2.1, h p.1 (p.2.1 + 1 + (p.2.2.val : ZMod N)))
  let D : Finset (Sym2 (ZMod N)) := univ.filter fun z => ¬ z.IsDiag
  have hD : D.card = N.choose 2 := by
    have := Sym2.card_subtype_not_diag (α := ZMod N)
    rw [ZMod.card, Fintype.card_subtype] at this
    exact this
  have sub : D ⊆ univ.image f := by
    intro z
    induction z using Sym2.ind with
    | _ a b =>
    intro hz
    have hab : a ≠ b := by simpa [D] using hz
    have key : ∀ i (u v : V), (S i u = v ∨ S i (S i u) = v) → ∃ p, f p = s(g u, g v) := by
      intro i u v hh
      rcases hh with hh | hh
      · refine ⟨(i, (e i).symm u, 0), ?_⟩
        simp [f, h, he, hh]
      · refine ⟨(i, (e i).symm u, 1), ?_⟩
        simp [f, h, he, hh]
    obtain ⟨i, hi⟩ := hc (g.symm a) (g.symm b) (fun e => hab (g.symm.injective e))
    have : ∃ p, f p = s(a, b) := by
      rcases hi with hi | hi | hi | hi
      · simpa using key i _ _ (Or.inl hi)
      · simpa using key i _ _ (Or.inr hi)
      · rw [Sym2.eq_swap]; simpa using key i _ _ (Or.inl hi)
      · rw [Sym2.eq_swap]; simpa using key i _ _ (Or.inr hi)
    simpa using this
  have hN : N.choose 2 = k * (N * 2) := by
    rw [hV] at hk
    rw [Nat.choose_two_right, ← hk, Nat.add_sub_cancel]
    exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  have cardU : (univ : Finset (Fin k × ZMod N × Fin 2)).card = k * (N * 2) := by
    simp [ZMod.card]
  have inj : Function.Injective f := by
    have h1 : (univ.image f).card = (univ : Finset (Fin k × ZMod N × Fin 2)).card := by
      refine le_antisymm card_image_le ?_
      rw [cardU, ← hN, ← hD]
      exact card_le_card sub
    have := card_image_iff.1 h1
    simpa using this
  refine ⟨k, h, fun i => g.bijective.comp (e i).bijective, fun a b hab => ?_⟩
  have : s(a, b) ∈ univ.image f := sub (by simpa [D] using hab)
  obtain ⟨p, -, hp⟩ := mem_image.1 this
  exact ⟨p, hp, fun p' hp' => inj (hp'.trans hp.symm)⟩

theorem SqDec.dec {N : ℕ} [NeZero N] (h5 : 5 ≤ N) (H : SqDec N) : Dec (ZMod N) := by
  classical
  obtain ⟨k, h, hb, hu⟩ := H
  let f : Fin k × ZMod N × Fin 2 → Sym2 (ZMod N) :=
    fun p => s(h p.1 p.2.1, h p.1 (p.2.1 + 1 + (p.2.2.val : ZMod N)))
  let D : Finset (Sym2 (ZMod N)) := univ.filter fun z => ¬ z.IsDiag
  have hD : D.card = N.choose 2 := by
    have := Sym2.card_subtype_not_diag (α := ZMod N)
    rw [ZMod.card, Fintype.card_subtype] at this
    exact this
  have h1 : (1 : ZMod N) ≠ 0 := by
    intro e
    have : ((1 : ℕ) : ZMod N) = 0 := by simpa using e
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 this)
    omega
  have h2 : (1 : ZMod N) + 1 ≠ 0 := by
    intro e
    have : ((2 : ℕ) : ZMod N) = 0 := by push_cast; rw [← e]; norm_num
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 this)
    omega
  have nd : ∀ p, f p ∈ D := by
    rintro ⟨i, x, b⟩
    simp only [f, D, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff]
    intro e
    have e' := (hb i).1 e
    fin_cases b
    · exact h1 (by simpa using e')
    · exact h2 (by simpa [add_assoc] using e')
  have hk : k * (N * 2) = N.choose 2 := by
    rw [← hD]
    have : (univ : Finset (Fin k × ZMod N × Fin 2)).card = D.card := by
      refine card_bij (fun p _ => f p) (fun p _ => nd p) ?_ ?_
      · intro p _ p' _ hpp
        have hp := nd p
        revert hp hpp
        generalize hz : f p = z
        induction z using Sym2.ind with
        | _ a b =>
        intro hpp hp
        have hab : a ≠ b := by simpa [D] using hp
        exact (hu a b hab).unique hz hpp.symm
      · intro z
        induction z using Sym2.ind with
        | _ a b =>
        intro hz
        have hab : a ≠ b := by simpa [D] using hz
        obtain ⟨p, hp, -⟩ := hu a b hab
        exact ⟨p, mem_univ _, hp⟩
    rw [← this]; simp [ZMod.card]
  have hk' : 4 * k + 1 = N := by
    have e := Nat.triangle_succ (N - 1)
    rw [Nat.choose_two_right] at hk
    have ev : 2 ∣ N * (N - 1) := (Nat.even_mul_pred_self N).two_dvd
    have : N * (4 * k) = N * (N - 1) := by
      obtain ⟨w, hw⟩ := ev
      rw [hw, Nat.mul_div_cancel_left _ (by norm_num)] at hk
      rw [hw, ← hk]; ring
    have := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega
  let q : Fin k → ZMod N ≃ ZMod N := fun i => Equiv.ofBijective (h i) (hb i)
  let S : Fin k → Perm (ZMod N) := fun i => (q i).permCongr (Equiv.addRight 1)
  have hS : ∀ i x, S i (h i x) = h i (x + 1) := by
    intro i x
    have : (q i).symm (h i x) = x := (q i).symm_apply_apply x
    simp only [S, Equiv.permCongr_apply, this]
    rfl
  refine ⟨k, S, by rw [ZMod.card, hk'], fun i => Trans.conj ?_ _, fun u v huv => ?_⟩
  · intro u v
    refine ⟨(v - u).val, ?_⟩
    have : ∀ j : ℕ, ((Equiv.addRight (1 : ZMod N)) ^ j) u = u + j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Perm.mul_apply, ih]; simp [add_assoc]
    rw [this]; simp
  · obtain ⟨⟨i, x, b⟩, hp, -⟩ := hu u v huv
    refine ⟨i, ?_⟩
    have hb' : S i (h i x) = h i (x + 1 + (b.val : ZMod N)) ∨
        S i (S i (h i x)) = h i (x + 1 + (b.val : ZMod N)) := by
      fin_cases b
      · left; rw [hS]; simp
      · right; rw [hS, hS]; simp
    simp only [Sym2.eq_iff] at hp
    unfold Near
    rcases hp with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r, r'] at hb' <;> tauto

/-- **Theorem.** If `K_n` splits into squares of Hamilton cycles and `n ≥ 9`, so does `K_{13n}`. -/
theorem sqDec_mul13 {n : ℕ} (h9 : 9 ≤ n) (h : SqDec n) : SqDec (13 * n) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (13 * n) := ⟨by omega⟩
  refine Dec.sqDec (V := ZMod n × ZMod 13) (by omega) (by simp [ZMod.card, mul_comm]) ?_
  exact (h.dec (by omega)).mul13 (by rw [ZMod.card]; exact h9)

theorem sqDec_mul13_pow {n : ℕ} (h9 : 9 ≤ n) (h : SqDec n) (r : ℕ) : SqDec (13 ^ r * n) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ', mul_assoc]
    exact sqDec_mul13 (h9.trans (Nat.le_mul_of_pos_left _ (by positivity))) ih

def seed13 : Fin 3 → ZMod 13 := (![1, 3, 4] : Fin 3 → Fin 13)

/-- `K_13`: the orders `0, a, 2a, ...` for `a = 1, 3, 4`. -/
theorem sqDec_13 : SqDec 13 := by
  refine Dec.sqDec (V := ZMod 13) (by norm_num) (ZMod.card 13)
    ⟨3, fun i => Equiv.addRight (seed13 i), by decide, ?_, ?_⟩
  · intro i u v
    have : ∀ (a : ZMod 13) (j : ℕ), ((Equiv.addRight a) ^ j) u = u + j * a := by
      intro a j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Perm.mul_apply, ih]; simp; ring
    have ha : ∀ i, seed13 i ≠ 0 := by decide
    refine ⟨((v - u) / (seed13 i)).val, ?_⟩
    rw [this, ZMod.natCast_zmod_val, div_mul_cancel₀ _ (ha i)]; ring
  · unfold Near; decide +kernel

/-- **Corollary.** Every power of 13 works, so infinitely many composite orders do. -/
theorem sqDec_13_pow (r : ℕ) : SqDec (13 ^ (r + 1)) := by
  rw [pow_succ]; exact sqDec_mul13_pow (by norm_num) sqDec_13 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_mul13
open HamiltonSquares in
#print axioms sqDec_13_pow
