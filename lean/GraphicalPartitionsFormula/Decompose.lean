import GraphicalPartitionsFormula.Rows

/-!
# The decomposition at the Durfee square

A partition with Durfee square `d ≥ 1` is the rows below the square, a list `c` with parts at most `d`, and the list
`e` of `d` followed by the columns to the right of the square. The partition is `build d c e`, and it satisfies the
inequalities of Nash-Williams if and only if `Cond c e` (`nwl_build`). So the graphical partitions of `N` are counted
by `Pairs.Pf` (`card_nwl`).
-/

open Finset PartitionLists

set_option linter.unusedSimpArgs false

namespace GraphicalPartitionsFormula.Durfee

/-- The conditions on the side `d` and the two lists. -/
structure Valid (d : ℕ) (c e : List ℕ) : Prop where
  pos : 1 ≤ d
  cs : c.Pairwise (· ≥ ·)
  cp : ∀ x ∈ c, 0 < x
  ch : c.headD 0 ≤ d
  es : e.Pairwise (· ≥ ·)
  ep : ∀ x ∈ e, 0 < x
  eh : e.headD 0 = d

/-- The columns of the first `d` rows. -/
def top (d : ℕ) (e : List ℕ) : List ℕ := List.replicate (d - 1) d ++ e

/-- The partition with Durfee square `d`, rows `c` below it and columns `e` from the last of the square. -/
def build (d : ℕ) (c e : List ℕ) : List ℕ := conj (top d e) ++ c

section
variable {d : ℕ} {c e : List ℕ} (h : Valid d c e)
include h

theorem e_le : ∀ x ∈ e, x ≤ d := fun x hx => h.eh ▸ Pairs.le_head h.es hx

theorem c_le : ∀ x ∈ c, x ≤ d := fun x hx => (Pairs.le_head h.cs hx).trans h.ch

theorem top_sorted : (top d e).Pairwise (· ≥ ·) := by
  unfold top
  refine List.pairwise_append.2 ⟨?_, h.es, ?_⟩
  · exact List.pairwise_replicate.2 (Or.inr le_rfl)
  · intro a ha b hb
    rw [List.eq_of_mem_replicate ha]
    exact e_le h b hb

theorem top_pos : ∀ x ∈ top d e, 0 < x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · rw [List.eq_of_mem_replicate hx]; exact h.pos
  · exact h.ep x hx

theorem headD_top : (top d e).headD 0 = d := by
  unfold top
  rcases Nat.eq_zero_or_pos (d - 1) with h0 | h0
  · rw [h0]; simpa using h.eh
  · obtain ⟨j, hj⟩ : ∃ j, d - 1 = j + 1 := ⟨d - 2, by omega⟩
    rw [hj, List.replicate_succ]
    rfl

theorem length_conj_top : (conj (top d e)).length = d := by rw [length_conj, headD_top h]

theorem above_top {k : ℕ} (hk : k < d) : above (top d e) k = d - 1 + above e k := by
  rw [top, above_append, above_replicate, if_pos hk]

theorem above_e_pos {k : ℕ} (hk : k < d) : 0 < above e k := by
  rw [lt_above h.es 0 k, ← headD_eq_getD, h.eh]
  exact hk

theorem getD_build_lt {i : ℕ} (hi : i < d) : (build d c e).getD i 0 = d - 1 + above e i := by
  rw [build, List.getD_append _ _ _ _ (by rw [length_conj_top h]; exact hi), getD_conj (top_sorted h),
    above_top h hi]

theorem getD_build_ge {i : ℕ} (hi : d ≤ i) : (build d c e).getD i 0 = c.getD (i - d) 0 := by
  rw [build, List.getD_append_right _ _ _ _ (by rw [length_conj_top h]; exact hi), length_conj_top h]

theorem mem_conj_top {a : ℕ} (ha : a ∈ conj (top d e)) : ∃ k < d, a = d - 1 + above e k := by
  simp only [conj, List.mem_map, List.mem_range, headD_top h] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact ⟨k, hk, above_top h hk⟩

theorem build_sorted : (build d c e).Pairwise (· ≥ ·) := by
  unfold build
  refine List.pairwise_append.2 ⟨conj_sorted _, h.cs, ?_⟩
  intro a ha b hb
  obtain ⟨k, hk, rfl⟩ := mem_conj_top h ha
  have := above_e_pos h hk
  have := c_le h b hb
  omega

theorem build_pos : ∀ x ∈ build d c e, 0 < x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact conj_pos (top_sorted h) x hx
  · exact h.cp x hx

theorem sum_build : (build d c e).sum = d * (d - 1) + e.sum + c.sum := by
  rw [build, List.sum_append, sum_conj (top_sorted h), top, List.sum_append, List.sum_replicate, smul_eq_mul,
    Nat.mul_comm (d - 1)]

theorem lt_build (i : ℕ) : i < (build d c e).getD i 0 ↔ i < d := by
  by_cases hi : i < d
  · rw [getD_build_lt h hi]
    have := above_e_pos h hi
    constructor <;> intro <;> omega
  · rw [getD_build_ge h (by omega)]
    have := getD_le_head h.cs (i - d)
    have := h.ch
    constructor <;> intro <;> omega

theorem durf_build : durf (build d c e) = d :=
  eq_of_lt_iff fun i => by rw [lt_durf (build_sorted h), lt_build h]

theorem take_build : (build d c e).take d = conj (top d e) := by
  rw [build, List.take_left' (length_conj_top h)]

theorem drop_build : (build d c e).drop d = c := by
  rw [build, List.drop_left' (length_conj_top h)]

theorem conj_take_build : conj ((build d c e).take d) = top d e := by
  rw [take_build h, conj_conj (top_sorted h) (top_pos h)]

theorem drop_top : (top d e).drop (d - 1) = e := by
  rw [top, List.drop_left' (List.length_replicate ..)]

theorem above_build {k : ℕ} (hk : k < d) : above (build d c e) k = d + above c k := by
  rw [build, above_append]
  congr 1
  rw [above, List.countP_eq_length.2, length_conj_top h]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_conj_top h hx
  have := above_e_pos h hj
  simp only [decide_eq_true_eq]
  omega

theorem nwl_build : NWL (build d c e) ↔ Pairs.Cond c e := by
  rw [← prefix_iff_cond h.cs h.es (c_le h) (e_le h)]
  unfold NWL
  have key : ∀ i, i < d → ∑ k ∈ range (i + 1), ((above (build d c e) k : ℤ) - (build d c e).getD k 0 - 1) =
      ∑ k ∈ range (i + 1), (above c k : ℤ) - ∑ k ∈ range (i + 1), (above e k : ℤ) := by
    intro i hi
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < d := by have := mem_range.1 hk; omega
    rw [above_build h hk', getD_build_lt h hk', Nat.cast_add, Nat.cast_add, Nat.cast_sub h.pos]
    push_cast
    ring
  constructor
  · intro hn j hj
    cases j with
    | zero => simp
    | succ i =>
      have := hn i ((lt_build h i).2 (by omega))
      rw [key i (by omega), sub_nonneg] at this
      exact_mod_cast this
  · intro hp i hi
    have hi' := (lt_build h i).1 hi
    rw [key i hi', sub_nonneg]
    exact_mod_cast hp (i + 1) (by omega)

end

/-! ### From a partition to its two lists -/

theorem headD_drop (l : List ℕ) (n : ℕ) : (l.drop n).headD 0 = l.getD n 0 := by
  induction n generalizing l with
  | zero => rw [List.drop_zero, headD_eq_getD]
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a r => rw [List.drop_succ_cons, ih, List.getD_cons_succ]

theorem getD_of_mem_take {l : List ℕ} {d x : ℕ} (hx : x ∈ l.take d) : ∃ i < d, x = l.getD i 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  rw [List.length_take] at hi
  refine ⟨i, by omega, ?_⟩
  rw [List.getElem_take, List.getD_eq_getElem]

/-- The columns from the last of the square. -/
def cols (l : List ℕ) : List ℕ := (conj (l.take (durf l))).drop (durf l - 1)

theorem valid_build {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (hp : ∀ x ∈ l, 0 < x) (hne : l ≠ []) :
    Valid (durf l) (l.drop (durf l)) (cols l) ∧ build (durf l) (l.drop (durf l)) (cols l) = l := by
  set d := durf l with hd
  have hlt := lt_durf hl
  rw [← hd] at hlt
  have h0 : 0 < l.getD 0 0 := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a r => exact hp a (by simp)
  have dpos : 1 ≤ d := (hlt 0).2 h0
  have dlen : d ≤ l.length := by
    by_contra hc
    have := (hlt l.length).1 (by omega)
    rw [List.getD_eq_default _ _ le_rfl] at this
    omega
  have hge : ∀ i < d, d ≤ l.getD i 0 := fun i hi => by
    have := (hlt (d - 1)).1 (by omega)
    have := getD_anti hl (show i ≤ d - 1 by omega)
    omega
  set t := l.take d with ht
  have ts : t.Pairwise (· ≥ ·) := hl.sublist (List.take_sublist _ _)
  have tp : ∀ x ∈ t, 0 < x := fun x hx => hp x (List.mem_of_mem_take hx)
  have tlen : t.length = d := by rw [List.length_take]; omega
  have tge : ∀ x ∈ t, d ≤ x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := getD_of_mem_take hx
    exact hge i hi
  set u := conj t with hu
  have us : u.Pairwise (· ≥ ·) := conj_sorted t
  have up : ∀ x ∈ u, 0 < x := conj_pos ts
  have uhead : u.headD 0 = d := by rw [hu, headD_conj ts tp, tlen]
  have htd : t.getD 0 0 = l.getD 0 0 := by
    conv_rhs => rw [← List.take_append_drop d l]
    rw [List.getD_append _ _ _ _ (by rw [List.length_take]; omega)]
  have ulen : d ≤ u.length := by
    rw [hu, length_conj, headD_eq_getD, htd]
    exact hge 0 dpos
  have uval : ∀ k < d, u.getD k 0 = d := fun k hk => by
    rw [hu, getD_conj ts, above, List.countP_eq_length.2, tlen]
    intro x hx
    have := tge x hx
    simp only [decide_eq_true_eq]
    omega
  have usplit : u = top d (u.drop (d - 1)) := by
    rw [top]
    conv_lhs => rw [← List.take_append_drop (d - 1) u]
    congr 1
    refine List.eq_replicate_iff.2 ⟨by rw [List.length_take]; omega, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := getD_of_mem_take hx
    exact uval i (by omega)
  have hv : Valid d (l.drop d) (cols l) := by
    refine ⟨dpos, hl.sublist (List.drop_sublist _ _), fun x hx => hp x (List.mem_of_mem_drop hx), ?_,
      us.sublist (List.drop_sublist _ _), fun x hx => up x (List.mem_of_mem_drop hx), ?_⟩
    · rw [headD_drop]
      have := (hlt d).not.1 (lt_irrefl d)
      omega
    · rw [cols, ← hd, ← ht, ← hu, headD_drop]
      exact uval (d - 1) (by omega)
  refine ⟨hv, ?_⟩
  have e1 : top d (cols l) = u := by rw [cols, ← hd, ← ht, ← hu]; exact usplit.symm
  rw [build, e1, hu, conj_conj ts tp, ht, List.take_append_drop]

/-! ### The count -/

theorem head_le_sum (e : List ℕ) : e.headD 0 ≤ e.sum := by
  cases e <;> simp

/-- The indices `(m, d - 1, k)` of the program: the weight `m` of the rows below the square, the side `d` and the first
row `k` below it. -/
def J (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (N + 1) ×ˢ range 41 ×ˢ range 42).filter fun x => (x.2.1 + 1) * x.2.1 + x.1 ≤ N ∧ x.2.2 ≤ x.2.1 + 1

theorem sq_le {d s c : ℕ} (hd : 1 ≤ d) (he : d ≤ s) : d * d ≤ d * (d - 1) + s + c := by
  obtain ⟨d0, rfl⟩ : ∃ d0, d = d0 + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  nlinarith

open Classical in
theorem card_nwl (N : ℕ) (h1 : 1 ≤ N) (h2 : N ≤ 1720) :
    ((gen N N).toFinset.filter fun l => NWL l).card =
      ∑ x ∈ J N, Pairs.Pf x.1 x.2.2 (N - (x.2.1 + 1) * x.2.1 - x.1) (x.2.1 + 1) := by
  have e1 : ∑ x ∈ J N, Pairs.Pf x.1 x.2.2 (N - (x.2.1 + 1) * x.2.1 - x.1) (x.2.1 + 1) =
      ((J N).sigma fun x => Pairs.pairs x.1 x.2.2 (N - (x.2.1 + 1) * x.2.1 - x.1) (x.2.1 + 1)).card := by
    rw [card_sigma]
    exact sum_congr rfl fun x _ => (Pairs.card_pairs _ _ _ _).symm
  rw [e1]
  refine card_nbij' (fun l => ⟨((l.drop (durf l)).sum, durf l - 1, (l.drop (durf l)).headD 0),
      (l.drop (durf l), cols l)⟩) (fun q => build (q.1.2.1 + 1) q.2.1 q.2.2) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [mem_coe, mem_filter, List.mem_toFinset, Pairs.mem_gen'] at hl
    obtain ⟨⟨hs, hp, hsum⟩, hn⟩ := hl
    have hne : l ≠ [] := by rintro rfl; simp at hsum; omega
    obtain ⟨hv, hb⟩ := valid_build hs hp hne
    simp only [mem_coe, mem_sigma, J, mem_filter, mem_product, mem_range, Pairs.pairs, List.mem_toFinset,
      Pairs.mem_gen']
    rw [Nat.sub_add_cancel hv.pos]
    generalize durf l = d at hv hb ⊢
    have hsum' := sum_build hv
    rw [hb, hsum] at hsum'
    have hes : d ≤ (cols l).sum := by
      have := head_le_sum (cols l)
      rwa [hv.eh] at this
    have hsq := sq_le (c := (l.drop d).sum) hv.pos hes
    have d41 : d ≤ 41 := by
      by_contra hc
      have : 42 * 42 ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hch := hv.ch
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨hv.cs, hv.cp, ?_⟩, hv.es, hv.ep, ?_⟩, ?_, ?_, ?_⟩
    all_goals first | trivial | exact hv.eh | omega | skip
    rw [← nwl_build hv, hb]
    exact hn
  · intro q hq
    rcases q with ⟨⟨m, d', k⟩, c, e⟩
    simp only [mem_coe, mem_sigma, J, mem_filter, mem_product, mem_range, Pairs.pairs, List.mem_toFinset,
      Pairs.mem_gen'] at hq
    obtain ⟨⟨⟨-, -, -⟩, hle, hk⟩, ⟨⟨cs, cp, csum⟩, es, ep, esum⟩, ch, eh, hc⟩ := hq
    have hv : Valid (d' + 1) c e := ⟨by omega, cs, cp, by omega, es, ep, eh⟩
    simp only [mem_coe, mem_filter, List.mem_toFinset, Pairs.mem_gen']
    refine ⟨⟨build_sorted hv, build_pos hv, ?_⟩, (nwl_build hv).2 hc⟩
    rw [sum_build hv, esum, csum, Nat.add_sub_cancel]
    omega
  · intro l hl
    simp only [mem_coe, mem_filter, List.mem_toFinset, Pairs.mem_gen'] at hl
    obtain ⟨⟨hs, hp, hsum⟩, hn⟩ := hl
    have hne : l ≠ [] := by rintro rfl; simp at hsum; omega
    obtain ⟨hv, hb⟩ := valid_build hs hp hne
    simp only [Nat.sub_add_cancel hv.pos]
    exact hb
  · intro q hq
    rcases q with ⟨⟨m, d', k⟩, c, e⟩
    simp only [mem_coe, mem_sigma, J, mem_filter, mem_product, mem_range, Pairs.pairs, List.mem_toFinset,
      Pairs.mem_gen'] at hq
    obtain ⟨⟨⟨-, -, -⟩, hle, hk⟩, ⟨⟨cs, cp, csum⟩, es, ep, esum⟩, ch, eh, hc⟩ := hq
    have hv : Valid (d' + 1) c e := ⟨by omega, cs, cp, by omega, es, ep, eh⟩
    have dt := drop_top hv
    simp only [Nat.add_sub_cancel] at dt
    simp only [durf_build hv, drop_build hv, Nat.add_sub_cancel, cols, conj_take_build hv, dt, csum, ch]
end GraphicalPartitionsFormula.Durfee
