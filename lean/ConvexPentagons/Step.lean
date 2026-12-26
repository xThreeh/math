import ConvexPentagons.Pair

/-!
A step of the search finds every configuration with one more point.
-/
open Finset
namespace ConvexPentagons

/-! ### Sums over the segments -/

theorem list_sum_range (g : ℕ → ℕ) (n : ℕ) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  rw [← List.sum_toFinset g List.nodup_range, List.toFinset_range]

theorem list_sum_filter (g : ℕ → ℕ) (q : ℕ → Prop) [DecidablePred q] (n : ℕ) :
    (((List.range n).filter fun x => decide (q x)).map g).sum = ∑ i ∈ range n, if q i then g i else 0 := by
  rw [← List.sum_toFinset g (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i; simp

theorem spend_eq (w : ℕ → ℕ → ℕ) (ρ : ℕ → ℕ) (U : ℕ → Row) : ∀ l : List ℕ, l.Pairwise (· < ·) →
    spend w ρ U l = (l.map fun b => (U b).v (ρ b)).sum + (l.map fun b => ((l.filter fun x => decide (b < x)).map (w b)).sum).sum
  | [], _ => rfl
  | b :: t, h => by
    rw [List.pairwise_cons] at h
    have e1 : (b :: t).filter (fun x => decide (b < x)) = t := by
      rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
      intro x hx; simpa using h.1 x hx
    have e2 : (t.map fun y => (((b :: t).filter fun x => decide (y < x)).map (w y)).sum) =
        t.map fun y => ((t.filter fun x => decide (y < x)).map (w y)).sum := by
      refine List.map_congr_left fun y hy => ?_
      rw [List.filter_cons_of_neg (by simpa using (h.1 y hy).le)]
    rw [spend, spend_eq w ρ U t h.2, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e1, e2]
    omega

theorem sum_segments (g : ℕ → ℕ → ℕ) (n : ℕ) :
    ∑ e ∈ segments n, g e.1 e.2 = ∑ a ∈ range n, ∑ b ∈ range n, if a < b then g a b else 0 := by
  rw [segments, sum_filter, sum_product]

theorem sum_ne (u : ℕ → ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ range n, ∑ b ∈ range n, (if b ≠ a then u a b else 0) = ∑ e ∈ segments n, (u e.1 e.2 + u e.2 e.1) := by
  rw [sum_segments (fun a b => u a b + u b a)]
  have : ∑ a ∈ range n, ∑ b ∈ range n, (if a < b then u b a else 0) = ∑ a ∈ range n, ∑ b ∈ range n, if b < a then u a b else 0 := sum_comm
  have h2 : ∑ a ∈ range n, ∑ b ∈ range n, (if a < b then u a b + u b a else 0) =
      (∑ a ∈ range n, ∑ b ∈ range n, if a < b then u a b else 0) + ∑ a ∈ range n, ∑ b ∈ range n, if a < b then u b a else 0 := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_
    split_ifs <;> rfl
  rw [h2, this, ← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · rw [if_pos h.ne', if_pos h, if_neg h.not_gt, add_zero]
  · subst h; simp
  · rw [if_pos h.ne, if_neg h.not_gt, if_pos h, zero_add]

/-! ### The tables -/

theorem unary_spec {X : ℕ → Row} {a : ℕ} : ∀ (L : List ℕ) (r : Row), r.Low → (∀ b ∈ L, a ≠ b → (X b).Low) →
    (L.foldl (fun r b => if a == b then r else r.add (X b)) r).Low ∧ ∀ j < 32,
      (L.foldl (fun r b => if a == b then r else r.add (X b)) r).v j ≤ r.v j + ((L.filter fun b => decide (b ≠ a)).map fun b => (X b).v j).sum
  | [], r, h, _ => ⟨h, fun j _ => by simp⟩
  | b :: L, r, h, hX => by
    by_cases e : a = b
    · subst e
      have := unary_spec (X := X) (a := a) L r h fun b hb => hX b (by simp [hb])
      simpa using this
    · have hb := hX b (by simp) e
      obtain ⟨h1, h2⟩ := unary_spec (X := X) (a := a) L (r.add (X b)) (Row.low_add r (X b)) fun b hb => hX b (by simp [hb])
      rw [List.foldl_cons, if_neg (by simpa using e), List.filter_cons_of_pos (by simpa using Ne.symm e)]
      refine ⟨h1, fun j hj => (h2 j hj).trans ?_⟩
      rw [List.map_cons, List.sum_cons, Row.add_v h hb hj]
      beta_reduce
      have := min_le_right 127 (r.v j + (X b).v j)
      omega

theorem Conf.first_swap (c : Conf) {a b : ℕ} (h : a ≠ b) : c.first b a = !c.first a b := by
  unfold Conf.first
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

theorem tab_size {α : Type} (n : ℕ) (f : ℕ → α) : (tab n f).size = n := by simp [tab]

theorem Conf.pairs_get (c : Conf) (ops : Array (Array ℕ)) (cap : UInt64) {a b : ℕ} (ha : a < c.n) (hb : b < c.n) (h : a ≠ b)
    (hf : c.first a b = true) : ((c.pairs ops cap).getD a #[]).getD b default = c.pair ops cap a b := by
  rw [Conf.pairs, tab_get, if_pos ha, tab_get, if_pos hb, if_pos (by simp [h, hf])]

variable {ι : Type*} [DecidableEq ι] {s : ι → ι → ι → Bool} {c : Conf} {F : Finset ι} {f : ℕ → ι} {p : ι}

theorem Rep.setup (R : Rep s c F f) (O : Orient s) (hn : c.n ≤ 16) (hn2 : 2 ≤ c.n) (hp : p ∉ F) {d : ℕ}
    (hd : degree s (insert p F) p ≤ d) (hd' : d ≤ 1000) : ∃ (ρ : ℕ → ℕ) (w : ℕ → ℕ → ℕ), (∀ b, ρ b < 32) ∧
      (∀ a < c.n, ∀ b < c.n, a ≠ b → w a b = w b a) ∧
      (∀ a < c.n, ∀ b < c.n, a ≠ b → ((((c.setup d).W.getD a #[]).getD (ρ a) #[]).getD b full).Low ∧
        ((((c.setup d).W.getD a #[]).getD (ρ a) #[]).getD b full).v (ρ b) = w a b) ∧
      (c.setup d).v.Good ∧ (c.setup d).v.names = List.range c.n ∧
      (c.setup d).v.sum.toNat + (c.setup d).v.pot w ρ ≤ (c.setup d).cap.toNat ∧
      ∀ a < c.n, Sees s c f p a (((c.setup d).ops.getD a #[]).getD (ρ a) 0) := by
  have ho : ∀ a, ∃ i, a < c.n → i < 2 * (c.n - 1) ∧ Sees s c f p a ((c.options a).getD i 0) := by
    intro a
    by_cases ha : a < c.n
    · obtain ⟨i, h1, h2⟩ := R.option O hp ha hn2
      exact ⟨i, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose ρ₀ hρ₀ using ho
  let ρ : ℕ → ℕ := fun a => if a < c.n then ρ₀ a else 0
  have hρ : ∀ a < c.n, ρ a < 2 * (c.n - 1) ∧ Sees s c f p a ((c.options a).getD (ρ a) 0) := fun a ha => by
    simp only [ρ, if_pos ha]; exact hρ₀ a ha
  have hρ32 : ∀ b, ρ b < 32 := fun b => by
    by_cases hb : b < c.n
    · have := (hρ b hb).1; omega
    · simp only [ρ, if_neg hb]; norm_num
  set cap : UInt64 := (2 * d).toUInt64 with ecap
  have hcap : cap.toNat = 2 * d := toUInt64_toNat (by omega)
  set cap' : UInt64 := if cap ≤ 127 then cap else 127 with ecap'
  have hcap' : cap'.toNat ≤ 127 ∧ (cap'.toNat = 127 ∨ cap'.toNat = 2 * d) := by
    rw [ecap']; split_ifs with h
    · rw [UInt64.le_iff_toNat_le] at h; exact ⟨h, Or.inr hcap⟩
    · exact ⟨le_rfl, Or.inl rfl⟩
  set ops := tab c.n c.options with eops
  have opsv : ∀ a < c.n, ops.getD a #[] = c.options a := fun a ha => by rw [eops, tab_get, if_pos ha]
  have opss : ∀ a < c.n, (ops.getD a #[]).size = 2 * (c.n - 1) := fun a ha => by
    rw [opsv a ha]; exact tab_size _ _
  set ps := c.pairs ops cap' with eps
  let sd : ℕ → ℕ → Row := fun a b => if c.first a b then ((ps.getD a #[]).getD b default).ul else ((ps.getD b #[]).getD a default).ur
  let ed : ℕ → ℕ → Row := fun a b => if c.first a b then ((ps.getD a #[]).getD b default).rows.getD (ρ a) full
    else ((ps.getD b #[]).getD a default).cols.getD (ρ a) full
  have two : ∀ a < c.n, ∀ b < c.n, a ≠ b → c.first a b = true ∨ c.first b a = true := fun a _ b _ h => by
    rw [c.first_swap h]; cases c.first a b <;> simp
  have total_le : ∑ e ∈ segments c.n, (across s F p (f e.1) (f e.2)).card ≤ 2 * d :=
    (sum_across O R.inj).trans (by omega)
  have each_lt : ∀ a < c.n, ∀ b < c.n, a < b → (across s F p (f a) (f b)).card ≤ 2 * d := fun a ha b hb h =>
    (single_le_sum (f := fun e : ℕ × ℕ => (across s F p (f e.1) (f e.2)).card) (fun _ _ => Nat.zero_le _)
      (show (a, b) ∈ segments c.n by simp [segments, ha, hb, h])).trans total_le
  have each_le : ∀ a < c.n, ∀ b < c.n, a ≠ b → (across s F p (f a) (f b)).card ≤ 2 * d := fun a ha b hb h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact each_lt a ha b hb h
    · rw [across_symm O]; exact each_lt b hb a ha h
  have main : ∀ a < c.n, ∀ b < c.n, a ≠ b → c.first a b = true →
      (sd a b).Low ∧ (sd b a).Low ∧ (ed a b).Low ∧ (ed b a).Low ∧ (ed a b).v (ρ b) = (ed b a).v (ρ a) ∧
      (sd a b).v (ρ a) + (sd b a).v (ρ b) + (ed a b).v (ρ b) ≤ (across s F p (f a) (f b)).card := by
    intro a ha b hb h hf
    have hf' : c.first b a = false := by rw [c.first_swap h, hf]; rfl
    have e : ((ps.getD a #[]).getD b default) = c.pair ops cap' a b := c.pairs_get _ _ ha hb h hf
    simp only [sd, ed, hf, hf', if_true, Bool.false_eq_true, if_false, e]
    obtain ⟨h1, h2, h3, h4, h5⟩ := pair_spec c (ops := ops) hcap'.1 hn a b
    obtain ⟨h6, h7⟩ := h5 (opss a ha) (opss b hb) (ρ a) (hρ a ha).1 (ρ b) (hρ b hb).1
    refine ⟨h1, h2, h3 _, h4 _, h7.symm, ?_⟩
    rw [h6, opsv a ha, opsv b hb]
    refine R.count_le O hn hp ha hb h (hρ a ha).2 (hρ b hb).2 ?_
    rcases hcap'.2 with h | h
    · exact Or.inr h
    · left; rw [h]; exact each_le a ha b hb ‹_›
  have low : ∀ a < c.n, ∀ b < c.n, a ≠ b → (sd a b).Low ∧ (ed a b).Low ∧ (ed a b).v (ρ b) = (ed b a).v (ρ a) ∧
      (sd a b).v (ρ a) + (sd b a).v (ρ b) + (ed a b).v (ρ b) ≤ (across s F p (f a) (f b)).card := by
    intro a ha b hb h
    rcases two a ha b hb h with hf | hf
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := main a ha b hb h hf
      exact ⟨h1, h3, h5, h6⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := main b hb a ha (Ne.symm h) hf
      rw [across_symm O]
      exact ⟨h2, h4, h5.symm, by omega⟩
  let w : ℕ → ℕ → ℕ := fun a b => (ed a b).v (ρ b)
  have hun : ∀ a < c.n, (c.unary ps a).Low ∧ (c.unary ps a).v (ρ a) ≤ ∑ b ∈ range c.n, if b ≠ a then (sd a b).v (ρ a) else 0 := by
    intro a ha
    have z : (⟨0, 0, 0, 0⟩ : Row).Low ∧ ∀ j < 32, (⟨0, 0, 0, 0⟩ : Row).v j = 0 := by
      constructor
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold ConvexPentagons.Low; decide)
      · decide
    obtain ⟨h1, h2⟩ := unary_spec (X := sd a) (a := a) (List.range c.n) ⟨0, 0, 0, 0⟩ z.1 fun b hb h => (low a ha b (List.mem_range.mp hb) h).1
    refine ⟨h1, (h2 _ (hρ32 a)).trans ?_⟩
    rw [z.2 _ (hρ32 a), zero_add, list_sum_filter]
  have hsp : spend w ρ (c.unary ps) (List.range c.n) ≤ 2 * d := by
    rw [spend_eq _ _ _ _ List.pairwise_lt_range, list_sum_range, list_sum_range]
    refine le_trans (add_le_add (sum_le_sum fun a ha => (hun a (mem_range.mp ha)).2)
      (le_of_eq (sum_congr rfl fun a _ => list_sum_filter (w a) (fun x => a < x) c.n))) ?_
    rw [sum_ne (fun a b => (sd a b).v (ρ a)), ← sum_segments w, ← sum_add_distrib]
    refine le_trans (sum_le_sum fun e he => ?_) total_le
    simp only [segments, mem_filter, mem_product, mem_range] at he
    exact (low e.1 he.1.1 e.2 he.1.2 he.2.ne).2.2.2
  obtain ⟨g1, g2, g3⟩ := begin_good (w := w) (ρ := ρ) (U := c.unary ps) (cap := cap) hρ32 (List.range c.n) 0
    (fun b hb => (hun b (List.mem_range.mp hb)).1) (by rw [hcap]; simpa using hsp)
  refine ⟨ρ, w, hρ32, fun a ha b hb h => (low a ha b hb h).2.2.1, fun a ha b hb h => ?_, g1, g2, ?_, fun a ha => ?_⟩
  · have e : (((c.setup d).W.getD a #[]).getD (ρ a) #[]).getD b full = ed a b := by
      change (((c.table ps).getD a #[]).getD (ρ a) #[]).getD b full = _
      rw [Conf.table, tab_get, if_pos ha, tab_get, if_pos (hρ a ha).1, tab_get, if_pos hb, if_neg (by simpa using h)]
    rw [e]
    exact ⟨(low a ha b hb h).2.1, rfl⟩
  · change (begin (c.unary ps) cap (List.range c.n) 0).sum.toNat + (begin (c.unary ps) cap (List.range c.n) 0).pot w ρ ≤ cap.toNat
    refine g3.trans ?_
    rw [hcap]; simpa using hsp
  · change Sees s c f p a ((ops.getD a #[]).getD (ρ a) 0)
    rw [opsv a ha]; exact (hρ a ha).2

/-! ### The step -/

def Conf.low (c : Conf) : ℕ := (List.range c.n).foldl (fun m i => max m (c.deg.getD i 0)) 0
def Conf.may (c : Conf) (T N d : ℕ) : Bool := feasible T (N - (c.n + 1)) (c.n + 1) (c.tot + d) d
def Conf.leaf {σ : Type} (c : Conf) (d : ℕ) (next : Conf → σ → σ) (ch : Choice) (x : σ) : σ :=
  let e := c.extend (tab c.n fun b => ((c.setup d).ops.getD b #[]).getD (ch.find b) 0)
    (c.quads.filter (Quad.pent (tab c.n fun b => ((c.setup d).ops.getD b #[]).getD (ch.find b) 0)))
  if e.last then next e x else x

theorem expand_eq {σ : Type} (T N : ℕ) (next : Conf → σ → σ) (fail : σ → σ) (c : Conf) (x : σ) : expand T N next fail c x =
    if c.n > 16 then fail x else if !c.may T N c.low then x else
    if c.may T N (grow (c.may T N) 200 c.low + 1) || grow (c.may T N) 200 c.low > 1000 then fail x else
    solve (c.setup (grow (c.may T N) 200 c.low)).W (c.setup (grow (c.may T N) 200 c.low)).cap
      (c.leaf (grow (c.may T N) 200 c.low) next) fail c.n (c.setup (grow (c.may T N) 200 c.low)).v .nil x := rfl

variable {σ : Type} {P : σ → Prop} {next : Conf → σ → σ} {fail : σ → σ} {N T : ℕ}

theorem leaf_keep (hk : ∀ c x, P x → P (next c x)) (c : Conf) (d : ℕ) (ch : Choice) (x : σ) (h : P x) : P (c.leaf d next ch x) := by
  unfold Conf.leaf
  simp only
  split_ifs
  · exact hk _ _ h
  · exact h

theorem expand_keep (hk : ∀ c x, P x → P (next c x)) (hf : ∀ x, P (fail x)) (c : Conf) (x : σ) (h : P x) : P (expand T N next fail c x) := by
  rw [expand_eq]
  split_ifs
  · exact hf _
  · exact h
  · exact hf _
  · exact solve_keep (leaf_keep hk c _) hf _ _ _ _ h

theorem foldl_max_le {g : ℕ → ℕ} {D : ℕ} : ∀ (L : List ℕ) (m : ℕ), m ≤ D → (∀ i ∈ L, g i ≤ D) → L.foldl (fun m i => max m (g i)) m ≤ D
  | [], _, h, _ => h
  | i :: L, m, h, hL => foldl_max_le L _ (max_le h (hL i (by simp))) fun j hj => hL j (by simp [hj])

/-- If the points of `c` can be completed, the step goes through a configuration with one more point that can be completed. -/
theorem expand_find (hk : ∀ c x, P x → P (next c x)) (hf : ∀ x, P (fail x)) (R : Rep s c F f) (O : Orient s) (hn2 : 2 ≤ c.n)
    (hN : c.n < N) (H : Reach s N T F)
    (hnext : ∀ c' F' f', Rep s c' F' f' → F'.card = c.n + 1 → Reach s N T F' → ∀ x, P (next c' x)) (x : σ) :
    P (expand T N next fail c x) := by
  obtain ⟨p, hp, htop, H'⟩ := H.next (by rw [R.card]; exact hN)
  have hc : (insert p F).card = c.n + 1 := by rw [card_insert_of_notMem hp, R.card]
  have hm : ∀ d ≤ degree s (insert p F) p, c.may T N d = true := by
    intro d hd
    have := (H'.feasible (d := degree s (insert p F) p) (Or.inr ⟨p, mem_insert_self _ _, le_rfl⟩)).2
    rw [hc, total_insert hp, ← R.tot] at this
    exact feasible_mono (by omega) hd this
  have hlow : c.low ≤ degree s (insert p F) p := by
    refine foldl_max_le _ _ (Nat.zero_le _) fun i hi => ?_
    rw [List.mem_range] at hi
    rw [R.deg i hi]
    exact (degree_mono (subset_insert p F) _).trans (htop.le _ (mem_insert_of_mem (R.mem hi)))
  rw [expand_eq]
  split_ifs with h1 h2 h3
  · exact hf _
  · rw [hm _ hlow] at h2; exact absurd h2 (by decide)
  · exact hf _
  · generalize grow (c.may T N) 200 c.low = d at h3 ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h3
    have hd : degree s (insert p F) p ≤ d := by
      by_contra h
      exact h3.1 (hm (d + 1) (by omega))
    obtain ⟨ρ, w, a1, a2, a3, a4, a5, a6, a7⟩ := R.setup O (by omega) hn2 hp hd (by omega)
    refine solve_find a1 a2 a3 (leaf_keep hk c _) hf ?_ _ _ _ _ a4 (by rw [a5]; exact List.nodup_range)
      (fun b hb => by rw [a5, List.mem_range] at hb; exact hb) a6 (fun b hb h => absurd (by rw [a5, List.mem_range]; exact hb) h)
    intro ch x hch
    have S : Seen s c f p fun a => (tab c.n fun b => ((c.setup d).ops.getD b #[]).getD (ch.find b) 0).getD a 0 := by
      intro a ha x
      simp only
      rw [tab_get, if_pos ha, hch a ha]
      exact a7 a ha x
    have R' := R.extend O hp S
    unfold Conf.leaf
    simp only
    have hn' := R'.card
    rw [hc] at hn'
    rw [if_pos]
    · exact hnext _ _ _ R' hc H' x
    · rw [R'.last (by rw [← hn']; omega) (by rw [← hn']; omega), ← hn']
      simpa using htop

end ConvexPentagons
