import BanLinial.Light

/-!
# Weighted powers of cycles

For `k ≥ 1`, each vertex `c` on a cycle of length `(2k + 1) q` is replaced by a clique of size `1` when
`c ≡ 0` or `c ≡ k` modulo `2k + 1`, and of size `2` otherwise. Two vertices in different cliques are joined
when the circular distance between their cliques is at most `k`. The graph has `4 k q` vertices and is
`(4k - 1)`-regular.

Because the weight sequence has period `W = 2k + 1`, the weight of bit `y % W` in a window code `Win W b x w`
does not depend on `x`, so the weighted threshold rule uses a single fixed mask `G` and reuses `step`,
`ends`, `tour` and `holds` from `BanLinial.Light`.
-/

namespace BanLinial

/-- Clique size at clique index `r` for period `2k + 1`. -/
def wt (k r : Nat) : Nat :=
  if r % (2 * k + 1) == 0 || r % (2 * k + 1) == k then 1 else 2

/-- Local clique index inside a zone of `4k` vertices. -/
def locClique (k u : Nat) : Nat :=
  if u < 2 * k then (u + 1) / 2 else u / 2 + 1

/-- Clique containing vertex `x`. -/
def clique (k x : Nat) : Nat :=
  (2 * k + 1) * (x / (4 * k)) + locClique k (x % (4 * k))

/-- Local starting vertex of clique `r < 2k + 1` inside a zone of `4k` vertices. -/
def locPos (k r : Nat) : Nat :=
  if r == 0 then 0 else if r ≤ k then 2 * r - 1 else 2 * r - 2

/-- First vertex of clique `c`. -/
def pos (k c : Nat) : Nat :=
  4 * k * (c / (2 * k + 1)) + locPos k (c % (2 * k + 1))

theorem wt_pos (k r : Nat) : 1 ≤ wt k r := by
  unfold wt; split <;> omega

theorem locPos_zero (k : Nat) : locPos k 0 = 0 := by simp [locPos]

theorem locPos_lt {k : Nat} (_hk : 1 ≤ k) {r : Nat} (hr : r < 2 * k + 1) : locPos k r < 4 * k := by
  unfold locPos
  split
  · omega
  · split <;> omega

theorem locPos_succ {k : Nat} (hk : 1 ≤ k) {r : Nat} (hr : r < 2 * k) :
    locPos k (r + 1) = locPos k r + wt k r := by
  have hm : r % (2 * k + 1) = r := Nat.mod_eq_of_lt (by omega)
  unfold locPos wt
  rw [hm]
  by_cases h0 : r = 0
  · subst h0; simp; omega
  · by_cases h1 : r < k
    · have a : (r == 0) = false := by simp [h0]
      have b : (r == k) = false := by simp; omega
      have c : (r + 1 == 0) = false := by simp
      have d : r ≤ k := by omega
      have e : r + 1 ≤ k := by omega
      simp [a, b, c, d, e]; omega
    · by_cases h2 : r = k
      · subst h2
        have a : (r == 0) = false := by simp; omega
        have b : (r + 1 == 0) = false := by simp
        have c : ¬ (r + 1 ≤ r) := by omega
        simp [a, b, c]; omega
      · have a : (r == 0) = false := by simp [h0]
        have b : (r == k) = false := by simp [h2]
        have c : (r + 1 == 0) = false := by simp
        have d : ¬ (r ≤ k) := by omega
        have e : ¬ (r + 1 ≤ k) := by omega
        simp [a, b, c, d, e]; omega

theorem locPos_last {k : Nat} (hk : 1 ≤ k) : locPos k (2 * k) + wt k (2 * k) = 4 * k := by
  have hm : (2 * k) % (2 * k + 1) = 2 * k := Nat.mod_eq_of_lt (by omega)
  unfold locPos wt
  rw [hm]
  have a : (2 * k == 0) = false := by simp; omega
  have b : (2 * k == k) = false := by simp; omega
  have c : ¬ (2 * k ≤ k) := by omega
  simp [a, b, c]; omega

theorem pos_succ {k : Nat} (hk : 1 ≤ k) (c : Nat) : pos k (c + 1) = pos k c + wt k c := by
  unfold pos
  have hW : 0 < 2 * k + 1 := by omega
  have hr : c % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt c hW
  by_cases hlast : c % (2 * k + 1) = 2 * k
  · have hq : (c + 1) / (2 * k + 1) = c / (2 * k + 1) + 1 := by
      have e := Nat.div_add_mod c (2 * k + 1)
      have ec : c + 1 = (2 * k + 1) * (c / (2 * k + 1) + 1) := by rw [Nat.mul_add]; omega
      rw [ec, Nat.mul_div_cancel_left _ hW]
    have hrm : (c + 1) % (2 * k + 1) = 0 := by
      have e := Nat.div_add_mod c (2 * k + 1)
      have ec : c + 1 = (2 * k + 1) * (c / (2 * k + 1) + 1) := by rw [Nat.mul_add]; omega
      rw [ec, Nat.mul_mod_right]
    rw [hq, hrm, locPos_zero, Nat.mul_add, hlast]
    have hwt : wt k c = wt k (2 * k) := by
      unfold wt; rw [hlast, Nat.mod_eq_of_lt (by omega)]
    rw [hwt]
    have := locPos_last hk
    omega
  · have hq : (c + 1) / (2 * k + 1) = c / (2 * k + 1) := by
      have e := Nat.div_add_mod c (2 * k + 1)
      have ec : c + 1 = (2 * k + 1) * (c / (2 * k + 1)) + (c % (2 * k + 1) + 1) := by omega
      rw [ec, Nat.mul_add_div hW, Nat.div_eq_of_lt (show c % (2 * k + 1) + 1 < 2 * k + 1 by omega)]; omega
    have hrm : (c + 1) % (2 * k + 1) = c % (2 * k + 1) + 1 := by
      have e := Nat.div_add_mod c (2 * k + 1)
      have ec : c + 1 = (2 * k + 1) * (c / (2 * k + 1)) + (c % (2 * k + 1) + 1) := by omega
      rw [ec, Nat.mul_add_mod, Nat.mod_eq_of_lt (show c % (2 * k + 1) + 1 < 2 * k + 1 by omega)]
    rw [hq, hrm, locPos_succ hk (by omega)]
    have hwt : wt k (c % (2 * k + 1)) = wt k c := by unfold wt; simp
    rw [hwt]; omega

theorem pos_mono {k : Nat} (hk : 1 ≤ k) {a b : Nat} (h : a ≤ b) : pos k a ≤ pos k b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => rw [pos_succ hk]; have := wt_pos k m; omega

theorem pos_strict_mono {k : Nat} (hk : 1 ≤ k) {a b : Nat} (h : a < b) : pos k a < pos k b := by
  have := pos_mono hk (show a + 1 ≤ b by omega)
  rw [pos_succ hk] at this
  have := wt_pos k a
  omega

theorem pos_period {k : Nat} (_hk : 1 ≤ k) (c : Nat) : pos k (c + (2 * k + 1)) = pos k c + 4 * k := by
  unfold pos
  have hW : 0 < 2 * k + 1 := by omega
  rw [Nat.add_div_right _ hW, Nat.add_mod_right, Nat.mul_add]
  omega

theorem pos_mul {k : Nat} (_hk : 1 ≤ k) (q : Nat) : pos k ((2 * k + 1) * q) = 4 * k * q := by
  unfold pos
  have hW : 0 < 2 * k + 1 := by omega
  rw [Nat.mul_div_cancel_left _ hW, Nat.mul_mod_right, locPos_zero]
  omega

theorem locClique_lt {k : Nat} (_hk : 1 ≤ k) {u : Nat} (hu : u < 4 * k) : locClique k u < 2 * k + 1 := by
  unfold locClique; split <;> omega

theorem locClique_iff {k : Nat} (hk : 1 ≤ k) {u r : Nat} (hu : u < 4 * k) (hr : r < 2 * k + 1) :
    locClique k u = r ↔ locPos k r ≤ u ∧ u < locPos k r + wt k r := by
  have hm : r % (2 * k + 1) = r := Nat.mod_eq_of_lt hr
  unfold locClique locPos wt
  rw [hm]
  by_cases h0 : r = 0
  · subst h0; simp; split <;> omega
  · by_cases h1 : r < k
    · have a : (r == 0) = false := by simp [h0]
      have b : (r == k) = false := by simp; omega
      have d : r ≤ k := by omega
      simp [a, b, d]; split <;> omega
    · by_cases h2 : r = k
      · subst h2
        have a : (r == 0) = false := by simp; omega
        simp [a]; split <;> omega
      · have a : (r == 0) = false := by simp [h0]
        have b : (r == k) = false := by simp [h2]
        have d : ¬ (r ≤ k) := by omega
        simp [a, b, d]; split <;> omega

theorem clique_iff {k : Nat} (hk : 1 ≤ k) (x c : Nat) :
    clique k x = c ↔ pos k c ≤ x ∧ x < pos k (c + 1) := by
  rw [pos_succ hk]
  have hZ : 0 < 4 * k := by omega
  have hW : 0 < 2 * k + 1 := by omega
  have hx := Nat.div_add_mod x (4 * k)
  have hxm := Nat.mod_lt x hZ
  have hc := Nat.div_add_mod c (2 * k + 1)
  have hcm := Nat.mod_lt c hW
  have hlc := locClique_lt hk hxm
  have hlp := locPos_lt hk hcm
  have hwt := wt_pos k (c % (2 * k + 1))
  have hwt_eq : wt k c = wt k (c % (2 * k + 1)) := by unfold wt; simp
  constructor
  · intro heq
    unfold clique at heq
    have hq : x / (4 * k) = c / (2 * k + 1) := by
      have := congrArg (· / (2 * k + 1)) heq
      rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hlc, Nat.add_zero] at this
      exact this
    have hr : locClique k (x % (4 * k)) = c % (2 * k + 1) := by
      rw [hq] at heq; omega
    have := (locClique_iff hk hxm hcm).1 hr
    unfold pos
    rw [← hq, hwt_eq]; omega
  · rintro ⟨hlo, hhi⟩
    unfold pos at hlo hhi
    rw [hwt_eq] at hhi
    have hlast : locPos k (c % (2 * k + 1)) + wt k (c % (2 * k + 1)) ≤ 4 * k := by
      by_cases e : c % (2 * k + 1) = 2 * k
      · rw [e, locPos_last hk]; exact Nat.le_refl _
      · rw [← locPos_succ hk (by omega)]
        exact Nat.le_of_lt (locPos_lt hk (by omega))
    have hq : x / (4 * k) = c / (2 * k + 1) := by
      have a : c / (2 * k + 1) ≤ x / (4 * k) := by
        have := Nat.div_le_div_right (c := 4 * k) hlo
        rw [Nat.mul_add_div hZ] at this
        have := Nat.zero_le (locPos k (c % (2 * k + 1)) / (4 * k)); omega
      have b : x / (4 * k) ≤ c / (2 * k + 1) := by
        have := Nat.div_lt_of_lt_mul (show x < (4 * k) * (c / (2 * k + 1) + 1) by rw [Nat.mul_add, Nat.mul_one]; omega)
        omega
      omega
    have hr : locPos k (c % (2 * k + 1)) ≤ x % (4 * k) ∧
        x % (4 * k) < locPos k (c % (2 * k + 1)) + wt k (c % (2 * k + 1)) := by
      rw [hq] at hx; omega
    unfold clique
    rw [hq, (locClique_iff hk hxm hcm).2 hr]
    exact hc

theorem clique_pos {k : Nat} (hk : 1 ≤ k) (c : Nat) : clique k (pos k c) = c :=
  (clique_iff hk (pos k c) c).2 ⟨Nat.le_refl _, by rw [pos_succ hk]; have := wt_pos k c; omega⟩

theorem clique_lt {k : Nat} (hk : 1 ≤ k) {q x : Nat} (hx : x < 4 * k * q) :
    clique k x < (2 * k + 1) * q := by
  have hZ : 0 < 4 * k := by omega
  have hq : x / (4 * k) < q := Nat.div_lt_of_lt_mul hx
  have hl : locClique k (x % (4 * k)) < 2 * k + 1 := locClique_lt hk (Nat.mod_lt x hZ)
  unfold clique
  have := Nat.mul_le_mul_left (2 * k + 1) (show x / (4 * k) + 1 ≤ q by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem clique_step {k : Nat} (hk : 1 ≤ k) (x : Nat) :
    clique k x ≤ clique k (x + 1) ∧ clique k (x + 1) ≤ clique k x + 1 := by
  have ⟨h1, h2⟩ := (clique_iff hk x (clique k x)).1 rfl
  constructor
  · have ⟨_, h4⟩ := (clique_iff hk (x + 1) (clique k (x + 1))).1 rfl
    rcases Nat.lt_or_ge (clique k (x + 1)) (clique k x) with h | h
    · have := pos_mono hk (show clique k (x + 1) + 1 ≤ clique k x by omega); omega
    · exact h
  · have ⟨h3, _⟩ := (clique_iff hk (x + 1) (clique k (x + 1))).1 rfl
    rcases Nat.lt_or_ge (clique k x + 1) (clique k (x + 1)) with h | h
    · have := pos_mono hk (show clique k x + 2 ≤ clique k (x + 1) by omega)
      have := pos_succ hk (clique k x + 1)
      have := wt_pos k (clique k x + 1)
      rw [show clique k x + 1 + 1 = clique k x + 2 by omega] at *
      omega
    · exact h

theorem clique_add_period {k : Nat} (hk : 1 ≤ k) (x q : Nat) :
    clique k (x + 4 * k * q) = clique k x + (2 * k + 1) * q := by
  unfold clique
  have hZ : 0 < 4 * k := by omega
  rw [Nat.add_mul_div_left _ _ hZ, Nat.add_mul_mod_self_left, Nat.mul_add]
  omega

theorem pos_add_period {k : Nat} (hk : 1 ≤ k) (c q : Nat) :
    pos k (c + (2 * k + 1) * q) = pos k c + 4 * k * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : c + (2 * k + 1) * (q + 1) = c + (2 * k + 1) * q + (2 * k + 1) := by
      rw [Nat.mul_succ]; omega
    rw [hstep, pos_period hk, ih, Nat.mul_succ]; omega

/-! ### Weighted counts -/

def wcnt (k : Nat) (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => wcnt k b n + if b n then wt k n else 0

theorem wcnt_congr {k : Nat} {p q : Nat → Bool} :
    ∀ n, (∀ i, i < n → p i = q i) → wcnt k p n = wcnt k q n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; simp only [wcnt]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem wcnt_add (k : Nat) (b : Nat → Bool) (a : Nat) :
    ∀ m, wcnt k b (a + m) = wcnt k b a + (List.range m).foldl (fun s i => s + if b (a + i) then wt k (a + i) else 0) 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc]; simp only [wcnt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; omega

theorem wt_period (k r : Nat) : wt k (r + (2 * k + 1)) = wt k r := by
  unfold wt; simp [Nat.add_mod_right]

theorem wt_mul_period (k r q : Nat) : wt k (r + (2 * k + 1) * q) = wt k r := by
  unfold wt; simp [Nat.add_mul_mod_self_left]

theorem cnt_clique {k : Nat} (hk : 1 ≤ k) (q : Nat → Bool) :
    ∀ m, cnt (fun x => q (clique k x)) (pos k m) = wcnt k q m := by
  intro m
  induction m with
  | zero => simp [pos, locPos, cnt, wcnt]
  | succ m ih =>
    rw [pos_succ hk, cnt_add, ih]
    simp only [wcnt]
    congr 1
    have eq_on : ∀ i, i < wt k m → q (clique k (pos k m + i)) = q m := by
      intro i hi
      have hc : clique k (pos k m + i) = m :=
        (clique_iff hk _ m).2 ⟨by omega, by rw [pos_succ hk]; omega⟩
      rw [hc]
    cases hq : q m
    · rw [cnt_false _ 0 (wt k m) (by omega)]
      · simp [cnt]
      · intro i _ hi; rw [eq_on i hi, hq]
    · rw [cnt_true _ 0 (wt k m) (by omega)]
      · simp [cnt]
      · intro i _ hi; rw [eq_on i hi, hq]

theorem wcnt_true {k : Nat} (hk : 1 ≤ k) : ∀ m, wcnt k (fun _ => true) m = pos k m := by
  intro m
  rw [← cnt_clique hk (fun _ => true) m, cnt_true _ 0 _ (by omega) (by simp)]; simp [cnt]

theorem wcnt_window {k : Nat} {p : Nat → Bool} {n : Nat}
    (hper : ∀ i, p (i + (2 * k + 1) * n) = p i) :
    ∀ a, wcnt k p (a + (2 * k + 1) * n) = wcnt k p a + wcnt k p ((2 * k + 1) * n) := by
  intro a
  induction a with
  | zero => simp [wcnt]
  | succ a ih =>
    rw [show a + 1 + (2 * k + 1) * n = (a + (2 * k + 1) * n) + 1 by omega]
    simp only [wcnt]
    rw [ih, hper a, wt_mul_period]
    omega

/-! ### The weighted graph -/

/-- Weighted `k`-th power of the cycle of `(2k+1)q` cliques, with `4kq` vertices and degree `4k - 1`. -/
def wgraph (k q : Nat) : Graph (4 * k * q) where
  adj x y := decide (x ≠ y) && near ((2 * k + 1) * q) k (clique k x.val) (clique k y.val)
  symm x y := by rw [near_symm]; congr 1; simp [eq_comm]
  irrefl x := by simp

theorem wgraph_closed_count {k q : Nat} (hk : 1 ≤ k) (hq : 2 ≤ q)
    (p : Fin (4 * k * q) → Bool) (i : Nat) (hi : k ≤ i)
    (x : Fin (4 * k * q)) (hx : clique k x.val = i % ((2 * k + 1) * q)) :
    cnt (ext (Nat.mul_pos (show 0 < 4 * k by omega) (show 0 < q by omega)) p) (pos k (i - k)) +
      ((wgraph k q).deg p x + (if p x = true then 1 else 0)) =
    cnt (ext (Nat.mul_pos (show 0 < 4 * k by omega) (show 0 < q by omega)) p) (pos k (i + k + 1)) := by
  let N := 4 * k * q
  let M := (2 * k + 1) * q
  have hN : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hM : 2 * k + 1 ≤ M := by
    have := Nat.mul_le_mul_left (2 * k + 1) (show 2 ≤ q by omega)
    rw [Nat.mul_two] at this; omega
  let F : Nat → Bool := fun y => near M k (i % M) ((clique k y) % M) && ext hN p y
  have hF : ∀ y, F (y + N) = F y := by
    intro y; simp only [F, ext]
    have hc : clique k (y + N) = clique k y + M := clique_add_period hk y q
    rw [hc, Nat.add_mod_right]
    simp [Nat.add_mod_right]
  have h1 : (wgraph k q).deg p x + (if p x = true then 1 else 0) = cnt F N := by
    unfold Graph.deg
    rw [countP_finRange]
    have := cnt_remove (lift fun y : Fin N => near M k (clique k x.val) (clique k y.val) && p y)
      (lift fun y => (wgraph k q).adj x y && p y) x.val (by simp [lift, wgraph])
      (by intro j hj
          by_cases c : j < N
          · have hne : x ≠ ⟨j, c⟩ := by intro e; apply hj; rw [e]
            show lift (fun y : Fin N => (wgraph k q).adj x y && p y) j =
                 lift (fun y : Fin N => near M k (clique k x.val) (clique k y.val) && p y) j
            simp only [lift, c, dif_pos]
            simp [wgraph, hne, M]
          · show lift (fun y : Fin N => (wgraph k q).adj x y && p y) j =
                 lift (fun y : Fin N => near M k (clique k x.val) (clique k y.val) && p y) j
            simp only [lift, c, dif_neg, not_false_eq_true]) N
    have nx : near M k (clique k x.val) (clique k x.val) = true := by simp [near]
    have hlt_x : x.val < N := x.isLt
    simp only [lift, hlt_x, dif_pos, nx, Bool.true_and, true_and] at this
    rw [← this]
    apply cnt_congr
    intro y hy
    have ec : (clique k y) % M = clique k y := Nat.mod_eq_of_lt (clique_lt hk hy)
    simp only [F, ext, lift, hy, dif_pos, hx, ec, Nat.mod_eq_of_lt hy]
    rfl
  rw [h1]
  have h2 := cnt_window hF (pos k (i - k))
  rw [cnt_add] at h2
  have h3 : cnt (fun j => F (pos k (i - k) + j)) N =
      cnt (fun j => ext hN p (pos k (i - k) + j)) (pos k (i + k + 1) - pos k (i - k)) := by
    have hpos_period : pos k ((i - k) + M) = pos k (i - k) + N := pos_add_period hk (i - k) q
    have hle : pos k (i + k + 1) ≤ pos k (i - k) + N := by
      have : i + k + 1 ≤ (i - k) + M := by omega
      have := pos_mono hk this
      omega
    have hpos_le : pos k (i - k) ≤ pos k (i + k + 1) := pos_mono hk (by omega)
    let L := pos k (i + k + 1) - pos k (i - k)
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show L ≤ N by omega)
    have val : ∀ j, j < N →
        F (pos k (i - k) + j) = (decide (pos k (i - k) + j < pos k (i + k + 1)) && ext hN p (pos k (i - k) + j)) := by
      intro j hj
      simp only [F]
      have hge : i - k ≤ clique k (pos k (i - k) + j) := by
        have ⟨_, h4⟩ := (clique_iff hk (pos k (i - k) + j) (clique k (pos k (i - k) + j))).1 rfl
        rcases Nat.lt_or_ge (clique k (pos k (i - k) + j)) (i - k) with h | h
        · have := pos_mono hk (show clique k (pos k (i - k) + j) + 1 ≤ i - k by omega); omega
        · exact h
      have hlt_M : clique k (pos k (i - k) + j) - (i - k) < M := by
        have ⟨h3', _⟩ := (clique_iff hk (pos k (i - k) + j) (clique k (pos k (i - k) + j))).1 rfl
        rcases Nat.lt_or_ge (clique k (pos k (i - k) + j) - (i - k)) M with h | h
        · exact h
        · have := pos_mono hk (show (i - k) + M ≤ clique k (pos k (i - k) + j) by omega)
          omega
      have ec : clique k (pos k (i - k) + j) = (i - k) + (clique k (pos k (i - k) + j) - (i - k)) := by omega
      have hnw := near_window (n := M) (k := k) (i := i) (j := clique k (pos k (i - k) + j) - (i - k)) hM hi hlt_M
      rw [← ec] at hnw
      rw [hnw]
      congr 1
      simp only [decide_eq_decide]
      constructor
      · intro hd
        have ⟨_, h4⟩ := (clique_iff hk (pos k (i - k) + j) (clique k (pos k (i - k) + j))).1 rfl
        have := pos_mono hk (show clique k (pos k (i - k) + j) + 1 ≤ i + k + 1 by omega)
        omega
      · intro hp_lt
        have ⟨h3', _⟩ := (clique_iff hk (pos k (i - k) + j) (clique k (pos k (i - k) + j))).1 rfl
        rcases Nat.lt_or_ge (clique k (pos k (i - k) + j)) (i + k + 1) with h | h
        · omega
        · have := pos_mono hk h; omega
    refine (congrArg (cnt fun j => F (pos k (i - k) + j)) hc).trans ?_
    rw [cnt_add]
    have z : cnt (fun j => F (pos k (i - k) + (L + j))) c = 0 := by
      rw [cnt_false _ 0 _ (by omega)]
      · rfl
      · intro j _ hj
        rw [val _ (by omega)]; simp; intro h; omega
    rw [z, Nat.add_zero]
    apply cnt_congr; intro j hj
    rw [val j (by omega)]; simp; omega
  have h4 : pos k (i + k + 1) = pos k (i - k) + (pos k (i + k + 1) - pos k (i - k)) := by
    have := pos_mono hk (show i - k ≤ i + k + 1 by omega); omega
  rw [h4, cnt_add _ (pos k (i - k)) _, ← h3]
  omega

theorem wgraph_regular {k q : Nat} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    (wgraph k q).Regular (4 * k - 1) := by
  intro x
  let N := 4 * k * q
  let M := (2 * k + 1) * q
  have hN : 0 < N := Nat.mul_pos (by omega) (by omega)
  have lx : clique k x.val < M := clique_lt hk x.isLt
  have h := wgraph_closed_count hk hq (fun _ => true) (clique k x.val + M) (by
    have := Nat.mul_le_mul_left (2 * k + 1) (show 2 ≤ q by omega)
    rw [Nat.mul_two] at this; omega) x
    (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt lx])
  have e : ∀ m, cnt (ext hN fun _ => true) m = m := by
    intro m; rw [cnt_true _ 0 m (by omega) (by simp [ext])]; simp [cnt]
  rw [e, e] at h
  simp only [if_true] at h
  have hdiff : pos k (clique k x.val + M + k + 1) = pos k (clique k x.val + M - k) + 4 * k := by
    have hMge : k ≤ clique k x.val + M := by
      have := Nat.mul_le_mul_left (2 * k + 1) (show 2 ≤ q by omega)
      rw [Nat.mul_two] at this; omega
    rw [show clique k x.val + M + k + 1 = (clique k x.val + M - k) + (2 * k + 1) by omega, pos_period hk]
  omega

theorem wgraph_connected {k q : Nat} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    (wgraph k q).Connected := by
  let N := 4 * k * q
  let M := (2 * k + 1) * q
  have hN : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hM : 2 * k + 1 ≤ M := by
    have := Nat.mul_le_mul_left (2 * k + 1) (show 2 ≤ q by omega)
    rw [Nat.mul_two] at this; omega
  have key : ∀ i (h : i < N), (wgraph k q).Reach ⟨0, hN⟩ ⟨i, h⟩ := by
    intro i
    induction i with
    | zero => intro h; exact .refl _
    | succ i ih =>
      intro h
      refine .step (ih (by omega)) ?_
      have ⟨a, b⟩ := clique_step hk i
      have c : (clique k (i + 1) + M - clique k i) % M ≤ k := by
        rw [show clique k (i + 1) + M - clique k i = (clique k (i + 1) - clique k i) + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [wgraph, near, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨by intro e; have := congrArg Fin.val e; dsimp at this; omega,
        Or.inl (by show (clique k (i + 1) + M - clique k i) % M ≤ k; exact c)⟩
  intro x y
  exact (key x.val x.isLt).symm.trans (key y.val y.isLt)

/-- The weighted local rule on the line: window starts at `x`, centre is `x + k`. -/
def WRule (k θ : Nat) (b : Nat → Bool) : Prop :=
  ∀ x, 2 * k + 1 ≤ x → (b (x + k) = true ↔ wcnt k b x + θ ≤ wcnt k b (x + (2 * k + 1)))

theorem wgraph_rigid {k q θ : Nat} (hk : 1 ≤ k) (hq : 2 ≤ q)
    (hc : ∀ (b : Nat → Bool), WRule k θ b → (∀ i, b (i + (2 * k + 1) * q) = b i) → ∀ x y, b x = b y) :
    Rigid (wgraph k q) θ := by
  intro p rule
  let N := 4 * k * q
  let M := (2 * k + 1) * q
  have hN : 0 < N := Nat.mul_pos (by omega) (by omega)
  let P := ext hN p
  have Pper : ∀ i, P (i + N) = P i := by intro i; simp [P, ext]
  have loc : ∀ i j, k ≤ i → clique k j = i →
      (P j = true ↔ cnt P (pos k (i - k)) + θ ≤ cnt P (pos k (i + k + 1))) := by
    intro i j hi hj
    have h := wgraph_closed_count hk hq p i hi ⟨j % N, Nat.mod_lt _ hN⟩ (by
      show clique k (j % N) = i % M
      have ej : j = j % N + N * (j / N) := by have := Nat.div_add_mod j N; omega
      have hcp := clique_add_period hk (j % N) (q * (j / N))
      have hN_eq : 4 * k * (q * (j / N)) = N * (j / N) := by dsimp [N]; rw [← Nat.mul_assoc]
      have hM_eq : (2 * k + 1) * (q * (j / N)) = M * (j / N) := by dsimp [M]; rw [Nat.mul_assoc]
      rw [hN_eq, ← ej, hj, hM_eq] at hcp
      have := congrArg (· % M) hcp
      rw [Nat.add_mul_mod_self_left] at this
      have hlt : clique k (j % N) < M := clique_lt hk (Nat.mod_lt _ hN)
      rw [Nat.mod_eq_of_lt hlt] at this
      exact this.symm)
    have r := rule ⟨j % N, Nat.mod_lt _ hN⟩
    show p _ = true ↔ _
    rw [r]; simp only [P]; omega
  have twin : ∀ j, P j = P (pos k (clique k j)) := by
    have big : ∀ j, k ≤ clique k j → P j = P (pos k (clique k j)) := by
      intro j hj
      have a := loc (clique k j) j hj rfl
      have b := loc (clique k j) (pos k (clique k j)) hj (clique_pos hk _)
      have := a.trans b.symm
      cases h : P j <;> cases h' : P (pos k (clique k j)) <;> simp [h, h'] at this ⊢
    intro j
    have hMge : k ≤ M := by
      have := Nat.mul_le_mul_left (2 * k + 1) (show 2 ≤ q by omega)
      rw [Nat.mul_two] at this; omega
    have := big (j + N) (by rw [clique_add_period hk j q]; omega)
    rw [Pper, clique_add_period hk j q, pos_add_period hk (clique k j) q, Pper] at this
    exact this
  let b : Nat → Bool := fun c => P (pos k c)
  have cb : ∀ m, cnt P (pos k m) = wcnt k b m := by
    intro m; rw [← cnt_clique hk b m]; exact cnt_congr _ (fun i _ => twin i)
  have brule : WRule k θ b := by
    intro x hx
    have h := loc (x + k) (pos k (x + k)) (by omega) (clique_pos hk _)
    show P (pos k (x + k)) = true ↔ _
    rw [h, cb, cb, show x + k - k = x by omega, show x + k + k + 1 = x + (2 * k + 1) by omega]
  have bper : ∀ i, b (i + M) = b i := by
    intro i; show P (pos k (i + M)) = P (pos k i)
    rw [pos_add_period hk i q, Pper]
  intro x y
  have vx : p x = b (clique k x.val) := by
    show p x = P (pos k (clique k x.val)); rw [← twin]
    show p x = p ⟨x.val % N, Nat.mod_lt _ hN⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt x.isLt).symm
  have vy : p y = b (clique k y.val) := by
    show p y = P (pos k (clique k y.val)); rw [← twin]
    show p y = p ⟨y.val % N, Nat.mod_lt _ hN⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt y.isLt).symm
  rw [vx, vy]
  exact hc b brule bper _ _

/-! ### Weighted bitmask and soundness of `ends`, `holds` and 2-colouring -/

/-- Entry `t` holds codes below `2 ^ n` with weighted sum at least `t`, for `t ≤ θ`. -/
def wmany (k θ : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate θ 0
  | n + 1 =>
    let prev := wmany k θ n
    let h := prev.headD 0
    let shift := if wt k n == 1 then h :: prev else h :: h :: prev
    List.zipWith (fun a b => a ||| b <<< 2 ^ n) prev shift

theorem wmany_spec (k θ : Nat) : ∀ n t, t ≤ θ → ∃ a, (wmany k θ n)[t]? = some a ∧
    ∀ w, a.testBit w = decide (w < 2 ^ n ∧ t ≤ wcnt k w.testBit n) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | zero => exact ⟨1, by simp [wmany], fun w => by cases w <;> simp [wcnt, Nat.testBit_succ]⟩
    | succ t => exact ⟨0, by simp [wmany, List.getElem?_replicate]; omega, fun w => by simp [wcnt]⟩
  | succ n ih =>
    intro t ht
    obtain ⟨a, ha, sa⟩ := ih t ht
    let d := wt k n
    obtain ⟨c, hc, sc⟩ := ih (t - d) (by omega)
    have second : (if d == 1 then (wmany k θ n).headD 0 :: wmany k θ n
                   else (wmany k θ n).headD 0 :: (wmany k θ n).headD 0 :: wmany k θ n)[t]? = some c := by
      have h0 := ih 0 (Nat.zero_le _)
      obtain ⟨x0, hx0, _⟩ := h0
      cases hwm : wmany k θ n with
      | nil => simp [hwm] at hx0
      | cons y l =>
        simp only [hwm, List.getElem?_cons_zero, Option.some.injEq] at hx0
        subst hx0
        by_cases h1 : d = 1
        · have beq1 : (d == 1) = true := by simp [h1]
          rw [if_pos beq1]
          cases t with
          | zero => simp [hwm, h1] at hc; subst hc; rfl
          | succ t' =>
            have hsub : t' + 1 - d = t' := by omega
            rw [hsub] at hc; simpa [hwm] using hc
        · have h2 : d = 2 := by
            dsimp only [d] at h1 ⊢
            unfold wt at h1 ⊢
            split at h1 <;> simp_all
          have beq1 : (d == 1) = false := by simp [h2]
          rw [if_neg (by simp [beq1])]
          cases t with
          | zero => simp [hwm, h2] at hc; subst hc; rfl
          | succ t' =>
            cases t' with
            | zero => simp [hwm, h2] at hc; subst hc; rfl
            | succ t'' =>
              have hsub : t'' + 1 + 1 - d = t'' := by omega
              rw [hsub] at hc; simpa [hwm] using hc
    refine ⟨a ||| c <<< 2 ^ n, by simp only [wmany]; rw [List.getElem?_zipWith, ha, second], ?_⟩
    intro w
    rw [Nat.testBit_or, testBit_shl, sa, sc]
    by_cases hw : w < 2 ^ (n + 1)
    · have hp := hw; rw [Nat.pow_succ] at hp
      simp only [wcnt, lt_pow_succ_bit hw]
      by_cases g : 2 ^ n ≤ w
      · have e : wcnt k (w - 2 ^ n).testBit n = wcnt k w.testBit n := wcnt_congr n fun i hi => bit_sub g hi
        have a1 : ¬ w < 2 ^ n := by omega
        have a2 : w - 2 ^ n < 2 ^ n := by omega
        rw [e]; simp [g, a1, a2, hw, d]
      · have a1 : w < 2 ^ n := by omega
        simp [g, a1, hw]
    · have hp := hw; rw [Nat.pow_succ] at hp
      have a1 : ¬ w < 2 ^ n := by omega
      have a2 : ¬ w - 2 ^ n < 2 ^ n := by omega
      simp [a1, a2, hw]

/-- `G` is the set of codes below `2^(2k+1)` with weighted sum at least `θ`. -/
def WLevel (k θ G : Nat) : Prop :=
  ∀ w, G.testBit w = decide (w < 2 ^ (2 * k + 1) ∧ θ ≤ wcnt k w.testBit (2 * k + 1))

theorem wlevel_wmany (k θ : Nat) : WLevel k θ ((wmany k θ (2 * k + 1)).getD θ 0) := by
  obtain ⟨a, h1, h2⟩ := wmany_spec k θ (2 * k + 1) θ (Nat.le_refl _)
  intro w; rw [List.getD_eq_getElem?_getD, h1]; exact h2 w

theorem win_wcount {k : Nat} {b : Nat → Bool} {x w : Nat} (h : Win (2 * k + 1) b x w) :
    wcnt k b (x + (2 * k + 1)) = wcnt k b x + wcnt k w.testBit (2 * k + 1) := by
  have h1 : wcnt k (fun y => w.testBit (y % (2 * k + 1))) (x + (2 * k + 1)) =
      wcnt k (fun y => w.testBit (y % (2 * k + 1))) x +
      wcnt k (fun y => w.testBit (y % (2 * k + 1))) (2 * k + 1) := by
    have := wcnt_window (k := k) (p := fun y => w.testBit (y % (2 * k + 1))) (n := 1)
      (by intro i; simp [Nat.add_mod_right]) x
    simpa [Nat.mul_one] using this
  have h2 : wcnt k (fun y => w.testBit (y % (2 * k + 1))) (2 * k + 1) = wcnt k w.testBit (2 * k + 1) :=
    wcnt_congr (2 * k + 1) fun i hi => by simp [Nat.mod_eq_of_lt hi]
  have hdiff : ∀ m, m ≤ 2 * k + 1 → wcnt k b (x + m) + wcnt k (fun y => w.testBit (y % (2 * k + 1))) x =
      wcnt k b x + wcnt k (fun y => w.testBit (y % (2 * k + 1))) (x + m) := by
    intro m hm
    induction m with
    | zero => simp only [Nat.add_zero]
    | succ m ih =>
      have hd := ih (by omega)
      have heq := h.2 (x + m) (by omega) (by omega)
      rw [show x + (m + 1) = (x + m) + 1 by omega]; simp only [wcnt, heq]
      omega
  have hd := hdiff (2 * k + 1) (Nat.le_refl _)
  rw [h1, h2] at hd
  omega

/-- Entry for phase `x` of the weighted rule: free bit `x % W`, constrain center bit `(x + k) % W`. -/
def wentry (k x : Nat) : Nat × List Nat :=
  (x % (2 * k + 1), [(x + k) % (2 * k + 1)])

def wwalk (k : Nat) : Nat → Nat → List (Nat × List Nat)
  | 0, _ => []
  | n + 1, x => wentry k x :: wwalk k n (x + 1)

/-- Repeatedly take `step` while discarding the two constant codes at every move. -/
def runNonconst (W G : Nat) : List (Nat × List Nat) → Nat → Nat
  | [], A => A
  | r :: l, A => runNonconst W G l (step W G (rest W) r A &&& rest W)

theorem wstep_mem {k θ G N q x A w w' : Nat} {b : Nat → Bool} (hG : WLevel k θ G)
    (h : WRule k θ b) (hx : 2 * k + 1 ≤ (2 * k + 1) * q + x)
    (h1 : Win (2 * k + 1) b ((2 * k + 1) * q + x) w)
    (h2 : Win (2 * k + 1) b ((2 * k + 1) * q + x + 1) w')
    (hN : N.testBit w = true) (ha : A.testBit w = true) :
    (step (2 * k + 1) G N (wentry k x) A).testBit w' = true := by
  let W := 2 * k + 1
  have hW : 0 < W := by omega
  have rx : (W * q + x) % W = x % W := Nat.mul_add_mod _ _ _
  refine free_mem (w := w) (Nat.mod_lt _ hW) h2.1 (fits_mem h1.1 hN _ _ ?_ ha) ?_
  · intro e he
    simp only [wentry, List.mem_singleton] at he
    subst he
    refine ⟨Nat.mod_lt _ hW, ?_⟩
    have r2 := h ((2 * k + 1) * q + x) hx
    have wb := h1.2 ((2 * k + 1) * q + x + k) (by omega) (by omega)
    rw [show ((2 * k + 1) * q + x + k) % (2 * k + 1) = (x + k) % (2 * k + 1) by
      rw [Nat.add_assoc, Nat.mul_add_mod]] at wb
    rw [wb, hG, win_wcount h1] at *
    rw [Bool.eq_iff_iff, r2]
    simp [h1.1]
  · intro i hi
    by_cases c : i < W
    · obtain ⟨y, y1, y2, y3⟩ := place (W * q + x) i c
      have hne : y ≠ W * q + x := by intro e; rw [e, rx] at y3; exact hi (by simpa [wentry, W] using y3.symm)
      have a1 := h1.2 y y1 y2
      dsimp only [W] at y1 y2 hne
      have a2 := h2.2 y (by omega) (by omega)
      rw [y3] at a1 a2
      rw [a1, a2]
    · rw [high h1.1 (by omega), high h2.1 (by omega)]

theorem wends_sound {k θ G q : Nat} {b : Nat → Bool} (hG : WLevel k θ G) (h : WRule k θ b) :
    ∀ n x A w, 2 * k + 1 ≤ (2 * k + 1) * q + x →
      (∀ y, 2 * k + 1 ≤ y → Mixed (2 * k + 1) b y) →
      Win (2 * k + 1) b ((2 * k + 1) * q + x) w →
      A.testBit w = true →
      ends (2 * k + 1) G (rest (2 * k + 1)) (wwalk k n x) A = false := by
  let W := 2 * k + 1
  have hW : 0 < W := by omega
  intro n
  have nz : ∀ A w, A.testBit w = true → Nat.beq A 0 = false := by
    intro A w ha
    cases c : Nat.beq A 0
    · rfl
    · rw [Nat.eq_of_beq_eq_true c] at ha; simp at ha
  induction n with
  | zero => intro x A w _ _ _ ha; exact nz A w ha
  | succ n ih =>
    intro x A w hx m h1 ha
    obtain ⟨w', h2⟩ := win_exists hW b (W * q + x + 1)
    obtain ⟨c0, c1⟩ := mixed_code hW h1 (m _ hx)
    simp only [wwalk, ends, nz A w ha, Bool.false_or]
    exact ih (x + 1) _ w' (by omega) m h2 (wstep_mem hG h hx h1 h2 (rest_mem h1.1 c0 c1) ha)

theorem wwalk_append (k : Nat) : ∀ m n x,
    wwalk k (m + n) x = wwalk k m x ++ wwalk k n (x + m) := by
  intro m
  induction m with
  | zero => intro n x; simp [wwalk]
  | succ m ih =>
    intro n x
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [wwalk, List.cons_append]
    rw [ih n (x + 1), show x + 1 + m = x + (m + 1) by omega]

theorem runNonconst_append (W G : Nat) : ∀ l1 l2 A,
    runNonconst W G (l1 ++ l2) A = runNonconst W G l2 (runNonconst W G l1 A) := by
  intro l1
  induction l1 with
  | nil => intro l2 A; rfl
  | cons r l1 ih => intro l2 A; simp [runNonconst, ih]

theorem runNonconst_mem {k θ G q : Nat} {b : Nat → Bool} (hG : WLevel k θ G) (h : WRule k θ b) :
    ∀ n x A w w', 2 * k + 1 ≤ (2 * k + 1) * q + x →
      (∀ y, 2 * k + 1 ≤ y → Mixed (2 * k + 1) b y) →
      Win (2 * k + 1) b ((2 * k + 1) * q + x) w →
      Win (2 * k + 1) b ((2 * k + 1) * q + x + n) w' →
      A.testBit w = true →
      (runNonconst (2 * k + 1) G (wwalk k n x) A).testBit w' = true := by
  let W := 2 * k + 1
  have hW : 0 < W := by omega
  intro n
  induction n with
  | zero =>
    intro x A w w' _ _ h1 h2 ha
    have eqw : w = w' := Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i < W
      · obtain ⟨y, y1, y2, y3⟩ := place (W * q + x) i hi
        rw [← y3, h1.2 y y1 y2, h2.2 y (by omega) (by omega)]
      · rw [high h1.1 (by omega), high h2.1 (by omega)]
    rw [← eqw]; exact ha
  | succ n ih =>
    intro x A w w' hx m h1 h2 ha
    obtain ⟨w1, hw1⟩ := win_exists hW b (W * q + x + 1)
    obtain ⟨c0, c1⟩ := mixed_code hW h1 (m _ hx)
    obtain ⟨d0, d1⟩ := mixed_code hW hw1 (m _ (show 2 * k + 1 ≤ (2 * k + 1) * q + x + 1 by omega))
    simp only [wwalk, runNonconst]
    have hstep := wstep_mem hG h hx h1 hw1 (rest_mem h1.1 c0 c1) ha
    have hrest : (step W G (rest W) (wentry k x) A &&& rest W).testBit w1 = true := by
      rw [Nat.testBit_and, hstep, rest_mem hw1.1 d0 d1]; rfl
    exact ih (x + 1) _ w1 w' (by omega) m hw1 (by rwa [show W * q + (x + 1) + n = W * q + x + (n + 1) by omega]) hrest

theorem wtour_succ (k G N : Nat) : ∀ n x A,
    tour (2 * k + 1) G N (wwalk k (n + 1) x) A =
      step (2 * k + 1) G N (wentry k (x + n)) (tour (2 * k + 1) G N (wwalk k n x) A) |||
      flips (2 * k + 1) ((x + n) % (2 * k + 1)) := by
  intro n
  induction n with
  | zero => intro x A; rfl
  | succ n ih =>
    intro x A
    rw [wwalk, tour, ih, show x + 1 + n = x + (n + 1) by omega]
    rfl

theorem wholds_spec {k G N B : Nat} : ∀ n x A,
    holds (2 * k + 1) G N B (wwalk k n x) A = true →
    (∀ j, j < n → step (2 * k + 1) G N (wentry k (x + j))
      (tour (2 * k + 1) G N (wwalk k j x) A) &&& flat (2 * k + 1) = 0) ∧
    tour (2 * k + 1) G N (wwalk k n x) A ||| B = B := by
  intro n
  induction n with
  | zero => intro x A h; exact ⟨fun j hj => by omega, Nat.eq_of_beq_eq_true h⟩
  | succ n ih =>
    intro x A h
    simp only [wwalk, holds, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ih _ _ h.2
    refine ⟨fun j hj => ?_, h2⟩
    cases j with
    | zero => exact Nat.eq_of_beq_eq_true h.1
    | succ j => rw [show x + (j + 1) = x + 1 + j by omega]; exact h1 j (by omega)

theorem wnever_back {k θ G B : Nat} {b : Nat → Bool} (hG : WLevel k θ G) (h : WRule k θ b)
    (hs : holds (2 * k + 1) G (mask.full (2 * k + 1)) B (wwalk k (2 * k + 1) 0) B = true)
    {x : Nat} {c : Bool} (hx : 2 * k + 1 ≤ x)
    (e : ∀ i, i < 2 * k + 1 → b (x + i) = c) (hc : b (x + (2 * k + 1)) = !c) :
    ∀ m c', ¬ ∀ i, i < 2 * k + 1 → b (x + 1 + (m + 1) + i) = c' := by
  let W := 2 * k + 1
  have hW : 0 < W := by omega
  obtain ⟨s1, s2⟩ := wholds_spec _ _ _ hs
  have all : ∀ {z w}, Win W b z w → (mask.full W).testBit w = true := by
    intro z w hw; rw [full_bit]; simp [hw.1]
  have inv : ∀ m, ∃ q r w, r < W ∧ x + 1 + m = W * q + r ∧ Win W b (x + 1 + m) w ∧
      (tour W G (mask.full W) (wwalk k r 0) B).testBit w = true := by
    have wrap : ∀ z q r w, r < W → z = W * q + r → Win W b (z + 1) w →
        (tour W G (mask.full W) (wwalk k (r + 1) 0) B).testBit w = true →
        ∃ q r w, r < W ∧ z + 1 = W * q + r ∧ Win W b (z + 1) w ∧
          (tour W G (mask.full W) (wwalk k r 0) B).testBit w = true := by
      intro z q r w hr hz hw hb
      by_cases g : r + 1 = W
      · refine ⟨q + 1, 0, w, hW, by rw [Nat.mul_add]; omega, hw, ?_⟩
        rw [g] at hb
        show B.testBit w = true
        rw [← s2, Nat.testBit_or, hb]; rfl
      · exact ⟨q, r + 1, w, by omega, by omega, hw, hb⟩
    intro m
    induction m with
    | zero =>
      obtain ⟨w, hw⟩ := win_exists hW b (x + 1)
      refine wrap x (x / W) (x % W) w (Nat.mod_lt _ hW) (Nat.div_add_mod x W).symm hw ?_
      have f := flips_mem hW hw e hc
      rw [wtour_succ, Nat.testBit_or, Nat.zero_add, Nat.mod_mod]
      have : (flips (2 * k + 1) (x % W)).testBit w = true := by
        show (flips W (x % W)).testBit w = true
        simp only [flips, Nat.mod_mod] at f ⊢
        exact f
      rw [this]; exact Bool.or_true _
    | succ m ih =>
      obtain ⟨q, r, w, hr, hz, hw, hb⟩ := ih
      obtain ⟨w', hw'⟩ := win_exists hW b (x + 1 + m + 1)
      refine wrap _ q r w' hr hz hw' ?_
      rw [wtour_succ, Nat.testBit_or, Nat.zero_add]
      have f := all hw
      have hge : 2 * k + 1 ≤ (2 * k + 1) * q + r := by show W ≤ W * q + r; omega
      rw [hz] at hw hw'
      rw [wstep_mem hG h hge hw hw' f hb]; rfl
  intro m c' hcon
  obtain ⟨q, r, w, hr, hz, hw, hb⟩ := inv m
  obtain ⟨w', hw'⟩ := win_exists hW b (x + 1 + m + 1)
  have fl := flat_code c' hw' (by intro i hi; exact hcon i hi)
  have f := all hw
  have hge : W ≤ W * q + r := by omega
  rw [hz] at hw hw'
  have mem := wstep_mem hG h hge hw hw' f hb
  have z := s1 r hr
  rw [Nat.zero_add] at z
  have : (step W G (mask.full W) (wentry k r) (tour W G (mask.full W) (wwalk k r 0) B) &&& flat W).testBit w' = true := by
    rw [Nat.testBit_and, mem, fl, flat_bit]; rfl
  rw [z] at this; simp at this

theorem wrigid_of_mixed {k θ G B : Nat} {b : Nat → Bool} {n : Nat} (hG : WLevel k θ G)
    (hs : holds (2 * k + 1) G (mask.full (2 * k + 1)) B (wwalk k (2 * k + 1) 0) B = true)
    (h : WRule k θ b) (hn : 0 < n) (per : ∀ i, b (i + n) = b i)
    (hno : ¬ (∀ y, 2 * k + 1 ≤ y → Mixed (2 * k + 1) b y)) (x y : Nat) : b x = b y := by
  let W := 2 * k + 1
  have hW : 0 < W := by omega
  have perm : ∀ m i, b (i + m * n) = b i := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [Nat.succ_mul, ← Nat.add_assoc, per, ih]
  have far : ∀ z i, ∃ m, b (z + m) = b i := by
    intro z i
    refine ⟨i + z * n - z, ?_⟩
    have : z ≤ z * n := Nat.le_mul_of_pos_right z hn
    rw [show z + (i + z * n - z) = i + z * n by omega, perm]
  have con : ∃ X c, W ≤ X ∧ ∀ i, i < W → b (X + i) = c := by
    apply Classical.byContradiction
    intro no
    apply hno
    intro z hz c
    apply Classical.byContradiction
    intro no'
    apply no
    refine ⟨z, !c, hz, fun i hi => ?_⟩
    have : b (z + i) ≠ c := fun q => no' ⟨i, hi, q⟩
    cases c <;> cases hb : b (z + i) <;> simp_all
  obtain ⟨X, c, hX, hc⟩ := con
  have all : ∀ m, b (X + m) = c := by
    intro m
    by_cases g : b (X + m) = c
    · exact g
    exfalso
    obtain ⟨t, t1, t2, t3⟩ := least (fun i => b i ≠ c) m X g
    have tz : X + W ≤ t := by
      rcases Nat.lt_or_ge t (X + W) with q | q
      · exact absurd (by rw [← hc (t - X) (by omega)]; congr 1; omega) t2
      · exact q
    have old : ∀ i, i < W → b (t - W + i) = c := by
      intro i hi
      have := t3 (t - W + i) (by omega) (by omega)
      simpa using this
    have new : b (t - W + W) = !c := by
      rw [show t - W + W = t by omega]
      cases c <;> cases hb : b t <;> simp_all
    refine wnever_back hG h hs (by omega) old new (2 * n - 2) c fun i hi => ?_
    rw [show t - W + 1 + (2 * n - 2 + 1) + i = t - W + i + 2 * n by omega, perm]
    exact old i hi
  obtain ⟨m, hm⟩ := far X x
  obtain ⟨m', hm'⟩ := far X y
  rw [← hm, ← hm', all, all]

/-- `rigid` from `ends` and `holds`. -/
theorem wrigid_light {k θ G B steps : Nat} {b : Nat → Bool} {n : Nat} (hG : WLevel k θ G)
    (hd : ends (2 * k + 1) G (rest (2 * k + 1)) (wwalk k steps 0) (mask.full (2 * k + 1)) = true)
    (hs : holds (2 * k + 1) G (mask.full (2 * k + 1)) B (wwalk k (2 * k + 1) 0) B = true)
    (h : WRule k θ b) (hn : 0 < n) (per : ∀ i, b (i + n) = b i) (x y : Nat) : b x = b y := by
  let W := 2 * k + 1
  by_cases hm : ∀ y, W ≤ y → Mixed W b y
  · exfalso
    obtain ⟨w, hw⟩ := win_exists (by omega : 0 < W) b (W * 1 + 0)
    have := wends_sound (q := 1) hG h steps 0 (mask.full W) w (by omega) hm hw (by rw [full_bit]; simp [hw.1])
    rw [hd] at this; cases this
  · exact wrigid_of_mixed hG hs h hn per hm x y

/-- Subset test from `Nat.beq (A ||| B) B = true`. -/
theorem subset_testBit {A B w : Nat} (h : Nat.beq (A ||| B) B = true) (ha : A.testBit w = true) :
    B.testBit w = true := by
  have e := Nat.eq_of_beq_eq_true h
  rw [← e, Nat.testBit_or, ha]; rfl

/-- Disjointness test from `Nat.beq (A &&& B) 0 = true`. -/
theorem disjoint_testBit {A B w : Nat} (h : Nat.beq (A &&& B) 0 = true)
    (ha : A.testBit w = true) (hb : B.testBit w = true) : False := by
  have e := Nat.eq_of_beq_eq_true h
  have := congrArg (fun n => n.testBit w) e
  rw [Nat.testBit_and, ha, hb] at this; simp at this

/-- `rigid` for odd numbers of zones `q = 2m + 3`, via a 2-colouring `(V0, V1)` of the nonconstant core. -/
theorem wrigid_odd {k θ G B c V0 V1 : Nat} {b : Nat → Bool} {m : Nat} (hG : WLevel k θ G)
    (hs : holds (2 * k + 1) G (mask.full (2 * k + 1)) B (wwalk k (2 * k + 1) 0) B = true)
    (hdisj : Nat.beq (V0 &&& V1) 0 = true)
    (hcov : Nat.beq (runNonconst (2 * k + 1) G (wwalk k (c * (2 * k + 1)) 0) (rest (2 * k + 1)) ||| (V0 ||| V1)) (V0 ||| V1) = true)
    (h01 : Nat.beq (runNonconst (2 * k + 1) G (wwalk k (2 * k + 1) 0) V0 ||| V1) V1 = true)
    (h10 : Nat.beq (runNonconst (2 * k + 1) G (wwalk k (2 * k + 1) 0) V1 ||| V0) V0 = true)
    (h : WRule k θ b) (per : ∀ i, b (i + (2 * k + 1) * (2 * m + 3)) = b i) (x y : Nat) : b x = b y := by
  let W := 2 * k + 1
  have hW : 0 < W := by omega
  let q := 2 * m + 3
  by_cases hm : ∀ y, W ≤ y → Mixed W b y
  · exfalso
    obtain ⟨w0, hw0⟩ := win_exists hW b (W * 1 + 0)
    obtain ⟨wc, hwc⟩ := win_exists hW b (W * 1 + 0 + c * W)
    obtain ⟨c0, c1⟩ := mixed_code hW hw0 (hm _ (by omega))
    have hmem_F : (runNonconst W G (wwalk k (c * W) 0) (rest W)).testBit wc = true :=
      runNonconst_mem hG h (c * W) 0 (rest W) w0 wc (by omega) hm hw0 hwc (rest_mem hw0.1 c0 c1)
    have hmem_U : (V0 ||| V1).testBit wc = true := subset_testBit hcov hmem_F
    have hwc_eq : W * 1 + 0 + c * W = W * (c + 1) + 0 := by
      have : W * (c + 1) = W * c + W := Nat.mul_succ W c
      have : c * W = W * c := Nat.mul_comm c W
      omega
    rw [hwc_eq] at hwc
    have flip : ∀ j w w',
        Win W b (W * (c + 1 + j) + 0) w → Win W b (W * (c + 1 + (j + 1)) + 0) w' →
        (V0.testBit w = true → V1.testBit w' = true) ∧ (V1.testBit w = true → V0.testBit w' = true) := by
      intro j w w' hw hw'
      have heq : W * (c + 1 + j) + 0 + W = W * (c + 1 + (j + 1)) + 0 := by
        have := Nat.mul_succ W (c + 1 + j); omega
      have hge : W ≤ W * (c + 1 + j) + 0 := by
        have := Nat.le_mul_of_pos_right W (show 0 < c + 1 + j by omega); omega
      constructor
      · intro h0
        have := runNonconst_mem hG h W 0 V0 w w' hge hm hw (by rwa [heq]) h0
        exact subset_testBit h01 this
      · intro h1
        have := runNonconst_mem hG h W 0 V1 w w' hge hm hw (by rwa [heq]) h1
        exact subset_testBit h10 this
    have alt : ∀ t, ∃ w, Win W b (W * (c + 1 + t) + 0) w ∧
        (if t % 2 == 0 then
           (V0.testBit wc = true → V0.testBit w = true) ∧ (V1.testBit wc = true → V1.testBit w = true)
         else
           (V0.testBit wc = true → V1.testBit w = true) ∧ (V1.testBit wc = true → V0.testBit w = true)) := by
      intro t
      induction t with
      | zero => exact ⟨wc, by simpa using hwc, by simp⟩
      | succ t ih =>
        obtain ⟨w, hw, hcol⟩ := ih
        obtain ⟨w', hw'⟩ := win_exists hW b (W * (c + 1 + (t + 1)) + 0)
        have ⟨f01, f10⟩ := flip t w w' hw hw'
        refine ⟨w', hw', ?_⟩
        by_cases he : t % 2 = 0
        · have e1 : (t % 2 == 0) = true := by simp [he]
          have e2 : ((t + 1) % 2 == 0) = false := by simp; omega
          rw [if_pos e1] at hcol
          rw [if_neg (by simp [e2])]
          exact ⟨fun h0 => f01 (hcol.1 h0), fun h1 => f10 (hcol.2 h1)⟩
        · have e1 : (t % 2 == 0) = false := by simp [he]
          have e2 : ((t + 1) % 2 == 0) = true := by simp; omega
          rw [if_neg (by simp [e1])] at hcol
          rw [if_pos e2]
          exact ⟨fun h0 => f10 (hcol.1 h0), fun h1 => f01 (hcol.2 h1)⟩
    obtain ⟨wend, hwend, hcol⟩ := alt q
    have hodd : (q % 2 == 0) = false := by show ((2 * m + 3) % 2 == 0) = false; simp
    rw [if_neg (by simp [hodd])] at hcol
    have hsame : wend = wc := Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i < W
      · obtain ⟨y, y1, y2, y3⟩ := place (W * (c + 1) + 0) i hi
        have a1 := hwc.2 y y1 y2
        have hmul : W * (c + 1 + q) = W * (c + 1) + W * q := Nat.mul_add W (c + 1) q
        have a2 := hwend.2 (y + W * q) (by omega) (by omega)
        have ym : (y + W * q) % W = y % W := Nat.add_mul_mod_self_left _ _ _
        rw [ym, per y] at a2
        rw [← y3, a2, a1]
      · rw [high hwend.1 (by omega), high hwc.1 (by omega)]
    rw [hsame] at hcol
    rw [Nat.testBit_or, Bool.or_eq_true] at hmem_U
    rcases hmem_U with h0 | h1
    · exact disjoint_testBit hdisj h0 (hcol.1 h0)
    · exact disjoint_testBit hdisj (hcol.2 h1) h1
  · exact wrigid_of_mixed hG hs h (Nat.mul_pos hW (by omega)) per hm x y

/-- Build arbitrarily large connected `d`-regular graphs with no `s`-partition or `(d-s)`-partition
from `wgraph k q` via clique blow-up of size `t`. -/
theorem wlarge_graphs_even {k θ s d t : Nat} (hk : 1 ≤ k)
    (hc : ∀ q, 2 ≤ q → ∀ (b : Nat → Bool), WRule k θ b → (∀ i, b (i + (2 * k + 1) * q) = b i) → ∀ x y, b x = b y)
    (ht : 1 ≤ t) (hd : d + 1 = t * (4 * k)) (hs : s / t + 1 = θ) (hsd : s ≤ d) (N : Nat) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧
      (¬ ∃ p, G.Internal d s p) ∧ ¬ ∃ p, G.Internal d (d - s) p := by
  let q := N + 2
  have hq : 2 ≤ q := by omega
  have ri := wgraph_rigid hk hq (hc q hq)
  have reg := wgraph_regular hk hq
  have key := fun p => blow_no_partition ht reg ri hs p
  have rb := blow_regular ht reg
  have e : d = t * (4 * k - 1 + 1) - 1 := by rw [show 4 * k - 1 + 1 = 4 * k by omega]; omega
  rw [← e] at key rb
  refine ⟨t * (4 * k * q), ?_, _, rb, blow_connected ht (wgraph_connected hk hq),
    fun ⟨p, h⟩ => key p h, fun ⟨p, h⟩ => ?_⟩
  · have a : q ≤ 4 * k * q := Nat.le_mul_of_pos_left _ (by omega)
    have b : 4 * k * q ≤ t * (4 * k * q) := Nat.le_mul_of_pos_left _ ht
    omega
  · have := h.swap (by omega)
    rw [show d - (d - s) = s by omega] at this
    exact key _ this

theorem wlarge_graphs_odd {k θ s d t : Nat} (hk : 1 ≤ k)
    (hc : ∀ m, ∀ (b : Nat → Bool), WRule k θ b → (∀ i, b (i + (2 * k + 1) * (2 * m + 3)) = b i) → ∀ x y, b x = b y)
    (ht : 1 ≤ t) (hd : d + 1 = t * (4 * k)) (hs : s / t + 1 = θ) (hsd : s ≤ d) (N : Nat) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧
      (¬ ∃ p, G.Internal d s p) ∧ ¬ ∃ p, G.Internal d (d - s) p := by
  let q := 2 * N + 3
  have hq : 2 ≤ q := by omega
  have ri := wgraph_rigid hk hq (hc N)
  have reg := wgraph_regular hk hq
  have key := fun p => blow_no_partition ht reg ri hs p
  have rb := blow_regular ht reg
  have e : d = t * (4 * k - 1 + 1) - 1 := by rw [show 4 * k - 1 + 1 = 4 * k by omega]; omega
  rw [← e] at key rb
  refine ⟨t * (4 * k * q), ?_, _, rb, blow_connected ht (wgraph_connected hk hq),
    fun ⟨p, h⟩ => key p h, fun ⟨p, h⟩ => ?_⟩
  · have a : q ≤ 4 * k * q := Nat.le_mul_of_pos_left _ (by omega)
    have b : 4 * k * q ≤ t * (4 * k * q) := Nat.le_mul_of_pos_left _ ht
    omega
  · have := h.swap (by omega)
    rw [show d - (d - s) = s by omega] at this
    exact key _ this

end BanLinial
