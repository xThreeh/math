import A013927.Basic

namespace A013927

/-- Integer sign function on natural numbers. -/
def sgn (a b : Nat) : Int :=
  if a > b then 1 else if a < b then -1 else 0

theorem sgn_swap (a b : Nat) : sgn b a = -sgn a b := by
  unfold sgn
  by_cases h1 : a > b
  · have h2 : ¬(b > a) := by omega
    simp [h1, h2]
  · by_cases h2 : a < b
    · simp [h1, h2]
    · have heq : a = b := by omega
      subst heq; simp

theorem sgn_self (a : Nat) : sgn a a = 0 := by
  simp [sgn]

/-- Sum of `sgn(u - v)` over all four cross-pairs `(u ∈ p, v ∈ q)`. -/
def pairCross (p q : Nat × Nat) : Int :=
  sgn p.1 q.1 + sgn p.1 q.2 + sgn p.2 q.1 + sgn p.2 q.2

theorem pairCross_swap_left (a b : Nat) (q : Nat × Nat) :
    pairCross (b, a) q = pairCross (a, b) q := by
  simp [pairCross]; omega

theorem pairCross_swap_right (p : Nat × Nat) (c d : Nat) :
    pairCross p (d, c) = pairCross p (c, d) := by
  simp [pairCross]; omega

def crossWith (p : Nat × Nat) : List (Nat × Nat) → Int
  | [] => 0
  | q :: qs => pairCross p q + crossWith p qs

def twoPsi : List (Nat × Nat) → Int
  | [] => 0
  | p :: ps => crossWith p ps + twoPsi ps

theorem crossWith_append (p : Nat × Nat) (xs ys : List (Nat × Nat)) :
    crossWith p (xs ++ ys) = crossWith p xs + crossWith p ys := by
  induction xs with
  | nil => simp [crossWith]
  | cons x xs ih => simp [crossWith, ih]; omega

theorem twoPsi_swap_adj (pre suf : List (Nat × Nat)) (p q p' q' : Nat × Nat)
    (hleft : ∀ r, pairCross r p' + pairCross r q' = pairCross r p + pairCross r q)
    (hright : ∀ r, pairCross p' r + pairCross q' r = pairCross p r + pairCross q r) :
    twoPsi (pre ++ p' :: q' :: suf) - twoPsi (pre ++ p :: q :: suf) =
      pairCross p' q' - pairCross p q := by
  have hc_right : crossWith p' suf + crossWith q' suf = crossWith p suf + crossWith q suf := by
    induction suf with
    | nil => simp [crossWith]
    | cons r rs ih =>
      have hr := hright r
      simp only [crossWith]
      omega
  induction pre with
  | nil =>
    simp only [List.nil_append, twoPsi, crossWith]
    omega
  | cons r rs ih =>
    have hl := hleft r
    simp only [List.cons_append, twoPsi, crossWith_append, crossWith] at ih ⊢
    omega

/-- Number of opening/closing events in a single move `(x, z) | (y, w) -> (y, z) | (x, w)`. -/
def moveEvents (x z y w : Nat) : Int :=
  (if x = z then 1 else 0) +
  (if y = z then 1 else 0) +
  (if y = w then 1 else 0) +
  (if x = w then 1 else 0)

private theorem companion_left_bound (x y z : Nat) (hxy : x ≠ y) :
    (if x = z then (1 : Int) else 0) + (if y = z then 1 else 0) ≤
      2 + (sgn z x - sgn z y) := by
  unfold sgn
  by_cases h1 : x > y
  · by_cases hzx : z = x
    · subst hzx; simp [h1, hxy.symm, show ¬(z < z) by omega, show ¬(z < y) by omega]
    · by_cases hzy : z = y
      · subst hzy; simp [h1, hxy, show ¬(z > x) by omega, show z < x by omega]
      · by_cases hgt : z > x
        · simp [hgt, show z > y by omega, show x ≠ z by omega, show y ≠ z by omega]
        · have hlt : z < x := by omega
          by_cases hgy : z > y
          · simp [hgt, hlt, hgy, show x ≠ z by omega, show y ≠ z by omega]
          · simp [hgt, hlt, hgy, show z < y by omega, show x ≠ z by omega, show y ≠ z by omega]
  · have hlt : x < y := by omega
    by_cases hzx : z = x
    · subst hzx; simp [hlt, hxy.symm, show ¬(z > y) by omega, show z < y by omega]
    · by_cases hzy : z = y
      · subst hzy; simp [hlt, hxy, show z > x by omega, show ¬(z > z) by omega, show ¬(z < z) by omega]
      · by_cases hgt : z > y
        · simp [hgt, show z > x by omega, show x ≠ z by omega, show y ≠ z by omega]
        · have hly : z < y := by omega
          by_cases hgx : z > x
          · simp [hgt, hly, hgx, show x ≠ z by omega, show y ≠ z by omega]
          · simp [hgt, hly, hgx, show z < x by omega, show x ≠ z by omega, show y ≠ z by omega]

private theorem companion_right_bound (x y w : Nat) (hxy : x ≠ y) :
    (if y = w then (1 : Int) else 0) + (if x = w then 1 else 0) ≤
      2 + (sgn y w - sgn x w) := by
  have h := companion_left_bound x y w hxy
  rw [sgn_swap x w, sgn_swap y w] at h
  omega

theorem move_balance (x z y w : Nat) (hxy : x ≠ y) :
    moveEvents x z y w ≤ 6 + (pairCross (y, z) (x, w) - pairCross (x, z) (y, w)) := by
  have hl := companion_left_bound x y z hxy
  have hr := companion_right_bound x y w hxy
  have hpair : sgn y x - sgn x y = if x > y then -2 else 2 := by
    unfold sgn
    by_cases h1 : x > y
    · simp [h1, show ¬(y > x) by omega, show y < x by omega]
    · have h2 : y > x := by omega
      simp [h1, h2, show x < y by omega]
  unfold moveEvents pairCross
  simp only
  by_cases h1 : x > y
  · rw [if_pos h1] at hpair; omega
  · rw [if_neg h1] at hpair; omega

theorem pairCross_eq_swap_sum_left (r : Nat × Nat) (x z y w : Nat) :
    pairCross r (y, z) + pairCross r (x, w) = pairCross r (x, z) + pairCross r (y, w) := by
  simp [pairCross]; omega

theorem pairCross_eq_swap_sum_right (r : Nat × Nat) (x z y w : Nat) :
    pairCross (y, z) r + pairCross (x, w) r = pairCross (x, z) r + pairCross (y, w) r := by
  simp [pairCross]; omega

theorem list_split_adj {α : Type} (s : List α) (i : Nat) (p q : α)
    (hp : s[i]? = some p) (hq : s[i + 1]? = some q) :
    ∃ pre suf, pre.length = i ∧ s = pre ++ p :: q :: suf := by
  induction s generalizing i with
  | nil => simp at hp
  | cons a as ih =>
    cases i with
    | zero =>
      simp at hp
      subst hp
      cases as with
      | nil => simp at hq
      | cons b bs =>
        simp at hq
        subst hq
        exact ⟨[], bs, rfl, rfl⟩
    | succ i' =>
      simp at hp hq
      obtain ⟨pre, suf, hlen, heq⟩ := ih i' hp hq
      exact ⟨a :: pre, suf, by simp [hlen], by simp [heq]⟩

theorem set_adj_eq {α : Type} (pre suf : List α) (p q p' q' : α) :
    ((pre ++ p :: q :: suf).set pre.length p').set (pre.length + 1) q' =
      pre ++ p' :: q' :: suf := by
  induction pre with
  | nil => simp
  | cons a as ih =>
    change (((a :: (as ++ p :: q :: suf)).set (as.length + 1) p').set (as.length + 2) q') =
      a :: (as ++ p' :: q' :: suf)
    exact congrArg (List.cons a) ih

/-- Unpack a successful `stepMove` into exact left/right cards and resulting state. -/
theorem stepMove_unpack {s s' : List (Nat × Nat)} {m : Move} (h : stepMove s m = some s') :
    ∃ p q : Nat × Nat,
      let x := if m.leftSecond then p.2 else p.1
      let z := if m.leftSecond then p.1 else p.2
      let y := if m.rightSecond then q.2 else q.1
      let w := if m.rightSecond then q.1 else q.2
      s[m.boundary]? = some p ∧
      s[m.boundary + 1]? = some q ∧
      x ≠ y ∧
      s' = (s.set m.boundary (y, z)).set (m.boundary + 1) (x, w) := by
  unfold stepMove at h
  cases hp : s[m.boundary]? with
  | none => simp [hp] at h
  | some p =>
    cases hq : s[m.boundary + 1]? with
    | none => simp [hp, hq] at h
    | some q =>
      rw [hp, hq] at h
      simp only at h
      by_cases hxy : (if m.leftSecond then p.2 else p.1) = (if m.rightSecond then q.2 else q.1)
      · simp [hxy] at h
      · simp [hxy] at h
        exact ⟨p, q, rfl, rfl, hxy, h.symm⟩

/-- Total events of a single move. -/
def stepEvents (s : List (Nat × Nat)) (m : Move) : Int :=
  match s[m.boundary]?, s[m.boundary + 1]? with
  | some p, some q =>
    let x := if m.leftSecond then p.2 else p.1
    let z := if m.leftSecond then p.1 else p.2
    let y := if m.rightSecond then q.2 else q.1
    let w := if m.rightSecond then q.1 else q.2
    if x = y then 0 else moveEvents x z y w
  | _, _ => 0

theorem stepMove_balance {s s' : List (Nat × Nat)} {m : Move}
    (h : stepMove s m = some s') :
    stepEvents s m ≤ 6 + (twoPsi s' - twoPsi s) := by
  obtain ⟨p, q, hp, hq, hxy, hs'⟩ := stepMove_unpack h
  obtain ⟨pre, suf, hlen, hs⟩ := list_split_adj s m.boundary p q hp hq
  let x := if m.leftSecond then p.2 else p.1
  let z := if m.leftSecond then p.1 else p.2
  let y := if m.rightSecond then q.2 else q.1
  let w := if m.rightSecond then q.1 else q.2
  have hev : stepEvents s m = moveEvents x z y w := by
    simp [stepEvents, hp, hq, x, z, y, w, hxy]
  rw [hev, hs', hs, ← hlen, set_adj_eq]
  have hpair_p : ∀ r, pairCross p r = pairCross (x, z) r := by
    intro r; cases hls : m.leftSecond <;> simp [x, z, hls, pairCross_swap_left]
  have hpair_pl : ∀ r, pairCross r p = pairCross r (x, z) := by
    intro r; cases hls : m.leftSecond <;> simp [x, z, hls, pairCross_swap_right]
  have hpair_q : ∀ r, pairCross q r = pairCross (y, w) r := by
    intro r; cases hrs : m.rightSecond <;> simp [y, w, hrs, pairCross_swap_left]
  have hpair_qr : ∀ r, pairCross r q = pairCross r (y, w) := by
    intro r; cases hrs : m.rightSecond <;> simp [y, w, hrs, pairCross_swap_right]
  have hdp := twoPsi_swap_adj pre suf p q (y, z) (x, w)
    (fun r => by rw [hpair_pl r, hpair_qr r]; exact pairCross_eq_swap_sum_left r x z y w)
    (fun r => by rw [hpair_p r, hpair_q r]; exact pairCross_eq_swap_sum_right r x z y w)
  rw [hdp, hpair_p q, hpair_qr (x, z)]
  exact move_balance x z y w hxy

/-- Total events summed over a move sequence. -/
def seqEvents : List (Nat × Nat) → List Move → Int
  | _, [] => 0
  | s, m :: ms =>
    match stepMove s m with
    | some s' => stepEvents s m + seqEvents s' ms
    | none => 0

theorem applyMoves_balance {s s' : List (Nat × Nat)} {ms : List Move}
    (h : applyMoves s ms = some s') :
    seqEvents s ms ≤ 6 * (ms.length : Int) + (twoPsi s' - twoPsi s) := by
  induction ms generalizing s with
  | nil =>
    simp [applyMoves, seqEvents] at h ⊢
    subst h; omega
  | cons m ms ih =>
    unfold applyMoves at h
    unfold seqEvents
    cases hm : stepMove s m with
    | none => simp [hm] at h
    | some s1 =>
      simp [hm] at h ⊢
      have h1 := stepMove_balance hm
      have h2 := ih h
      have hlen : (6 : Int) * ((ms.length + 1 : Nat) : Int) = 6 * (ms.length : Int) + 6 := by omega
      simp [List.length_cons] at hlen ⊢
      omega

/-- Exact count of events at a single pile index `k` during move `m` on state `s`. -/
def pileStepEvents (k : Nat) (s : List (Nat × Nat)) (m : Move) : Int :=
  match s[m.boundary]?, s[m.boundary + 1]? with
  | some p, some q =>
    let x := if m.leftSecond then p.2 else p.1
    let z := if m.leftSecond then p.1 else p.2
    let y := if m.rightSecond then q.2 else q.1
    let w := if m.rightSecond then q.1 else q.2
    if x = y then 0
    else if k = m.boundary then (if x = z then 1 else 0) + (if y = z then 1 else 0)
    else if k = m.boundary + 1 then (if y = w then 1 else 0) + (if x = w then 1 else 0)
    else 0
  | _, _ => 0

theorem pileStepEvents_nonneg (k : Nat) (s : List (Nat × Nat)) (m : Move) :
    0 ≤ pileStepEvents k s m := by
  unfold pileStepEvents
  cases s[m.boundary]? with
  | none => simp only [Int.le_refl]
  | some p =>
    cases s[m.boundary + 1]? with
    | none => simp only [Int.le_refl]
    | some q =>
      dsimp only
      by_cases hxy : (if m.leftSecond then p.2 else p.1) = (if m.rightSecond then q.2 else q.1)
      · simp [hxy]
      · simp only [hxy, ↓reduceIte]
        by_cases hk1 : k = m.boundary
        · simp only [hk1, ↓reduceIte]; split <;> split <;> omega
        · by_cases hk2 : k = m.boundary + 1
          · simp only [hk1, hk2, ↓reduceIte]; split <;> split <;> omega
          · simp [hk1, hk2]

def pileSeqEvents (k : Nat) : List (Nat × Nat) → List Move → Int
  | _, [] => 0
  | s, m :: ms =>
    match stepMove s m with
    | some s' => pileStepEvents k s m + pileSeqEvents k s' ms
    | none => 0

theorem pileSeqEvents_nonneg (k : Nat) (s : List (Nat × Nat)) (ms : List Move) :
    0 ≤ pileSeqEvents k s ms := by
  induction ms generalizing s with
  | nil => simp [pileSeqEvents]
  | cons m ms ih =>
    unfold pileSeqEvents
    cases stepMove s m with
    | none => simp
    | some s1 =>
      dsimp only
      have h1 := pileStepEvents_nonneg k s m
      have h2 := ih s1
      omega

def sumOver (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumOver f n + f n

theorem sumOver_add (f g : Nat → Int) (n : Nat) :
    sumOver (fun k => f k + g k) n = sumOver f n + sumOver g n := by
  induction n with
  | zero => simp [sumOver]
  | succ n ih => simp [sumOver, ih]; omega

theorem sumOver_zero (n : Nat) : sumOver (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumOver, ih]

theorem sumOver_single (n i : Nat) (a : Int) (hi : i < n) :
    sumOver (fun k => if k = i then a else 0) n = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold sumOver
    by_cases he : n = i
    · subst he
      have hz : sumOver (fun k => if k = n then a else 0) n = 0 := by
        have hzero : ∀ m, m ≤ n → sumOver (fun k => if k = n then a else 0) m = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            unfold sumOver
            rw [ihm (by omega)]
            simp [show m ≠ n by omega]
        exact hzero n (Nat.le_refl n)
      simp [hz]
    · rw [ih (by omega)]
      simp [he]

theorem sumOver_two_points (n i : Nat) (a b : Int) (hi : i + 1 < n) :
    sumOver (fun k => if k = i then a else if k = i + 1 then b else 0) n = a + b := by
  have heq : (fun k => if k = i then a else if k = i + 1 then b else 0) =
      (fun k => (if k = i then a else 0) + (if k = i + 1 then b else 0)) := by
    funext k
    by_cases h1 : k = i
    · subst h1; simp [show k ≠ k + 1 by omega]
    · simp [h1]
  rw [heq, sumOver_add, sumOver_single n i a (by omega), sumOver_single n (i + 1) b hi]

theorem sumOver_pileStepEvents (s : List (Nat × Nat)) (m : Move) :
    sumOver (fun k => pileStepEvents k s m) s.length = stepEvents s m := by
  unfold pileStepEvents stepEvents
  cases hp : s[m.boundary]? with
  | none =>
    simp only [hp]
    exact sumOver_zero s.length
  | some p =>
    cases hq : s[m.boundary + 1]? with
    | none =>
      simp only [hp, hq]
      exact sumOver_zero s.length
    | some q =>
      have hi : m.boundary + 1 < s.length :=
        Nat.lt_of_not_ge fun hge => by
          have hnone := List.getElem?_eq_none hge
          simp [hnone] at hq
      simp only [hp, hq]
      by_cases hxy : (if m.leftSecond then p.2 else p.1) = (if m.rightSecond then q.2 else q.1)
      · simp only [hxy, ↓reduceIte]
        exact sumOver_zero s.length
      · simp only [hxy, ↓reduceIte, moveEvents]
        rw [sumOver_two_points s.length m.boundary _ _ hi]
        omega

theorem sumOver_pileSeqEvents {s s' : List (Nat × Nat)} {ms : List Move}
    (h : applyMoves s ms = some s') :
    sumOver (fun k => pileSeqEvents k s ms) s.length = seqEvents s ms := by
  induction ms generalizing s with
  | nil =>
    simp only [pileSeqEvents, seqEvents]
    exact sumOver_zero s.length
  | cons m ms ih =>
    unfold applyMoves at h
    cases hm : stepMove s m with
    | none => simp [hm] at h
    | some s1 =>
      simp [hm] at h
      have hlen : s1.length = s.length := stepMove_length hm
      have hs1 := ih h
      rw [hlen] at hs1
      have hrec : (fun k => pileSeqEvents k s (m :: ms)) =
          (fun k => pileStepEvents k s m + pileSeqEvents k s1 ms) := by
        funext k; simp [pileSeqEvents, hm]
      rw [hrec, sumOver_add, sumOver_pileStepEvents, hs1]
      simp [seqEvents, hm]

/-- Predicate: some move in `seq` modifies pile `k` (i.e. `k = m.boundary` or `k = m.boundary + 1`). -/
def touchesPile (k : Nat) : List Move → Prop
  | [] => False
  | m :: ms => (k = m.boundary ∨ k = m.boundary + 1) ∨ touchesPile k ms

theorem inhomog_to_homog_events {k : Nat} {s s' : List (Nat × Nat)} {ms : List Move}
    (h : applyMoves s ms = some s')
    (p0 p1 : Nat × Nat) (h0 : s[k]? = some p0) (h1 : s'[k]? = some p1)
    (hnh : isHomog p0 = false) (hh : isHomog p1 = true) :
    1 ≤ pileSeqEvents k s ms := by
  induction ms generalizing s p0 with
  | nil =>
    simp [applyMoves] at h; subst h
    rw [h0] at h1; cases h1; rw [hnh] at hh; contradiction
  | cons m ms ih =>
    unfold applyMoves at h
    cases hm : stepMove s m with
    | none => simp [hm] at h
    | some s1 =>
      simp [hm] at h
      obtain ⟨p, q, hp, hq, hxy, hs1⟩ := stepMove_unpack hm
      have hi : m.boundary + 1 < s.length :=
        Nat.lt_of_not_ge fun hge => by
          simp [List.getElem?_eq_none hge] at hq
      have hstep_nn := pileStepEvents_nonneg k s m
      rw [show pileSeqEvents k s (m :: ms) = pileStepEvents k s m + pileSeqEvents k s1 ms by
        simp [pileSeqEvents, hm]]
      by_cases hk1 : k = m.boundary
      · subst hk1
        have hnew : s1[m.boundary]? = some ((if m.rightSecond then q.2 else q.1), (if m.leftSecond then p.1 else p.2)) := by
          rw [hs1, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
        by_cases hyz : (if m.rightSecond then q.2 else q.1) = (if m.leftSecond then p.1 else p.2)
        · have hs_ge : 1 ≤ pileStepEvents m.boundary s m := by
            unfold pileStepEvents
            rw [hp, hq]
            dsimp only
            rw [if_neg hxy, if_pos rfl, if_pos hyz]
            split <;> omega
          have hr := pileSeqEvents_nonneg m.boundary s1 ms
          omega
        · have hr := ih h _ hnew (by simp [isHomog, hyz])
          omega
      · by_cases hk2 : k = m.boundary + 1
        · subst hk2
          have hnew : s1[m.boundary + 1]? = some ((if m.leftSecond then p.2 else p.1), (if m.rightSecond then q.1 else q.2)) := by
            rw [hs1, List.getElem?_set_self (by simp; omega)]
          by_cases hxw : (if m.leftSecond then p.2 else p.1) = (if m.rightSecond then q.1 else q.2)
          · have hs_ge : 1 ≤ pileStepEvents (m.boundary + 1) s m := by
              unfold pileStepEvents
              rw [hp, hq]
              dsimp only
              rw [if_neg hxy, if_neg (by omega), if_pos rfl, if_pos hxw]
              split <;> omega
            have hr := pileSeqEvents_nonneg (m.boundary + 1) s1 ms
            omega
          · have hr := ih h _ hnew (by simp [isHomog, hxw])
            omega
        · have hnew : s1[k]? = some p0 := by
            rw [hs1, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h0]
          have hr := ih h p0 hnew hnh
          omega

theorem touched_pile_events_ge_two {k : Nat} {s s' : List (Nat × Nat)} {ms : List Move}
    (h : applyMoves s ms = some s')
    (p0 p1 : Nat × Nat) (h0 : s[k]? = some p0) (h1 : s'[k]? = some p1)
    (hh0 : isHomog p0 = true) (hh1 : isHomog p1 = true)
    (ht : touchesPile k ms) :
    2 ≤ pileSeqEvents k s ms := by
  induction ms generalizing s p0 with
  | nil => contradiction
  | cons m ms ih =>
    unfold applyMoves at h
    cases hm : stepMove s m with
    | none => simp [hm] at h
    | some s1 =>
      simp [hm] at h
      obtain ⟨p, q, hp, hq, hxy, hs1⟩ := stepMove_unpack hm
      have hi : m.boundary + 1 < s.length :=
        Nat.lt_of_not_ge fun hge => by
          simp [List.getElem?_eq_none hge] at hq
      rw [show pileSeqEvents k s (m :: ms) = pileStepEvents k s m + pileSeqEvents k s1 ms by
        simp [pileSeqEvents, hm]]
      by_cases hk1 : k = m.boundary
      · subst hk1
        rw [h0] at hp; cases hp
        have hxz : (if m.leftSecond then p0.2 else p0.1) = (if m.leftSecond then p0.1 else p0.2) := by
          simp [isHomog] at hh0; cases m.leftSecond <;> simp [hh0]
        have hyz : (if m.rightSecond then q.2 else q.1) ≠ (if m.leftSecond then p0.1 else p0.2) := by
          intro heq; exact hxy (hxz.trans heq.symm)
        have hnew : s1[m.boundary]? = some ((if m.rightSecond then q.2 else q.1), (if m.leftSecond then p0.1 else p0.2)) := by
          rw [hs1, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
        have hrest := inhomog_to_homog_events h _ _ hnew h1 (by simp [isHomog]; exact hyz) hh1
        have hst : pileStepEvents m.boundary s m = 1 := by
          unfold pileStepEvents
          rw [h0, hq]; dsimp only
          rw [if_neg hxy, if_pos rfl, if_pos hxz, if_neg hyz]; rfl
        omega
      · by_cases hk2 : k = m.boundary + 1
        · subst hk2
          rw [h0] at hq; cases hq
          have hyw : (if m.rightSecond then p0.2 else p0.1) = (if m.rightSecond then p0.1 else p0.2) := by
            simp [isHomog] at hh0; cases m.rightSecond <;> simp [hh0]
          have hxw : (if m.leftSecond then p.2 else p.1) ≠ (if m.rightSecond then p0.1 else p0.2) := by
            intro heq; exact hxy (heq.trans hyw.symm)
          have hnew : s1[m.boundary + 1]? = some ((if m.leftSecond then p.2 else p.1), (if m.rightSecond then p0.1 else p0.2)) := by
            rw [hs1, List.getElem?_set_self (by simp; omega)]
          have hrest := inhomog_to_homog_events h _ _ hnew h1 (by simp [isHomog, hxw]) hh1
          have hst : pileStepEvents (m.boundary + 1) s m = 1 := by
            simp [pileStepEvents, hp, h0, hxy, hyw, hxw]
          omega
        · have ht' : touchesPile k ms := by
            cases ht with
            | inl hc => cases hc <;> contradiction
            | inr h' => exact h'
          have hnew : s1[k]? = some p0 := by
            rw [hs1, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h0]
          have hrest := ih h p0 hnew hh0 ht'
          have hst : pileStepEvents k s m = 0 := by
            simp [pileStepEvents, hp, hq, hxy, hk1, hk2]
          omega

theorem changed_pile_touched {k : Nat} {s s' : List (Nat × Nat)} {ms : List Move}
    (h : applyMoves s ms = some s') (hne : s[k]? ≠ s'[k]?) :
    touchesPile k ms := by
  induction ms generalizing s with
  | nil => simp [applyMoves] at h; subst h; contradiction
  | cons m ms ih =>
    unfold applyMoves at h
    cases hm : stepMove s m with
    | none => simp [hm] at h
    | some s1 =>
      simp [hm] at h
      by_cases hk : k = m.boundary ∨ k = m.boundary + 1
      · exact Or.inl hk
      · right
        apply ih h
        obtain ⟨_, _, _, _, _, hs1⟩ := stepMove_unpack hm
        have hk1 : k ≠ m.boundary := fun hc => hk (Or.inl hc)
        have hk2 : k ≠ m.boundary + 1 := fun hc => hk (Or.inr hc)
        rw [hs1, List.getElem?_set_ne hk2.symm, List.getElem?_set_ne hk1.symm]
        exact hne

/-- Does card value `v` appear anywhere in the first `k` piles? -/
def hasCardInPrefix (v : Nat) : Nat → List (Nat × Nat) → Bool
  | 0, _ => false
  | _, [] => false
  | k + 1, p :: ps => (p.1 == v || p.2 == v) || hasCardInPrefix v k ps

private theorem hasCardInPrefix_adj_eq (v k : Nat) (pre suf : List (Nat × Nat))
    (b1 b2 c1 c2 : Nat × Nat)
    (hneq : pre.length + 1 ≠ k)
    (hswap : ((b1.1 == v || b1.2 == v) || (b2.1 == v || b2.2 == v)) =
             ((c1.1 == v || c1.2 == v) || (c2.1 == v || c2.2 == v))) :
    hasCardInPrefix v k (pre ++ b1 :: b2 :: suf) =
    hasCardInPrefix v k (pre ++ c1 :: c2 :: suf) := by
  induction pre generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero => simp at hneq
      | succ k'' =>
        simp only [List.nil_append, hasCardInPrefix]
        rw [← Bool.or_assoc, hswap, Bool.or_assoc]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.cons_append, hasCardInPrefix]
      congr 1
      exact ih k' (by simp at hneq; omega)

theorem hasCardInPrefix_unchanged (v k : Nat) (s : List (Nat × Nat)) (m : Move)
    (s' : List (Nat × Nat)) (h : stepMove s m = some s') (hneq : m.boundary + 1 ≠ k) :
    hasCardInPrefix v k s' = hasCardInPrefix v k s := by
  obtain ⟨p, q, hp, hq, _, hs'⟩ := stepMove_unpack h
  obtain ⟨pre, suf, hlen, hs⟩ := list_split_adj s m.boundary p q hp hq
  rw [hs', hs, ← hlen, set_adj_eq]
  apply hasCardInPrefix_adj_eq v k pre suf _ _ p q (by omega)
  cases hls : m.leftSecond <;> cases hrs : m.rightSecond <;>
  simp [hls, hrs] <;>
  cases (p.1 == v) <;> cases (p.2 == v) <;>
  cases (q.1 == v) <;> cases (q.2 == v) <;> rfl

theorem card_leaves_prefix_touches {v k : Nat} {s s' : List (Nat × Nat)} {ms : List Move}
    (h : applyMoves s ms = some s')
    (h0 : hasCardInPrefix v k s = true) (h1 : hasCardInPrefix v k s' = false) :
    touchesPile k ms := by
  induction ms generalizing s with
  | nil => simp [applyMoves] at h; subst h; rw [h0] at h1; contradiction
  | cons m ms ih =>
    unfold applyMoves at h
    cases hm : stepMove s m with
    | none => simp [hm] at h
    | some s1 =>
      simp [hm] at h
      by_cases hcross : m.boundary + 1 = k
      · exact Or.inl (Or.inr hcross.symm)
      · right
        apply ih h
        rw [hasCardInPrefix_unchanged v k s m s1 hm hcross]
        exact h0

theorem every_pile_touched {n k : Nat} {seq : List Move}
    (hn : 2 ≤ n) (hk : k < n) (h : ReachesGoal n seq) :
    touchesPile k seq := by
  unfold ReachesGoal at h
  by_cases hmid : n - k = k + 1
  · have hk_pos : 0 < k := by omega
    apply card_leaves_prefix_touches (v := n) (k := k) h
    · have hp : (initState n) = (n, n) :: (List.range (n - 1)).map (fun i => (n - (i + 1), n - (i + 1))) := by
        cases n with
        | zero => omega
        | succ n' => simp [initState, List.range_succ_eq_map]
      rw [hp]
      cases k with
      | zero => omega
      | succ k' => simp [hasCardInPrefix]
    · have hno : ∀ (m : Nat) (xs : List (Nat × Nat)),
          (∀ p, p ∈ xs.take m → p.1 < n ∧ p.2 < n) → hasCardInPrefix n m xs = false := by
        intro m xs hlt
        induction m generalizing xs with
        | zero => rfl
        | succ m' ihm =>
          cases xs with
          | nil => rfl
          | cons x xs' =>
            have hx := hlt x (by simp)
            have hxs' : ∀ p, p ∈ xs'.take m' → p.1 < n ∧ p.2 < n :=
              fun p hp => hlt p (by simp [hp])
            simp [hasCardInPrefix, show x.1 ≠ n by omega, show x.2 ≠ n by omega, ihm xs' hxs']
      apply hno
      intro p hp
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
      have hik : i < k := by simp [List.length_take] at hi; omega
      rw [List.getElem_take] at hget
      have hidx : (goalState n)[i]? = some p := by
        rw [List.getElem?_eq_getElem (by simp [goalState]; omega), hget]
      simp [goalState, show i < n by omega] at hidx
      cases hidx
      omega
  · apply changed_pile_touched h
    simp [initState, goalState, hk]
    omega

theorem crossWith_init (c m : Nat) (hc : m < c) :
    crossWith (c, c) ((List.range m).map (fun i => (m - i, m - i))) = 4 * (m : Int) := by
  induction m with
  | zero => simp [crossWith]
  | succ m' ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [crossWith, pairCross, sgn, show m' + 1 < c by omega,
      Nat.sub_zero, ↓reduceIte]
    have hcongr : (List.map ((fun i => (m' + 1 - i, m' + 1 - i)) ∘ Nat.succ) (List.range m')) =
        (List.range m').map (fun i => (m' - i, m' - i)) := by
      apply List.map_congr_left
      intro x _
      simp [Nat.succ_sub_succ]
    rw [hcongr, ih (by omega)]
    omega

theorem twoPsi_initState (n : Nat) :
    twoPsi (initState n) = 2 * (n : Int) * ((n : Int) - 1) := by
  unfold initState
  induction n with
  | zero => simp [twoPsi]
  | succ n' ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [twoPsi, Nat.sub_zero]
    have hcongr : (List.map ((fun i => (n' + 1 - i, n' + 1 - i)) ∘ Nat.succ) (List.range n')) =
        (List.range n').map (fun i => (n' - i, n' - i)) := by
      apply List.map_congr_left
      intro x _
      simp [Nat.succ_sub_succ]
    rw [hcongr, crossWith_init (n' + 1) n' (by omega), ih]
    have hmul : 2 * ((n' : Int) + 1) * ((n' : Int) + 1 - 1) =
        4 * (n' : Int) + 2 * (n' : Int) * ((n' : Int) - 1) := by
      rw [show (n' : Int) + 1 - 1 = (n' : Int) by omega]
      rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_sub, Int.mul_one]
      omega
    simpa [Int.natCast_succ] using hmul.symm

theorem crossWith_goal_shift (c shift m : Nat) (hc : c < shift + 1) :
    crossWith (c, c) ((List.range m).map (fun i => (shift + 1 + i, shift + 1 + i))) = -(4 * (m : Int)) := by
  induction m generalizing shift with
  | zero => simp [crossWith]
  | succ m' ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [crossWith, pairCross, sgn, show ¬(c > shift + 1) by omega,
      show c < shift + 1 by omega, Nat.add_zero, ↓reduceIte]
    have hcongr : (List.map ((fun i => (shift + 1 + i, shift + 1 + i)) ∘ Nat.succ) (List.range m')) =
        (List.range m').map (fun i => ((shift + 1) + 1 + i, (shift + 1) + 1 + i)) := by
      apply List.map_congr_left
      intro x _
      simp [Nat.add_comm, Nat.add_left_comm]
    rw [hcongr, ih (shift + 1) (by omega)]
    omega

theorem twoPsi_goal_shift (shift m : Nat) :
    twoPsi ((List.range m).map (fun i => (shift + 1 + i, shift + 1 + i))) =
      -(2 * (m : Int) * ((m : Int) - 1)) := by
  induction m generalizing shift with
  | zero => simp [twoPsi]
  | succ m' ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [twoPsi, Nat.add_zero]
    have hcongr : (List.map ((fun i => (shift + 1 + i, shift + 1 + i)) ∘ Nat.succ) (List.range m')) =
        (List.range m').map (fun i => ((shift + 1) + 1 + i, (shift + 1) + 1 + i)) := by
      apply List.map_congr_left
      intro x _
      simp [Nat.add_comm, Nat.add_left_comm]
    rw [hcongr, crossWith_goal_shift (shift + 1) (shift + 1) m' (by omega), ih (shift + 1)]
    have hmul : -(4 * (m' : Int)) + -(2 * (m' : Int) * ((m' : Int) - 1)) =
        -(2 * ((m' : Int) + 1) * ((m' : Int) + 1 - 1)) := by
      rw [show (m' : Int) + 1 - 1 = (m' : Int) by omega]
      rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_sub, Int.mul_one]
      omega
    simpa [Int.natCast_succ] using hmul

theorem twoPsi_goalState (n : Nat) :
    twoPsi (goalState n) = -(2 * (n : Int) * ((n : Int) - 1)) := by
  have h := twoPsi_goal_shift 0 n
  have heq : (List.range n).map (fun i => (0 + 1 + i, 0 + 1 + i)) = goalState n := by
    unfold goalState
    apply List.map_congr_left
    intro x _
    simp [Nat.add_comm]
  rw [← heq]
  exact h

theorem sumOver_ge_const (f : Nat → Int) (m : Nat) (c : Int)
    (h : ∀ k, k < m → c ≤ f k) : c * (m : Int) ≤ sumOver f m := by
  induction m with
  | zero => simp [sumOver]
  | succ m' ih =>
    simp only [sumOver, Int.natCast_succ, Int.mul_add, Int.mul_one]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m' (by omega)
    omega

/-- Winkler's general lower bound for OEIS A013927 (Strehler Theorem 3):
    for every `n ≥ 2` and every legal sequence reversing `{1,1},...,{n,n}`,
    `2 * n * n ≤ 3 * seq.length + n`, i.e., `seq.length ≥ ceil(n * (2 * n - 1) / 3)`. -/
theorem winkler_lower_bound (n : Nat) (hn : 2 ≤ n) (seq : List Move) (h : ReachesGoal n seq) :
    2 * n * n ≤ 3 * seq.length + n := by
  have hbal := applyMoves_balance h
  rw [twoPsi_initState, twoPsi_goalState] at hbal
  have hev_eq := sumOver_pileSeqEvents h
  rw [initState_length] at hev_eq
  have hev_lb : 2 * (n : Int) ≤ sumOver (fun k => pileSeqEvents k (initState n) seq) n := by
    apply sumOver_ge_const
    intro k hk
    have ht := every_pile_touched hn hk h
    have h0 : (initState n)[k]? = some (n - k, n - k) := by
      simp [initState, hk]
    have h1 : (goalState n)[k]? = some (k + 1, k + 1) := by
      simp [goalState, hk]
    exact touched_pile_events_ge_two h (n - k, n - k) (k + 1, k + 1) h0 h1
      (by simp [isHomog]) (by simp [isHomog]) ht
  rw [hev_eq] at hev_lb
  have hnn : 2 * (n : Int) * ((n : Int) - 1) = 2 * (n : Int) * (n : Int) - 2 * (n : Int) := by
    rw [Int.mul_sub, Int.mul_one]
  rw [hnn] at hbal
  have hint : 2 * (n : Int) * (n : Int) ≤ 3 * (seq.length : Int) + (n : Int) := by
    omega
  exact_mod_cast hint

end A013927
