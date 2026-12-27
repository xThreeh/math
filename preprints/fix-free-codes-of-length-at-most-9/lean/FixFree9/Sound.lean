import FixFree9.Check
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! The checker is sound: what it accepts gives a fix-free code. -/

namespace FixFree9

/-- `v`, of length `l`, starts or ends the word `w` of length `m`. -/
def Conf (v w : ℕ) : Prop :=
  ∃ l m, l ≤ m ∧ 2 ^ l ≤ v ∧ v < 2 ^ (l + 1) ∧ 2 ^ m ≤ w ∧ w < 2 ^ (m + 1) ∧
    (w / 2 ^ (m - l) = v ∨ w % 2 ^ l = v - 2 ^ l)

/-- The state after placing the words of `C`, all of length at most `l`. -/
structure Inv (l : ℕ) (B c : ℕ) (C : List ℕ) : Prop where
  len : ∀ v ∈ C, 2 ≤ v ∧ v < 2 ^ (l + 1)
  nodup : C.Nodup
  free : ∀ v ∈ C, ∀ w ∈ C, Conf v w → v = w
  mask : ∀ v ∈ C, ∀ w < 1024, Conf v w → B.testBit w = true
  count : ((Finset.Ico 512 1024).filter fun w => B.testBit w = true).card ≤ c

theorem tb_eq (B p : ℕ) : tb B p = B.testBit p := by
  unfold tb
  show Nat.beq ((B >>> p) &&& 1) 1 = _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (B / 2 ^ p) with h | h <;> rw [h] <;> rfl

theorem testBit_mark (B p w : ℕ) :
    (Nat.lor B (Nat.shiftLeft 1 p)).testBit w = (B.testBit w || decide (w = p)) := by
  show (B ||| (1 <<< p)).testBit w = _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp [eq_comm]

/-- The marks after a list of positions: a larger mask, and a count that is still a bound. -/
structure Step (ps : List ℕ) (B c B' c' : ℕ) : Prop where
  mono : c ≤ c'
  old : ∀ w, B.testBit w = true → B'.testBit w = true
  new : ∀ p ∈ ps, B'.testBit p = true
  only : ∀ w, B'.testBit w = true → B.testBit w = true ∨ w ∈ ps
  count : ((Finset.Ico 512 1024).filter fun w => B.testBit w = true).card ≤ c →
    ((Finset.Ico 512 1024).filter fun w => B'.testBit w = true).card ≤ c'

theorem Step.nil (B c : ℕ) : Step [] B c B c := ⟨le_rfl, fun _ h => h, by simp, fun _ h => .inl h, fun h => h⟩

theorem Step.trans {ps qs : List ℕ} {B c B₁ c₁ B₂ c₂ : ℕ} (h : Step ps B c B₁ c₁)
    (g : Step qs B₁ c₁ B₂ c₂) : Step (ps ++ qs) B c B₂ c₂ := by
  refine ⟨h.mono.trans g.mono, fun w hw => g.old w (h.old w hw), fun p hp => ?_, fun w hw => ?_, fun hc => g.count (h.count hc)⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact g.old _ (h.new p hp)
    · exact g.new p hp
  · rcases g.only w hw with hw | hw
    · rcases h.only w hw with hw | hw
      · exact .inl hw
      · exact .inr (List.mem_append_left _ hw)
    · exact .inr (List.mem_append_right _ hw)

theorem step_seen {B c p : ℕ} (h : tb B p = true) : Step [p] B c B c := by
  rw [tb_eq] at h
  exact ⟨le_rfl, fun _ h => h, by simpa using h, fun _ h => .inl h, fun h => h⟩

theorem step_new (B c p : ℕ) : Step [p] B c (Nat.lor B (Nat.shiftLeft 1 p)) (Nat.add c 1) := by
  refine ⟨Nat.le_succ c, fun w h => by rw [testBit_mark, h]; rfl, by simp, fun w h => ?_, fun h => ?_⟩
  · simpa using (testBit_mark B p w).symm.trans h
  · refine le_trans (Finset.card_le_card (t := insert p
      ((Finset.Ico 512 1024).filter fun w => B.testBit w = true)) ?_)
      (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right h 1))
    intro w hw
    simp only [Finset.mem_filter, testBit_mark, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert] at hw ⊢
    tauto

theorem step_short (B c : ℕ) {p : ℕ} (hp : p < 512) : Step [p] B c (Nat.lor B (Nat.shiftLeft 1 p)) c := by
  refine ⟨le_rfl, (step_new B c p).old, (step_new B c p).new, (step_new B c p).only, fun h => le_trans (Finset.card_le_card ?_) h⟩
  intro w hw
  simp only [Finset.mem_filter, testBit_mark, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_Ico] at hw ⊢
  exact ⟨hw.1, hw.2.resolve_right (by omega)⟩

theorem mark_step {B c p : ℕ} {k : ℕ → ℕ → Bool} (h : mark B c p k = true) :
    ∃ B' c', Step [p] B c B' c' ∧ k B' c' = true := by
  unfold mark at h
  cases hb : tb B p <;> rw [hb] at h
  · exact ⟨_, _, step_new B c p, h⟩
  · exact ⟨_, _, step_seen hb, h⟩

theorem mark0_step {B c p : ℕ} {k : ℕ → ℕ → Bool} (hp : p < 512) (h : mark0 B c p k = true) :
    ∃ B' c', Step [p] B c B' c' ∧ k B' c' = true := ⟨_, _, step_short B c hp, h⟩

/-- The positions that a new word `v` of length `l` has to mark are enough. -/
def Covers (v : ℕ) (ps : List ℕ) : Prop := ∀ w < 1024, Conf v w → w ∈ ps

theorem level_unique {l m v : ℕ} (h1 : 2 ^ l ≤ v) (h2 : v < 2 ^ (l + 1)) (h3 : 2 ^ m ≤ v)
    (h4 : v < 2 ^ (m + 1)) : l = m := by
  have a := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (h1.trans_lt h4)
  have b := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (h3.trans_lt h2)
  omega

theorem mem_blocked {l v w m : ℕ} (hlm : l ≤ m) (hw : 2 ^ m ≤ w) (hw' : w < 2 ^ (m + 1))
    (h : w / 2 ^ (m - l) = v ∨ w % 2 ^ l = v - 2 ^ l) : w ∈ blocked l v m := by
  have hm : 2 ^ m = 2 ^ (m - l) * 2 ^ l := by rw [← pow_add]; congr 1; omega
  unfold blocked
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h
  · refine ⟨w % 2 ^ (m - l), Nat.mod_lt _ (by positivity), .inl ?_⟩
    rw [← h]; exact (Nat.div_add_mod' _ _).symm
  · refine ⟨(w - 2 ^ m) / 2 ^ l, ?_, .inr ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← hm]; rw [pow_succ] at hw'; omega
    · have e : (w - 2 ^ m) % 2 ^ l = w % 2 ^ l := by
        conv_rhs => rw [← Nat.sub_add_cancel hw, hm, Nat.add_mul_mod_self_right]
        rw [hm]
      have := Nat.div_add_mod' (w - 2 ^ m) (2 ^ l)
      rw [e, h] at this; omega

theorem covers_blocked {l v : ℕ} (h1 : 2 ^ l ≤ v) (h2 : v < 2 ^ (l + 1)) :
    Covers v (v :: (List.range (9 - l)).flatMap fun d => blocked l v (l + 1 + d)) := by
  rintro w hw ⟨l', m, hlm, a1, a2, b1, b2, h⟩
  obtain rfl := level_unique h1 h2 a1 a2
  have hm : m < 10 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (b1.trans_lt hw)
  rcases Nat.eq_or_lt_of_le hlm with rfl | hlt
  · refine List.mem_cons.2 (.inl ?_)
    rcases h with h | h
    · simpa using h
    · have : w % 2 ^ l = w - 2 ^ l := by
        rw [Nat.mod_eq_sub_mod b1, Nat.mod_eq_of_lt]; rw [pow_succ] at b2; omega
      omega
  · refine List.mem_cons.2 (.inr (List.mem_flatMap.2 ⟨m - l - 1, List.mem_range.2 (by omega), ?_⟩))
    rw [show l + 1 + (m - l - 1) = m by omega]
    exact mem_blocked hlm b1 b2 h

theorem Conf.refl {l v : ℕ} (h1 : 2 ^ l ≤ v) (h2 : v < 2 ^ (l + 1)) : Conf v v :=
  ⟨l, l, le_rfl, h1, h2, h1, h2, .inl (by simp)⟩

/-- Placing a free word. -/
theorem Inv.add {l B c B' c' v : ℕ} {C ps : List ℕ} (h : Inv l B c C) (hl : 1 ≤ l) (h1 : 2 ^ l ≤ v)
    (h2 : v < 2 ^ (l + 1)) (h9 : l < 10) (hv : tb B v = false) (hc : Covers v ps) (hs : Step ps B c B' c') :
    Inv l B' c' (v :: C) := by
  rw [tb_eq] at hv
  have hv' : v < 1024 := h2.trans_le (by
    calc 2 ^ (l + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num)
  have no : ∀ u ∈ C, ¬ Conf u v := fun u hu hc => by
    rw [h.mask u hu v hv' hc] at hv; exact absurd hv (by simp)
  have two : 2 ≤ v := le_trans (by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl) h1
  have back : ∀ u ∈ C, Conf v u → False := by
    rintro u hu ⟨l', m, hlm, a1, a2, b1, b2, g⟩
    obtain rfl := level_unique h1 h2 a1 a2
    have : m < l + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (b1.trans_lt (h.len u hu).2)
    obtain rfl : l = m := by omega
    refine no u hu ⟨l, l, le_rfl, b1, b2, a1, a2, ?_⟩
    rcases g with g | g
    · left; simpa using g.symm
    · right
      have e : ∀ x, 2 ^ l ≤ x → x < 2 ^ (l + 1) → x % 2 ^ l = x - 2 ^ l := fun x p q => by
        rw [Nat.mod_eq_sub_mod p, Nat.mod_eq_of_lt]; rw [pow_succ] at q; omega
      rw [e u b1 b2] at g; rw [e v a1 a2, g]
  refine ⟨?_, List.nodup_cons.2 ⟨fun hu => no v hu (Conf.refl h1 h2), h.nodup⟩, ?_, ?_, hs.count h.count⟩
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨two, h2⟩
    · exact h.len u hu
  · intro u hu w hw g
    rcases List.mem_cons.1 hu with e | hu' <;> rcases List.mem_cons.1 hw with e' | hw'
    · rw [e, e']
    · subst e; exact (back w hw' g).elim
    · subst e'; exact (no u hu' g).elim
    · exact h.free u hu' w hw' g
  · intro u hu w hw g
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hs.new w (hc w hw g)
    · exact hs.old w (h.mask u hu w hw g)

theorem Inv.up {l B c : ℕ} {C : List ℕ} (h : Inv l B c C) : Inv (l + 1) B c C :=
  ⟨fun v hv => ⟨(h.len v hv).1, (h.len v hv).2.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩,
    h.nodup, h.free, h.mask, h.count⟩

theorem inv_zero : Inv 1 0 0 [] := ⟨by simp, by simp, by simp, by simp, by simp⟩

/-- `ns` counts the words of lengths `ns.length`, ..., 2, 1. -/
def lens : List ℕ → List ℕ
  | [] => []
  | n :: ns => List.replicate n (ns.length + 1) ++ lens ns

/-- The code `C` has the counts `ns`. -/
def Has (C : List ℕ) (ns : List ℕ) : Prop := C.map Nat.log2 = lens ns

/-- There is a fix-free code with the counts `ns`. -/
def Good (ns : List ℕ) : Prop :=
  ∃ C : List ℕ, (∀ v ∈ C, 2 ≤ v) ∧ C.Nodup ∧ (∀ v ∈ C, ∀ w ∈ C, Conf v w → v = w) ∧ Has C ns

theorem log2_of {l v : ℕ} (h1 : 2 ^ l ≤ v) (h2 : v < 2 ^ (l + 1)) : Nat.log2 v = l := by
  have : v ≠ 0 := by have := Nat.two_pow_pos l; omega
  exact level_unique (Nat.log2_self_le this) Nat.lt_log2_self h1 h2

theorem Has.add {C : List ℕ} {n v : ℕ} {ns : List ℕ} (h : Has C (n :: ns))
    (h1 : 2 ^ (ns.length + 1) ≤ v) (h2 : v < 2 ^ (ns.length + 1 + 1)) : Has (v :: C) ((n + 1) :: ns) := by
  unfold Has at *
  rw [List.map_cons, h, log2_of h1 h2]; simp [lens, List.replicate_succ]

theorem Has.up {C ns : List ℕ} (h : Has C ns) : Has C (0 :: ns) := by unfold Has at *; simpa [lens] using h

/-- The last length: there are enough free words. -/
theorem Inv.last {B c r : ℕ} {C ns : List ℕ} (h : Inv 8 B c C) (hn : ns.length = 8) (hs : Has C ns)
    (hr : c + r ≤ 512) : Good (r :: ns) := by
  classical
  let F := (Finset.Ico 512 1024).filter fun w => ¬ B.testBit w = true
  have hF : r ≤ F.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.Ico 512 1024) (fun w => B.testBit w = true)
    have e : (Finset.Ico 512 1024).card = 512 := by simp
    have := h.count
    show r ≤ ((Finset.Ico 512 1024).filter fun w => ¬ B.testBit w = true).card
    omega
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hF
  have hT' : ∀ w ∈ T.toList, 512 ≤ w ∧ w < 1024 ∧ ¬ B.testBit w = true := fun w hw => by
    have := hT (Finset.mem_toList.1 hw)
    simp only [F, Finset.mem_filter, Finset.mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hlen : ∀ v ∈ C, v < 512 := fun v hv => by simpa using (h.len v hv).2
  refine ⟨T.toList ++ C, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · have := hT' v hv; omega
    · exact (h.len v hv).1
  · refine List.nodup_append.2 ⟨T.nodup_toList, h.nodup, fun a ha b hb e => ?_⟩
    have := hT' a ha; have := hlen b hb; omega
  · intro v hv w hw g
    rcases List.mem_append.1 hv with hv | hv <;> rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨l, m, hlm, a1, a2, b1, b2, g⟩ := g
      have p := hT' v hv; have q := hT' w hw
      obtain rfl := level_unique (l := 9) (by norm_num; omega) (by norm_num; omega) a1 a2
      obtain rfl := level_unique (l := 9) (by norm_num; omega) (by norm_num; omega) b1 b2
      rcases g with g | g
      · simpa using g.symm
      · norm_num at g; omega
    · obtain ⟨l, m, hlm, a1, a2, b1, b2, g⟩ := g
      have p := hT' v hv; have q := hlen w hw
      have : 2 ^ l ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hlm
      obtain rfl := level_unique (l := 9) (by norm_num; omega) (by norm_num; omega) a1 a2
      norm_num at this b1; omega
    · exact absurd (h.mask v hv w (hT' w hw).2.1 g) (hT' w hw).2.2
    · exact h.free v hv w hw g
  · unfold Has at *
    rw [List.map_append, hs]
    simp only [lens, hn]
    congr 1
    refine List.eq_replicate_iff.2 ⟨by simp [hc], fun b hb => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
    have := hT' w hw
    exact log2_of (by norm_num; omega) (by norm_num; omega)

/-- The state of the search: once `c` exceeds 512 it says nothing. -/
def St (l B c : ℕ) (ns : List ℕ) : Prop := c ≤ 512 → ∃ C, Inv l B c C ∧ Has C ns

theorem Covers.of_sub {l v : ℕ} {ps : List ℕ} (h1 : 2 ^ l ≤ v) (h2 : v < 2 ^ (l + 1))
    (h : ∀ p ∈ v :: (List.range (9 - l)).flatMap fun d => blocked l v (l + 1 + d), p ∈ ps) : Covers v ps :=
  fun w hw g => h w (covers_blocked h1 h2 w hw g)

theorem St.add {l B c B' c' v n : ℕ} {ns ps : List ℕ} (h : St l B c (n :: ns)) (hn : ns.length + 1 = l)
    (h1 : 2 ^ l ≤ v) (h2 : v < 2 ^ (l + 1)) (h9 : l < 10) (hv : tb B v = false) (hc : Covers v ps)
    (hs : Step ps B c B' c') : St l B' c' ((n + 1) :: ns) := by
  subst hn
  intro hc'
  obtain ⟨C, hi, hh⟩ := h (hs.mono.trans hc')
  exact ⟨v :: C, hi.add (by omega) h1 h2 h9 hv hc hs, hh.add h1 h2⟩

theorem St.up {l B c : ℕ} {ns : List ℕ} (h : St l B c ns) : St (l + 1) B c (0 :: ns) := fun hc =>
  let ⟨C, hi, hh⟩ := h hc; ⟨C, hi.up, hh.up⟩

theorem st_bad {l B : ℕ} {ns : List ℕ} : St l B 1000 ns := fun hc => absurd hc (by norm_num)

theorem add8_sound {B c v n : ℕ} {ns : List ℕ} {k : ℕ → ℕ → Bool} (hn : ns.length = 7)
    (h1 : 256 ≤ v) (h2 : v < 512) (h : St 8 B c (n :: ns)) (hk : add8 B c v k = true) :
    ∃ B' c', St 8 B' c' ((n + 1) :: ns) ∧ k B' c' = true := by
  unfold add8 at hk
  cases hb : tb B v <;> simp only [hb, cond_true, cond_false] at hk
  · obtain ⟨B0, c0, s0, hk⟩ := mark0_step h2 hk
    obtain ⟨B1, c1, s1, hk⟩ := mark_step hk
    obtain ⟨B2, c2, s2, hk⟩ := mark_step hk
    obtain ⟨B3, c3, s3, hk⟩ := mark_step hk
    obtain ⟨B4, c4, s4, hk⟩ := mark_step hk
    refine ⟨B4, c4, h.add (by omega) (by omega) (by omega) (by norm_num) hb ?_
      ((((s0.trans s1).trans s2).trans s3).trans s4), hk⟩
    refine Covers.of_sub (l := 8) (by omega) (by omega) fun p hp => ?_
    simp [blocked, List.range_succ] at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Nat.mul_eq,
      Nat.add_eq]
    omega
  · exact ⟨_, _, st_bad, hk⟩

theorem add7_sound {B c v n : ℕ} {ns : List ℕ} {k : ℕ → ℕ → Bool} (hn : ns.length = 6)
    (h1 : 128 ≤ v) (h2 : v < 256) (h : St 7 B c (n :: ns)) (hk : add7 B c v k = true) :
    ∃ B' c', St 7 B' c' ((n + 1) :: ns) ∧ k B' c' = true := by
  unfold add7 at hk
  cases hb : tb B v <;> simp only [hb, cond_true, cond_false] at hk
  · obtain ⟨B0, c0, s0, hk⟩ := mark0_step (by omega) hk
    obtain ⟨B1, c1, s1, hk⟩ := mark0_step (by simp only [Nat.mul_eq]; omega) hk
    obtain ⟨B2, c2, s2, hk⟩ := mark0_step (by simp only [Nat.mul_eq, Nat.add_eq]; omega) hk
    obtain ⟨B3, c3, s3, hk⟩ := mark0_step (by simp only [Nat.add_eq]; omega) hk
    obtain ⟨B4, c4, s4, hk⟩ := mark0_step (by simp only [Nat.add_eq]; omega) hk
    obtain ⟨B5, c5, s5, hk⟩ := mark_step hk
    obtain ⟨B6, c6, s6, hk⟩ := mark_step hk
    obtain ⟨B7, c7, s7, hk⟩ := mark_step hk
    obtain ⟨B8, c8, s8, hk⟩ := mark_step hk
    obtain ⟨B9, c9, s9, hk⟩ := mark_step hk
    obtain ⟨Ba, ca, sa, hk⟩ := mark_step hk
    obtain ⟨Bb, cb, sb, hk⟩ := mark_step hk
    obtain ⟨Bc, cc, sc, hk⟩ := mark_step hk
    refine ⟨Bc, cc, h.add (by omega) (by omega) (by omega) (by norm_num) hb ?_
      ((((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans
        s9).trans sa).trans sb).trans sc), hk⟩
    refine Covers.of_sub (l := 7) (by omega) (by omega) fun p hp => ?_
    simp [blocked, List.range_succ] at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Nat.mul_eq,
      Nat.add_eq]
    omega
  · exact ⟨_, _, st_bad, hk⟩

theorem marks_step (ps : List ℕ) : ∀ s : ℕ × ℕ, Step ps s.1 s.2 (marks ps s).1 (marks ps s).2 := by
  induction ps with
  | nil => exact fun s => Step.nil _ _
  | cons p ps ih =>
    intro s
    refine Step.trans (ps := [p]) ?_ (ih (cond (tb s.1 p) s
      (Nat.lor s.1 (Nat.shiftLeft 1 p), cond (Nat.ble 512 p) (Nat.add s.2 1) s.2)))
    cases hb : tb s.1 p
    · cases hp : Nat.ble 512 p
      · exact step_short _ _ (by by_contra h; rw [Nat.ble_eq_true_of_le (by omega)] at hp; simp at hp)
      · exact step_new _ _ _
    · exact step_seen hb

theorem addw_sound {l n v : ℕ} {s : ℕ × ℕ} {ns : List ℕ} (hn : ns.length + 1 = l) (h9 : l < 9)
    (h : St l s.1 s.2 (n :: ns)) : St l (addw l s v).1 (addw l s v).2 ((n + 1) :: ns) := by
  unfold addw
  cases hb : (tb s.1 v || Nat.blt v (2 ^ l) || Nat.ble (2 ^ (l + 1)) v)
  · simp only [Bool.or_eq_false_iff] at hb
    obtain ⟨⟨hb, h1⟩, h2⟩ := hb
    have h1 : 2 ^ l ≤ v := by
      by_contra h; rw [show Nat.blt v (2 ^ l) = true from Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
    have h2 : v < 2 ^ (l + 1) := by
      by_contra h; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
    have h3 : v < 512 := h2.trans_le (by
      calc 2 ^ (l + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 512 := by norm_num)
    have m := marks_step ((List.range (9 - l)).flatMap fun d => blocked l v (l + 1 + d))
      (Nat.lor s.1 (Nat.shiftLeft 1 v), s.2)
    have key := h.add hn h1 h2 (by omega) hb (covers_blocked h1 h2) ((step_short s.1 s.2 h3).trans m)
    exact key
  · exact st_bad

theorem foldl_sound {l : ℕ} {ns : List ℕ} (hn : ns.length + 1 = l) (h9 : l < 9) (ws : List ℕ) :
    ∀ (n : ℕ) (s : ℕ × ℕ), St l s.1 s.2 (n :: ns) →
      St l (ws.foldl (addw l) s).1 (ws.foldl (addw l) s).2 ((n + ws.length) :: ns) := by
  induction ws with
  | nil => exact fun n s h => h
  | cons v ws ih =>
    intro n s h
    have := ih (n + 1) (addw l s v) (addw_sound hn h9 h)
    rwa [show n + 1 + ws.length = n + (v :: ws).length by simp; omega] at this

theorem addAll_sound (P : List (List ℕ)) : ∀ (ns : List ℕ) (s : ℕ × ℕ), ns.length + P.length ≤ 8 →
    St ns.length s.1 s.2 ns →
    St (ns.length + P.length) (addAll (ns.length + 1) P s).1 (addAll (ns.length + 1) P s).2 (counts P ++ ns) := by
  induction P with
  | nil => exact fun ns s _ h => h
  | cons ws P ih =>
    intro ns s hl h
    simp only [List.length_cons] at hl
    have := ih ((0 + ws.length) :: ns) _ (by simp only [List.length_cons]; omega)
      (foldl_sound rfl (by omega) ws 0 s h.up)
    simp only [List.length_cons, Nat.zero_add] at this
    rw [show ns.length + (ws :: P).length = ns.length + 1 + P.length by simp; omega]
    simpa [addAll, counts] using this

theorem start_sound (P : List (List ℕ)) (h : P.length ≤ 8) :
    St P.length (addAll 1 P (0, 0)).1 (addAll 1 P (0, 0)).2 (counts P) := by
  have := addAll_sound P [] (0, 0) (by simpa using h)
    (fun _ => ⟨[], ⟨by simp, by simp, by simp, by simp, by simp⟩, rfl⟩)
  simpa using this

/-- What the search shows for the counts `ns`. -/
def Done (E : List (List ℕ)) (ns : List ℕ) : Prop := Good ns ∨ ns ∈ E

theorem chk8_sound {E : List (List ℕ)} {ns : List ℕ} (hn : ns.length = 7) (fuel : ℕ) :
    ∀ B c r n d, St 8 B c (n :: ns) → chk8 E ns fuel B c r n d = true →
      ∀ m r', 2 * m + r' = r → Done E (r' :: (n + m) :: ns) := by
  induction fuel with
  | zero => intro B c r n d _ h; exact absurd h (by simp [chk8])
  | succ f ih =>
    intro B c r n d hs h m r' hm
    change cond (cond (Nat.ble (Nat.add c r) 512) true (exc E (r :: n :: ns)))
        (cond (Nat.ble 2 r)
          (add8 B c (Nat.add 256 (Nat.mod d 256)) fun B c =>
            chk8 E ns f B c (Nat.sub r 2) (Nat.add n 1) (Nat.div d 256))
          true)
        false = true at h
    cases h1 : cond (Nat.ble (Nat.add c r) 512) true (exc E (r :: n :: ns)) <;> rw [h1] at h
    · exact absurd h (by simp)
    rw [cond_true] at h
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · obtain rfl : r' = r := by omega
      cases h2 : Nat.ble (Nat.add c r') 512 <;> rw [h2] at h1
      · right
        simp only [cond_false, exc, List.any_eq_true, decide_eq_true_eq] at h1
        obtain ⟨e, he, rfl⟩ := h1; exact he
      · left
        have h2 : c + r' ≤ 512 := Nat.le_of_ble_eq_true h2
        obtain ⟨C, hi, hh⟩ := hs (by omega)
        exact hi.last (by simp [hn]) hh h2
    · rw [Nat.ble_eq_true_of_le (by omega), cond_true] at h
      obtain ⟨B', c', hs', h⟩ := add8_sound hn (Nat.le_add_right _ _)
        (by have : d % 256 < 256 := Nat.mod_lt _ (by norm_num)
            show 256 + d % 256 < 512
            omega) hs h
      have := ih B' c' _ _ _ hs' h (m - 1) r' (by show _ = r - 2; omega)
      rwa [show Nat.add n 1 + (m - 1) = n + m by show n + 1 + (m - 1) = _; omega] at this

theorem chk7_sound {E : List (List ℕ)} {ns : List ℕ} (hn : ns.length = 6) (ds : List ℕ) :
    ∀ B c r n d, St 7 B c (n :: ns) → chk7 E ns ds B c r n d = true →
      ∀ m n8 r', 4 * m + 2 * n8 + r' = r → Done E (r' :: n8 :: (n + m) :: ns) := by
  induction ds with
  | nil => intro B c r n d _ h; exact absurd h (by simp [chk7])
  | cons e ds ih =>
    intro B c r n d hs h m n8 r' hm
    change cond (chk8 E (n :: ns) 193 B c r 0 e)
        (cond (Nat.ble 4 r)
          (add7 B c (Nat.add 128 (Nat.mod d 128)) fun B c =>
            chk7 E ns ds B c (Nat.sub r 4) (Nat.add n 1) (Nat.div d 128))
          true)
        false = true at h
    cases h1 : chk8 E (n :: ns) 193 B c r 0 e <;> rw [h1] at h
    · exact absurd h (by simp)
    rw [cond_true] at h
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have := chk8_sound (by simp [hn]) 193 B c r 0 e hs.up h1 n8 r' (by omega)
      simpa using this
    · rw [Nat.ble_eq_true_of_le (by omega), cond_true] at h
      obtain ⟨B', c', hs', h⟩ := add7_sound hn (Nat.le_add_right _ _)
        (by have : d % 128 < 128 := Nat.mod_lt _ (by norm_num)
            show 128 + d % 128 < 256
            omega) hs h
      have := ih B' c' _ _ _ hs' h (m - 1) n8 r' (by show _ = r - 4; omega)
      rwa [show Nat.add n 1 + (m - 1) = n + m by show n + 1 + (m - 1) = _; omega] at this

theorem chk6_sound {E : List (List ℕ)} {ns : List ℕ} (hn : ns.length = 5) (ds : List (ℕ × ℕ × List ℕ)) :
    ∀ (s : ℕ × ℕ) r n, St 6 s.1 s.2 (n :: ns) → chk6 E ns ds s r n = true →
      ∀ m n7 n8 r', 8 * m + 4 * n7 + 2 * n8 + r' = r → Done E (r' :: n8 :: n7 :: (n + m) :: ns) := by
  induction ds with
  | nil => intro s r n _ h; exact absurd h (by simp [chk6])
  | cons e ds ih =>
    intro s r n hs h m n7 n8 r' hm
    change cond (chk7 E (n :: ns) e.2.2 s.1 s.2 r 0 e.2.1)
        (cond (Nat.ble 8 r) (chk6 E ns ds (addw 6 s e.1) (Nat.sub r 8) (Nat.add n 1)) true)
        false = true at h
    cases h1 : chk7 E (n :: ns) e.2.2 s.1 s.2 r 0 e.2.1 <;> rw [h1] at h
    · exact absurd h (by simp)
    rw [cond_true] at h
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have := chk7_sound (by simp [hn]) _ _ _ _ _ _ hs.up h1 n7 n8 r' (by omega)
      simpa using this
    · rw [Nat.ble_eq_true_of_le (by omega), cond_true] at h
      have := ih _ _ _ (addw_sound (v := e.1) (by omega) (by norm_num) hs) h (m - 1) n7 n8 r'
        (by show _ = r - 8; omega)
      rwa [show Nat.add n 1 + (m - 1) = n + m by show n + 1 + (m - 1) = _; omega] at this

theorem chkStart_sound {E : List (List ℕ)} {P : List (List ℕ)} {d : List (ℕ × ℕ × List ℕ)}
    (hP : P.length = 5) (h : chkStart E (P, d) = true) :
    ∀ n6 n7 n8 r', weight 1 P + 8 * n6 + 4 * n7 + 2 * n8 + r' = 384 →
      Done E (r' :: n8 :: n7 :: n6 :: counts P) := by
  intro n6 n7 n8 r' hs
  unfold chkStart at h
  have h := (Bool.and_eq_true_iff.1 h).2
  have := chk6_sound (by simp [counts, hP]) d _ _ 0
    (by have := (start_sound P (by omega)).up; rwa [hP] at this) h n6 n7 n8 r'
    (by show _ = 384 - weight 1 P; omega)
  simpa using this

theorem chkCode_sound {P : List (List ℕ)} (h : chkCode P = true) : Good ((384 - weight 1 P) :: counts P) := by
  unfold chkCode at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h2 : _ + _ ≤ _ := Nat.le_of_ble_eq_true h.2
  obtain ⟨C, hi, hh⟩ := start_sound P (by omega) (by omega)
  rw [h.1.1] at hi
  exact hi.last (by simp [counts, h.1.1]) hh h2

end FixFree9
