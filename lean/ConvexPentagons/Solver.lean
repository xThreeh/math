import ConvexPentagons.Words

/-!
The solver does its leaf at every choice of positions whose cost is within the bound.
-/
open Finset
namespace ConvexPentagons

/-- The points in the list. -/
def Vars.names : Vars → List ℕ
  | .cons b _ _ _ _ _ t => b :: t.names
  | _ => []

/-- The rows are in range and every sum is the last one. -/
def Vars.Good : Vars → Prop
  | .dead => False
  | .nil _ => True
  | .cons _ s w0 w1 w2 w3 t => (Row.mk w0 w1 w2 w3).Low ∧ s = t.sum ∧ t.Good

theorem Vars.sum_cons (b : ℕ) (s w0 w1 w2 w3 : UInt64) (t : Vars) : (Vars.cons b s w0 w1 w2 w3 t).sum = s := rfl

theorem Vars.push_eq {t : Vars} (h : t.Good) (b : ℕ) (r : Row) (m : UInt64) : t.push b r (m * ones) =
    .cons b t.sum (r.sub (.splat m)).w0 (r.sub (.splat m)).w1 (r.sub (.splat m)).w2 (r.sub (.splat m)).w3 t := by
  cases t with
  | dead => exact h.elim
  | nil => rfl
  | cons => rfl

theorem Row.lower {r : Row} (h : r.Low) : (r.sub (.splat r.min)).Low ∧
    ∀ j < 32, r.min.toNat ≤ r.v j ∧ (r.sub (.splat r.min)).v j = r.v j - r.min.toNat := by
  obtain ⟨h1, h2⟩ := Row.min_le h
  have e : ∀ j < 32, (Row.splat r.min).v j = r.min.toNat := fun j hj => Row.splat_v (by omega) hj
  have l : ∀ j < 32, (Row.splat r.min).v j ≤ r.v j := fun j hj => by rw [e j hj]; exact h2 j hj
  exact ⟨Row.low_sub h l, fun j hj => ⟨h2 j hj, by rw [Row.sub_v l hj, e j hj]⟩⟩

theorem toNat_add_small {s m c : UInt64} (h : s.toNat + m.toNat ≤ c.toNat) : (s + m).toNat = s.toNat + m.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt h c.toNat_lt)

section
variable (w : ℕ → ℕ → ℕ) (ρ : ℕ → ℕ)

/-- What the choice `ρ` costs on the points of the list. -/
def Vars.pot : Vars → ℕ
  | .cons b _ w0 w1 w2 w3 t => (Row.mk w0 w1 w2 w3).v (ρ b) + (t.names.map (w b)).sum + t.pot
  | _ => 0

/-- What it costs once the position of `a` is taken. -/
def Vars.rest (a : ℕ) : Vars → ℕ
  | .cons b _ w0 w1 w2 w3 t => if b = a then t.rest a else
      (Row.mk w0 w1 w2 w3).v (ρ b) + w a b + ((t.names.filter (· ≠ a)).map (w b)).sum + t.rest a
  | _ => 0

/-- What the choice costs at the start. -/
def spend (U : ℕ → Row) : List ℕ → ℕ
  | [] => 0
  | b :: t => (U b).v (ρ b) + (t.map (w b)).sum + spend U t

variable {w ρ}

theorem begin_good {U : ℕ → Row} {cap : UInt64} (hρ : ∀ b, ρ b < 32) : ∀ (l : List ℕ) (s : UInt64), (∀ b ∈ l, (U b).Low) →
    s.toNat + spend w ρ U l ≤ cap.toNat → (begin U cap l s).Good ∧ (begin U cap l s).names = l ∧
      (begin U cap l s).sum.toNat + (begin U cap l s).pot w ρ ≤ s.toNat + spend w ρ U l
  | [], s, _, _ => by simp [begin, Vars.Good, Vars.names, Vars.sum, Vars.pot, spend]
  | b :: t, s, hU, h => by
    obtain ⟨l1, l2⟩ := Row.lower (hU b (by simp))
    obtain ⟨l3, l4⟩ := l2 (ρ b) (hρ b)
    simp only [spend] at h
    have e : (s + (U b).min).toNat = s.toNat + (U b).min.toNat := toNat_add_small (c := cap) (by omega)
    obtain ⟨g1, g2, g3⟩ := begin_good (cap := cap) hρ t (s + (U b).min) (fun c hc => hU c (by simp [hc])) (by omega)
    have hle : s + (U b).min ≤ cap := by rw [UInt64.le_iff_toNat_le]; omega
    simp only [begin]
    rw [if_pos hle, Vars.push_eq g1]
    refine ⟨⟨l1, rfl, g1⟩, by simp [Vars.names, g2], ?_⟩
    simp only [Vars.sum_cons, Vars.pot, spend, g2]
    change _ + ((((U b).sub (.splat (U b).min)).v (ρ b)) + _ + _) ≤ _
    rw [l4]; omega

theorem build_good {W : Array Row} {cap : UInt64} {a : ℕ} (hρ : ∀ b, ρ b < 32) : ∀ (v : Vars) (s : UInt64), v.Good →
    (∀ b ∈ v.names, b ≠ a → (W.getD b full).Low ∧ (W.getD b full).v (ρ b) ≤ w a b) → s.toNat + v.rest w ρ a ≤ cap.toNat →
      (build W cap a v s).Good ∧ (build W cap a v s).names = v.names.filter (· ≠ a) ∧
        (build W cap a v s).sum.toNat + (build W cap a v s).pot w ρ ≤ s.toNat + v.rest w ρ a
  | .dead, _, h, _, _ => h.elim
  | .nil _, s, _, _, _ => by simp [build, Vars.Good, Vars.names, Vars.sum, Vars.pot, Vars.rest]
  | .cons b s' w0 w1 w2 w3 t, s, hv, hW, h => by
    obtain ⟨v1, v2, v3⟩ := hv
    have hW' : ∀ b ∈ t.names, b ≠ a → (W.getD b full).Low ∧ (W.getD b full).v (ρ b) ≤ w a b := fun c hc => hW c (by simp [Vars.names, hc])
    by_cases hb : b = a
    · simp only [Vars.rest, if_pos hb] at h ⊢
      simp only [build, beq_iff_eq, if_pos hb]
      obtain ⟨g1, g2, g3⟩ := build_good hρ t s v3 hW' h
      exact ⟨g1, by rw [g2]; simp [Vars.names, hb], g3⟩
    · simp only [Vars.rest, if_neg hb] at h ⊢
      obtain ⟨w1', w2'⟩ := hW b (by simp [Vars.names]) hb
      set r := Row.add ⟨w0, w1, w2, w3⟩ (W.getD b full) with hr
      have rl : r.Low := Row.low_add _ _
      have rv : r.v (ρ b) ≤ (Row.mk w0 w1 w2 w3).v (ρ b) + w a b := by rw [hr, Row.add_v v1 w1' (hρ b)]; omega
      obtain ⟨l1, l2⟩ := Row.lower rl
      obtain ⟨l3, l4⟩ := l2 (ρ b) (hρ b)
      have e : (s + r.min).toNat = s.toNat + r.min.toNat := toNat_add_small (c := cap) (by omega)
      obtain ⟨g1, g2, g3⟩ := build_good (cap := cap) hρ t (s + r.min) v3 hW' (by omega)
      have hle : s + r.min ≤ cap := by rw [UInt64.le_iff_toNat_le]; omega
      simp only [build, beq_iff_eq, if_neg hb, ← hr]
      rw [if_pos hle, Vars.push_eq g1]
      refine ⟨⟨l1, rfl, g1⟩, by simp [Vars.names, g2, hb], ?_⟩
      simp only [Vars.sum_cons, Vars.pot, g2]
      change _ + ((r.sub (.splat r.min)).v (ρ b) + _ + _) ≤ _
      rw [l4]; omega

theorem Vars.rest_of_notMem {a : ℕ} : ∀ {v : Vars}, a ∉ v.names → v.rest w ρ a = v.pot w ρ + (v.names.map (w a)).sum
  | .dead, _ => rfl
  | .nil _, _ => rfl
  | .cons b s w0 w1 w2 w3 t, h => by
    simp only [Vars.names, List.mem_cons, not_or] at h
    have hf : t.names.filter (· ≠ a) = t.names := List.filter_eq_self.mpr fun c hc => by
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]; rintro rfl; exact h.2 hc
    simp only [Vars.rest, Vars.pot, Vars.names, if_neg (Ne.symm h.1), hf, Vars.rest_of_notMem h.2, List.map_cons, List.sum_cons]
    omega

theorem sum_filter_ne {f : ℕ → ℕ} {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → l.Nodup → (l.map f).sum = f a + ((l.filter (· ≠ a)).map f).sum
  | b :: t, h, hn => by
    rw [List.nodup_cons] at hn
    by_cases hb : b = a
    · subst hb
      have hf : t.filter (· ≠ b) = t := List.filter_eq_self.mpr fun c hc => by
        simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]; rintro rfl; exact hn.1 hc
      rw [List.filter_cons_of_neg (by simp), hf]; simp
    · have ht : a ∈ t := by simpa [Ne.symm hb] using h
      rw [List.filter_cons_of_pos (by simpa using hb)]
      simp only [List.map_cons, List.sum_cons, sum_filter_ne ht hn.2]; omega

theorem get_some {a n : ℕ} {r : Row} (sym : ∀ a < n, ∀ b < n, a ≠ b → w a b = w b a) (ha : a < n) : ∀ {v : Vars}, v.Good → v.names.Nodup →
    (∀ b ∈ v.names, b < n) → get a v = some r → a ∈ v.names ∧ v.pot w ρ = r.v (ρ a) + v.rest w ρ a
  | .dead, _, _, _, h => by simp [get] at h
  | .nil _, _, _, _, h => by simp [get] at h
  | .cons b s w0 w1 w2 w3 t, hv, hn, hb, h => by
    simp only [Vars.names, List.nodup_cons] at hn
    by_cases e : b = a
    · subst e
      simp only [get, beq_self_eq_true, if_true, Option.some.injEq] at h
      subst h
      refine ⟨by simp [Vars.names], ?_⟩
      simp only [Vars.pot, Vars.rest, if_true, Vars.rest_of_notMem hn.1]; omega
    · simp only [get, beq_iff_eq, if_neg e] at h
      obtain ⟨h1, h2⟩ := get_some sym ha hv.2.2 hn.2 (fun c hc => hb c (by simp [Vars.names, hc])) h
      refine ⟨by simp [Vars.names, h1], ?_⟩
      simp only [Vars.pot, Vars.rest, if_neg e, sum_filter_ne (f := w b) h1 hn.2, h2, sym b (hb b (by simp [Vars.names])) a ha e]
      omega

/-! ### All the places of a word -/

theorem lane_zero (x : UInt64) : (x &&& 255).toNat = lane x 0 := by
  rw [UInt64.toNat_and, lane, pow_zero, Nat.div_one]; exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem lane_next (x : UInt64) (j : ℕ) : lane (x >>> 8) j = lane x (j + 1) :=
  lane_down x 8 1 (by rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl) j

variable {σ : Type} {P : σ → Prop}

theorem each_keep {f : ℕ → UInt64 → σ → σ} {m : UInt64} (hf : ∀ i q x, P x → P (f i q x)) :
    ∀ (k o : ℕ) (x : UInt64) (y : σ), P y → P (each f m k o x y)
  | 0, _, _, _, h => h
  | k + 1, o, x, y, h => by
    rw [each]; apply each_keep hf k; split_ifs
    · exact hf _ _ _ h
    · exact h

theorem each_find {f : ℕ → UInt64 → σ → σ} {m : UInt64} (hf : ∀ i q x, P x → P (f i q x)) :
    ∀ (k j o : ℕ) (x : UInt64) (y : σ), j < k → lane x j ≤ m.toNat → (∀ q y, q.toNat = lane x j → P (f (o + j) q y)) → P (each f m k o x y)
  | 0, _, _, _, _, h, _, _ => by omega
  | k + 1, 0, o, x, y, _, hm, h => by
    rw [each]; apply each_keep hf k
    rw [if_pos (by rw [UInt64.le_iff_toNat_le, lane_zero]; exact hm)]
    exact h _ _ (lane_zero x)
  | k + 1, j + 1, o, x, y, hj, hm, h => by
    rw [each]
    refine each_find hf k j (o + 1) _ _ (by omega) (by rw [lane_next]; exact hm) fun q y hq => ?_
    rw [show o + 1 + j = o + (j + 1) by omega]
    exact h q y (by rw [hq, lane_next])

/-! ### The solver -/

variable {W : Array (Array (Array Row))} {cap : UInt64} {leaf : Choice → σ → σ} {fail : σ → σ}

theorem solve_keep (hl : ∀ ch x, P x → P (leaf ch x)) (hf : ∀ x, P (fail x)) :
    ∀ (k : ℕ) (v : Vars) (ch : Choice) (x : σ), P x → P (solve W cap leaf fail k v ch x)
  | 0, .dead, _, _, h => h
  | _ + 1, .dead, _, _, h => h
  | 0, .nil _, _, _, h => hl _ _ h
  | _ + 1, .nil _, _, _, h => hl _ _ h
  | 0, .cons .., _, _, _ => hf _
  | k + 1, .cons b s w0 w1 w2 w3 t, ch, x, h => by
    simp only [solve]
    split
    · exact hf _
    · refine each_keep ?_ _ _ _ _ (each_keep ?_ _ _ _ _ (each_keep ?_ _ _ _ _ (each_keep ?_ _ _ _ _ h))) <;>
        exact fun i q y hy => solve_keep hl hf k _ _ _ hy

theorem solve_find {n : ℕ} (hρ : ∀ b, ρ b < 32) (sym : ∀ a < n, ∀ b < n, a ≠ b → w a b = w b a)
    (hW : ∀ a < n, ∀ b < n, a ≠ b → (((W.getD a #[]).getD (ρ a) #[]).getD b full).Low ∧
      (((W.getD a #[]).getD (ρ a) #[]).getD b full).v (ρ b) = w a b)
    (hl : ∀ ch x, P x → P (leaf ch x)) (hf : ∀ x, P (fail x)) (hr : ∀ ch x, (∀ b < n, ch.find b = ρ b) → P (leaf ch x)) :
    ∀ (k : ℕ) (v : Vars) (ch : Choice) (x : σ), v.Good → v.names.Nodup → (∀ b ∈ v.names, b < n) →
      v.sum.toNat + v.pot w ρ ≤ cap.toNat → (∀ b < n, b ∉ v.names → ch.find b = ρ b) → P (solve W cap leaf fail k v ch x)
  | _, .dead, _, _, h, _, _, _, _ => h.elim
  | 0, .nil _, ch, x, _, _, _, _, h => hr ch x fun b hb => h b hb (by simp [Vars.names])
  | _ + 1, .nil _, ch, x, _, _, _, _, h => hr ch x fun b hb => h b hb (by simp [Vars.names])
  | 0, .cons .., _, _, _, _, _, _, _ => hf _
  | k + 1, .cons b s w0 w1 w2 w3 t, ch, x, hv, hn, hb, hs, hc => by
    simp only [solve]
    split
    · exact hf _
    · rename_i r hg
      set v := Vars.cons b s w0 w1 w2 w3 t with hv'
      set a := pick ((127 - (cap - s)) * ones) 99 0 v with ha'
      have ha : a < n := by
        have : ∀ {a : ℕ} {r : Row} {v : Vars}, get a v = some r → a ∈ v.names := by
          intro a r v h
          induction v with
          | dead => simp [get] at h
          | nil => simp [get] at h
          | cons b s w0 w1 w2 w3 t ih =>
            by_cases e : b = a
            · simp [Vars.names, e]
            · simp only [get, beq_iff_eq, if_neg e] at h
              simp [Vars.names, ih h]
        exact hb a (this hg)
      obtain ⟨g1, g2⟩ := get_some (ρ := ρ) sym ha hv hn hb hg
      have hs' : s.toNat + v.pot w ρ ≤ cap.toNat := hs
      have hm : (cap - s).toNat = cap.toNat - s.toNat := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
      have key : ∀ (q : UInt64) (y : σ), q.toNat = r.v (ρ a) →
          P (solve W cap leaf fail k (build ((W.getD a #[]).getD (ρ a) #[]) cap a v (s + q)) (.cons a (ρ a) ch) y) := by
        intro q y hq
        have e : (s + q).toNat = s.toNat + q.toNat := toNat_add_small (c := cap) (by omega)
        obtain ⟨b1, b2, b3⟩ := build_good (cap := cap) (a := a) (w := w) (W := (W.getD a #[]).getD (ρ a) #[]) hρ v (s + q) hv
          (fun c hc hca => ⟨(hW a ha c (hb c hc) (Ne.symm hca)).1, (hW a ha c (hb c hc) (Ne.symm hca)).2.le⟩) (by omega)
        refine solve_find hρ sym hW hl hf hr k _ _ y b1 (by rw [b2]; exact hn.filter _) ?_ (by omega) ?_
        · intro c hc; rw [b2] at hc; exact hb c (List.mem_of_mem_filter hc)
        · intro c hcl hcn
          rw [b2, List.mem_filter, not_and] at hcn
          by_cases e : a = c
          · subst e; simp [Choice.find]
          · simp only [Choice.find, beq_iff_eq, if_neg e]
            exact hc c hcl fun h => hcn h (by simpa using Ne.symm e)
      have keep : ∀ i q y, P y → P (solve W cap leaf fail k (build ((W.getD a #[]).getD i #[]) cap a v (s + q)) (.cons a i ch) y) :=
        fun i q y hy => solve_keep hl hf k _ _ _ hy
      have hq : r.v (ρ a) ≤ (cap - s).toNat := by rw [hm]; omega
      have h32 := hρ a
      unfold Row.v at hq key
      by_cases c0 : ρ a < 8
      · simp only [if_pos c0] at hq key
        refine each_keep keep _ _ _ _ (each_keep keep _ _ _ _ (each_keep keep _ _ _ _ (each_find keep 8 (ρ a) 0 _ _ c0 hq fun q y h => ?_)))
        rw [zero_add]; exact key q y h
      by_cases c1 : ρ a < 16
      · simp only [if_neg c0, if_pos c1] at hq key
        refine each_keep keep _ _ _ _ (each_keep keep _ _ _ _ (each_find keep 8 (ρ a - 8) 8 _ _ (by omega) hq fun q y h => ?_))
        rw [show 8 + (ρ a - 8) = ρ a by omega]; exact key q y h
      by_cases c2 : ρ a < 24
      · simp only [if_neg c0, if_neg c1, if_pos c2] at hq key
        refine each_keep keep _ _ _ _ (each_find keep 8 (ρ a - 16) 16 _ _ (by omega) hq fun q y h => ?_)
        rw [show 16 + (ρ a - 16) = ρ a by omega]; exact key q y h
      · simp only [if_neg c0, if_neg c1, if_neg c2] at hq key
        refine each_find keep 8 (ρ a - 24) 24 _ _ (by omega) hq fun q y h => ?_
        rw [show 24 + (ρ a - 24) = ρ a by omega]; exact key q y h

end
end ConvexPentagons
