import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace FixFree

/-- A binary code `C : List (List Bool)` is fix-free (bifix-free) if all codewords are distinct
and no codeword is a prefix or suffix of any other codeword. -/
def IsFixFree (C : List (List Bool)) : Prop :=
  C.Nodup ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ (u <+: v) ∧ ¬ (u <:+ v)

/-- Integer Kraft numerator scaled by `2^L`: `∑_{l ∈ ls} 2^(L - l)`. -/
def kraftNum (L : ℕ) (ls : List ℕ) : ℕ :=
  (ls.map (fun l => 2 ^ (L - l))).sum

lemma kraftNum_append (L : ℕ) (ls₁ ls₂ : List ℕ) :
    kraftNum L (ls₁ ++ ls₂) = kraftNum L ls₁ + kraftNum L ls₂ := by
  simp [kraftNum]

lemma kraftNum_replicate_self (L r : ℕ) :
    kraftNum L (List.replicate r L) = r := by
  simp [kraftNum]

lemma isFixFree_take {C : List (List Bool)} (hC : IsFixFree C) (n : ℕ) :
    IsFixFree (C.take n) := by
  refine ⟨hC.1.sublist (List.take_sublist n C), ?_⟩
  intro u hu v hv hne
  exact hC.2 u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) hne

/-- **Theorem 1 (Universal Kraft-Padding Reduction, for all `L ≥ 2`):**
If every length list with lengths in `[1, L]` and exact Kraft sum `3/4` (`kraftNum L ls' = 3 * 2^(L-2)`)
admits a binary fix-free code, then EVERY length list with lengths in `[1, L]` and Kraft sum `≤ 3/4`
admits a binary fix-free code. -/
theorem fixFree_of_exact_threeQuarters (L : ℕ) (hL : 2 ≤ L)
    (hexact : ∀ ls' : List ℕ, (∀ l ∈ ls', 1 ≤ l ∧ l ≤ L) →
      kraftNum L ls' = 3 * 2 ^ (L - 2) →
      ∃ C' : List (List Bool), IsFixFree C' ∧ C'.map List.length = ls') :
    ∀ ls : List ℕ, (∀ l ∈ ls, 1 ≤ l ∧ l ≤ L) →
      kraftNum L ls ≤ 3 * 2 ^ (L - 2) →
      ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls := by
  intro ls hbounds hkraft
  set r := 3 * 2 ^ (L - 2) - kraftNum L ls
  let ls' := ls ++ List.replicate r L
  have hbounds' : ∀ l ∈ ls', 1 ≤ l ∧ l ≤ L := by
    intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact hbounds l h1
    · rw [List.mem_replicate] at h2
      rcases h2 with ⟨_, rfl⟩
      exact ⟨by omega, le_refl _⟩
  have hkraft' : kraftNum L ls' = 3 * 2 ^ (L - 2) := by
    dsimp only [ls']
    rw [kraftNum_append, kraftNum_replicate_self]
    omega
  obtain ⟨C', hC'ff, hC'len⟩ := hexact ls' hbounds' hkraft'
  refine ⟨C'.take ls.length, isFixFree_take hC'ff ls.length, ?_⟩
  rw [List.map_take, hC'len]
  dsimp only [ls']
  simp

/-- Exact Kraft weight of the sharpness boundary profile `1 :: replicate (2^(L-2) + 1) L`:
`3 * 2^(L-2) + 1`, i.e., `3/4 + 2^(-L)`. -/
lemma kraftNum_above_threeQuarters (L : ℕ) (hL : 2 ≤ L) :
    kraftNum L (1 :: List.replicate (2 ^ (L - 2) + 1) L) = 3 * 2 ^ (L - 2) + 1 := by
  simp only [kraftNum, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate,
             Nat.sub_self, pow_zero, smul_eq_mul, mul_one]
  have h1 : L - 1 = (L - 2) + 1 := by omega
  rw [h1, pow_succ]
  omega

/-- Extract the middle `L - 2` bits of a binary word of length `L ≥ 2`. -/
def middleBits (L : ℕ) (w : List Bool) (i : Fin (L - 2)) : Bool :=
  w.getD (i.1 + 1) false

lemma word_eq_of_ends_and_middle {L : ℕ} (hL : 2 ≤ L) {b : Bool} {u v : List Bool}
    (hu : u.length = L) (hv : v.length = L)
    (hu0 : u.head? = some b) (hv0 : v.head? = some b)
    (hul : u.getLast? = some b) (hvl : v.getLast? = some b)
    (hmid : middleBits L u = middleBits L v) : u = v := by
  apply List.ext_getElem (by omega)
  intro i hi_u hi_v
  by_cases h0 : i = 0
  · subst h0
    have h1 : u.head? = some u[0] := List.head?_eq_some_iff.mpr ⟨u.tail, by cases u with | nil => simp at hi_u | cons a t => rfl⟩
    have h2 : v.head? = some v[0] := List.head?_eq_some_iff.mpr ⟨v.tail, by cases v with | nil => simp at hi_v | cons a t => rfl⟩
    rw [hu0] at h1; rw [hv0] at h2
    exact Option.some.inj (h1.symm.trans h2)
  · by_cases hlast : i = L - 1
    · have hu_ne : u ≠ [] := by intro h; subst h; simp at hu; omega
      have hv_ne : v ≠ [] := by intro h; subst h; simp at hv; omega
      have h1 : u.getLast? = some u[u.length - 1] := by
        rw [List.getLast?_eq_getElem?]
        simp [List.getElem?_eq_getElem (show u.length - 1 < u.length by omega)]
      have h2 : v.getLast? = some v[v.length - 1] := by
        rw [List.getLast?_eq_getElem?]
        simp [List.getElem?_eq_getElem (show v.length - 1 < v.length by omega)]
      rw [hul] at h1; rw [hvl] at h2
      have heq : u[u.length - 1] = v[v.length - 1] := Option.some.inj (h1.symm.trans h2)
      have hlen_eq : u.length = v.length := by omega
      have hi1 : i = u.length - 1 := by omega
      have hi2 : i = v.length - 1 := by omega
      calc u[i] = u[u.length - 1] := by congr 1
        _ = v[v.length - 1] := heq
        _ = v[i] := by congr 1; exact hi2.symm
    · have hk : i - 1 < L - 2 := by omega
      have hm := congrFun hmid ⟨i - 1, hk⟩
      simp only [middleBits, show i - 1 + 1 = i by omega, List.getD_eq_getElem?_getD,
                 List.getElem?_eq_getElem hi_u, List.getElem?_eq_getElem hi_v, Option.getD_some] at hm
      exact hm

/-- **Theorem 2 (Universal Sharpness of `3/4`, for all `L ≥ 2`):**
For every `L ≥ 2`, the length multiset with one word of length `1` and `2^(L-2) + 1` words of
length `L` (Kraft sum `3/4 + 2^(-L)`) admits NO binary fix-free code. -/
theorem not_exists_fixFree_above_threeQuarters (L : ℕ) (hL : 2 ≤ L) :
    ¬ ∃ C : List (List Bool), IsFixFree C ∧
      C.map List.length = 1 :: List.replicate (2 ^ (L - 2) + 1) L := by
  rintro ⟨C, hff, hlen⟩
  cases C with
  | nil => simp at hlen
  | cons w₀ rest =>
    simp only [List.map_cons, List.cons.injEq] at hlen
    obtain ⟨hw₀_len, hrest_len⟩ := hlen
    -- w₀ has length 1, so w₀ = [b]
    cases w₀ with
    | nil => simp at hw₀_len
    | cons b tail =>
      cases tail with
      | cons _ _ => simp at hw₀_len
      | nil =>
        have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hff.1).2
        have hcard_rest : rest.toFinset.card = 2 ^ (L - 2) + 1 := by
          rw [List.toFinset_card_of_nodup hnodup_rest]
          have h1 := congrArg List.length hrest_len
          simpa using h1
        have hmem_props : ∀ w ∈ rest,
            w.length = L ∧ w.head? = some (!b) ∧ w.getLast? = some (!b) := by
          intro w hw
          have hw_len : w.length = L := by
            have h1 : w.length ∈ rest.map List.length := List.mem_map.mpr ⟨w, hw, rfl⟩
            rw [hrest_len, List.mem_replicate] at h1
            exact h1.2
          have hne : ([b] : List Bool) ≠ w := by
            intro h; subst h; simp at hw_len; omega
          have hpair := hff.2 [b] (by simp) w (by simp [hw]) hne
          have hhead : w.head? = some (!b) := by
            cases w with
            | nil => simp at hw_len; omega
            | cons a t =>
              simp only [List.head?_cons]
              by_cases hab : a = b
              · subst hab
                exfalso
                exact hpair.1 ⟨t, rfl⟩
              · congr 1; cases a <;> cases b <;> simp_all
          have hlast : w.getLast? = some (!b) := by
            have hne_nil : w ≠ [] := by intro h; subst h; simp at hw_len; omega
            have hsplit : w.dropLast ++ [w.getLast hne_nil] = w := List.dropLast_append_getLast hne_nil
            set a := w.getLast hne_nil
            have hgl : w.getLast? = some a := List.getLast?_eq_some_getLast hne_nil
            rw [hgl]
            by_cases hab : a = b
            · exfalso
              have hpre : [b] <:+ w := ⟨w.dropLast, by rw [← hab]; exact hsplit⟩
              exact hpair.2 hpre
            · congr 1
              cases ha : a <;> cases hb : b <;> simp_all
          exact ⟨hw_len, hhead, hlast⟩
        -- middleBits L is injective on rest.toFinset
        have hinj : Set.InjOn (middleBits L) (rest.toFinset : Set (List Bool)) := by
          intro u hu v hv heq
          have hu' : u ∈ rest := List.mem_toFinset.mp hu
          have hv' : v ∈ rest := List.mem_toFinset.mp hv
          obtain ⟨hu1, hu2, hu3⟩ := hmem_props u hu'
          obtain ⟨hv1, hv2, hv3⟩ := hmem_props v hv'
          exact word_eq_of_ends_and_middle hL hu1 hv1 hu2 hv2 hu3 hv3 heq
        have hle : rest.toFinset.card ≤ Fintype.card (Fin (L - 2) → Bool) := by
          have hsub : rest.toFinset.image (middleBits L) ⊆ Finset.univ := Finset.subset_univ _
          calc rest.toFinset.card
              = (rest.toFinset.image (middleBits L)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset (Fin (L - 2) → Bool)).card := Finset.card_le_card hsub
            _ = Fintype.card (Fin (L - 2) → Bool) := Finset.card_univ
        rw [hcard_rest, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
        omega

/-- **Theorem 3 (Tightness at Exact `3/4` Boundary, for all `L ≥ 2`):**
Reducing `2^(L-2) + 1` by just `1` to `2^(L-2)` (exact Kraft sum `3/4`) DOES admit an explicit
binary fix-free code for every `L ≥ 2`: `[false]` together with all `true :: mid ++ [true]`. -/
theorem exists_fixFree_threeQuarters_boundary (L : ℕ) (hL : 2 ≤ L) :
    ∃ C : List (List Bool), IsFixFree C ∧
      C.map List.length = 1 :: List.replicate (2 ^ (L - 2)) L := by
  let enc : (Fin (L - 2) → Bool) → List Bool :=
    fun f => true :: List.ofFn f ++ [true]
  have henc_inj : Function.Injective enc := by
    intro f g h
    simp only [enc, List.cons_append, List.cons.injEq, true_and, List.append_cancel_right_eq] at h
    exact List.ofFn_injective h
  have henc_len : ∀ f, (enc f).length = L := by
    intro f; simp only [enc, List.cons_append, List.length_cons, List.length_append,
      List.length_ofFn, List.length_nil]; omega
  let rest : List (List Bool) := (Finset.univ : Finset (Fin (L - 2) → Bool)).toList.map enc
  refine ⟨[false] :: rest, ?_, ?_⟩
  · constructor
    · rw [List.nodup_cons]
      refine ⟨?_, (Finset.nodup_toList _).map henc_inj⟩
      intro hmem
      obtain ⟨f, _, hf⟩ := List.mem_map.mp hmem
      have hlen := congrArg List.length hf
      rw [henc_len f] at hlen
      simp at hlen; omega
    · intro u hu v hv hne
      have hnot_pre_suf : ∀ f : Fin (L - 2) → Bool,
          ¬ ([false] <+: enc f) ∧ ¬ ([false] <:+ enc f) ∧
          ¬ (enc f <+: [false]) ∧ ¬ (enc f <:+ [false]) := by
        intro f
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨t, ht⟩; simp [enc] at ht
        · rintro ⟨t, ht⟩
          have hlast := congrArg List.getLast? ht
          simp only [enc, List.cons_append] at hlast
          have h1 : (t ++ [false]).getLast? = some false := by
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
          have h2 : (true :: (List.ofFn f ++ [true])).getLast? = some true := by
            rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
          rw [h1, h2] at hlast
          simp at hlast
        · rintro ⟨t, ht⟩
          have h1 := congrArg List.length ht
          rw [List.length_append, henc_len f] at h1; simp at h1; omega
        · rintro ⟨t, ht⟩
          have h1 := congrArg List.length ht
          rw [List.length_append, henc_len f] at h1; simp at h1; omega
      rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
      · exact (hne rfl).elim
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hv'
        exact ⟨(hnot_pre_suf f).1, (hnot_pre_suf f).2.1⟩
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hu'
        exact ⟨(hnot_pre_suf f).2.2.1, (hnot_pre_suf f).2.2.2⟩
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hu'
        obtain ⟨g, _, rfl⟩ := List.mem_map.mp hv'
        have hlen_eq : (enc f).length = (enc g).length := by rw [henc_len f, henc_len g]
        refine ⟨?_, ?_⟩
        · rintro ⟨t, ht⟩
          have ht0 : t = [] := by
            have h1 := congrArg List.length ht; simp [hlen_eq] at h1; exact h1
          subst ht0; simp at ht; exact hne ht
        · rintro ⟨t, ht⟩
          have ht0 : t = [] := by
            have h1 := congrArg List.length ht; simp [hlen_eq] at h1; exact h1
          subst ht0; simp at ht; exact hne ht
  · simp only [List.map_cons, List.length_singleton, List.cons.injEq, true_and]
    dsimp only [rest]
    rw [List.map_map]
    have hconst : (List.length ∘ enc) = fun _ => L := funext henc_len
    rw [hconst, List.map_const']
    congr 1
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end FixFree
