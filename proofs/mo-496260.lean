import OMAStatements.S_mo_496260
import Mathlib

-- Problem: What's the Kleene–Brouwer order of the Paris–Harrington trees?
-- Disproof: d = 1, r = 2, r' = 3. The map s ↦ 1 :: s embeds KB(T_{1,2}) into the KB-predecessors of [2] in T_{1,3},
-- so type(KB 1 2) < type(KB 1 3) (KB 1 2 is a well-order; if KB 1 3 is not, kbType 1 3 = 0).

namespace OMA.Aux
open OMA.S_mo_496260

noncomputable def enc (s : List ℕ) : ℕ → WithTop ℕ := fun i =>
  if h : i < s.length then ((s[i] : ℕ) : WithTop ℕ) else ⊤

lemma enc_lt {s : List ℕ} {i : ℕ} (x : WithTop ℕ) (h : enc s i < x) : i < s.length := by
  by_contra hc
  simp [enc, hc] at h

lemma enc_of_lt {s : List ℕ} {i : ℕ} (h : i < s.length) : enc s i = ((s[i] : ℕ) : WithTop ℕ) := by
  simp [enc, h]

lemma enc_of_ge {s : List ℕ} {i : ℕ} (h : s.length ≤ i) : enc s i = ⊤ := by
  simp [enc, Nat.not_lt.mpr h]

lemma enc_inj : Function.Injective enc := by
  intro s t h
  have hl : s.length = t.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := congrFun h s.length
      rw [enc_of_ge le_rfl, enc_of_lt hlt] at this
      exact WithTop.top_ne_coe this
    · have := congrFun h t.length
      rw [enc_of_ge le_rfl, enc_of_lt hlt] at this
      exact WithTop.coe_ne_top this
  apply List.ext_getElem hl
  intro i h1 h2
  have := congrFun h i
  rw [enc_of_lt h1, enc_of_lt h2] at this
  exact WithTop.coe_injective this

lemma KB_iff (d r : ℕ) (s t : Tree d r) :
    KB d r s t ↔ toLex (enc s.1) < toLex (enc t.1) := by
  show _ ↔ ∃ i, (∀ j, j < i → enc s.1 j = enc t.1 j) ∧ enc s.1 i < enc t.1 i
  constructor
  · rintro (⟨hp, hne⟩ | ⟨i, hs, ht, htake, hlt⟩)
    · have hle := hp.length_le
      have hlt : t.1.length < s.1.length := by
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd (hp.eq_of_length h) hne
      refine ⟨t.1.length, fun j hj => ?_, ?_⟩
      · rw [enc_of_lt hj, enc_of_lt (lt_trans hj hlt)]
        rw [hp.getElem hj]
      · rw [enc_of_lt hlt, enc_of_ge le_rfl]
        exact WithTop.coe_lt_top _
    · refine ⟨i, fun j hj => ?_, ?_⟩
      · rw [enc_of_lt (lt_trans hj hs), enc_of_lt (lt_trans hj ht)]
        have h1 : (s.1.take i)[j]'(by simp; omega) = (t.1.take i)[j]'(by simp; omega) := by
          simp only [htake]
        simpa using h1
      · rw [enc_of_lt hs, enc_of_lt ht]
        exact WithTop.coe_lt_coe.mpr hlt
  · rintro ⟨i, hj, hi⟩
    have hs := enc_lt _ hi
    by_cases ht : i < t.1.length
    · right
      refine ⟨i, hs, ht, ?_, ?_⟩
      · apply List.ext_getElem (by simp; omega)
        intro j h1 h2
        simp only [List.getElem_take]
        have := hj j (by simp at h1; omega)
        rw [enc_of_lt (by simp at h1; omega), enc_of_lt (by simp at h2; omega)] at this
        exact WithTop.coe_injective this
      · rw [enc_of_lt hs, enc_of_lt ht] at hi
        exact WithTop.coe_lt_coe.mp hi
    · left
      push Not at ht
      constructor
      · rw [List.prefix_iff_eq_take]
        apply List.ext_getElem (by simp; omega)
        intro j h1 h2
        simp only [List.getElem_take]
        have := hj j (by omega)
        rw [enc_of_lt (by omega), enc_of_lt h1] at this
        exact (WithTop.coe_injective this).symm
      · intro h
        rw [h] at ht
        omega

def K (s t : List ℕ) : Prop :=
  (List.IsPrefix t s ∧ t ≠ s) ∨
    ∃ i : ℕ, ∃ hs : i < s.length, ∃ ht : i < t.length,
      s.take i = t.take i ∧ s[i] < t[i]

lemma ext_child {q y : List ℕ} (hp : q <+: y) (hne : q ≠ y) :
    ∃ h : q.length < y.length, q ++ [y[q.length]] <+: y := by
  have hlt : q.length < y.length := by
    rcases Nat.lt_or_eq_of_le hp.length_le with h | h
    · exact h
    · exact absurd (hp.eq_of_length h) hne
  refine ⟨hlt, ?_⟩
  have h1 : q = y.take q.length := List.prefix_iff_eq_take.mp hp
  have h2 : y.take (q.length + 1) = y.take q.length ++ [y[q.length]] :=
    List.take_succ_eq_append_getElem hlt
  have h3 : q ++ [y[q.length]] = y.take (q.length + 1) := by
    rw [h2, ← h1]
  rw [h3]; exact List.take_prefix _ _

theorem acc_all {α : Type} [Preorder α] [WellFoundedLT α] (P : List ℕ → Prop)
    (hP : ∀ a b, a <+: b → P b → P a) (μ : List ℕ → α)
    (hμ : ∀ q k, P (q ++ [k]) → μ (q ++ [k]) < μ q) :
    ∀ x : {a // P a}, Acc (fun s t : {a // P a} => K s.1 t.1) x := by
  let R := fun s t : {a // P a} => K s.1 t.1
  let W : List ℕ → Prop := fun q => ∀ s : {a // P a}, q <+: s.1 → Acc R s
  have main : ∀ q, (∀ i (h : i < q.length), ∀ k < q[i], W (q.take i ++ [k])) → W q := by
    intro q
    induction q using (wellFounded_lt.onFun (f := μ)).induction with
    | _ q IH =>
    intro H
    by_cases hq : P q
    swap
    · intro s hs
      exact absurd (hP _ _ hs s.2) hq
    have hch : ∀ k, W (q ++ [k]) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k IHk =>
      by_cases hqk : P (q ++ [k])
      swap
      · intro s hs
        exact absurd (hP _ _ hs s.2) hqk
      apply IH (q ++ [k]) (hμ q k hqk)
      intro i hi k' hk'
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
      · have e1 : (q ++ [k]).take i = q.take i := by
          rw [List.take_append_of_le_length hi'.le]
        have e2 : (q ++ [k])[i] = q[i] := List.getElem_append_left hi'
        rw [e1]
        exact H i hi' k' (by rw [← e2]; exact hk')
      · subst hi'
        have e1 : (q ++ [k]).take q.length = q := by simp
        have e2 : (q ++ [k])[q.length] = k := by simp
        rw [e1]
        exact IHk k' (by rw [← e2]; exact hk')
    have haccq : Acc R ⟨q, hq⟩ := by
      constructor
      intro y hy
      rcases hy with ⟨hp, hne⟩ | ⟨i, hs, ht, htake, hlt⟩
      · obtain ⟨_, hpre⟩ := ext_child hp hne
        exact hch _ y hpre
      · have hpre : q.take i ++ [y.1[i]] <+: y.1 := by
          rw [← htake, ← List.take_succ_eq_append_getElem hs]
          exact List.take_prefix _ _
        exact H i ht _ hlt y hpre
    intro s hs
    by_cases hsq : q = s.1
    · have : s = ⟨q, hq⟩ := Subtype.ext hsq.symm
      rw [this]; exact haccq
    · obtain ⟨_, hpre⟩ := ext_child hs hsq
      exact hch _ s hpre
  intro x
  exact main [] (fun i h => absurd h (by simp)) x (List.nil_prefix)

lemma getD_prefix {a b : List ℕ} (h : a <+: b) {i : ℕ} (hi : i < a.length) :
    a.getD i 0 = b.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma inTree_prefix (d r : ℕ) (a b : List ℕ) (h : a <+: b) (hb : InTree d r b) :
    InTree d r a := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨c, fun S hS hne hlt => hc S (hS.trans (Finset.Icc_subset_Icc le_rfl h.length_le)) hne ?_⟩
  have hm := hS (S.min'_mem hne)
  rw [Finset.mem_Icc] at hm
  rw [← getD_prefix h (by omega)]
  exact hlt

lemma min'_eq_of {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (hmin : ∀ y ∈ S, x ≤ y) :
    S.min' ⟨x, hx⟩ = x :=
  le_antisymm (S.min'_le x hx) (S.le_min' _ x hmin)

lemma mono_card {s : List ℕ} {c : Finset ℕ → Fin 2}
    (hc : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 s.length → ∀ h : S.Nonempty,
      s.getD (S.min' h - 1) 0 < S.card →
      ∃ A B : Finset ℕ, A ⊆ S ∧ B ⊆ S ∧ A.card = 1 ∧ B.card = 1 ∧ c A ≠ c B)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 s.length) (x : ℕ) (hx : x ∈ S)
    (hmin : ∀ y ∈ S, x ≤ y) (hmono : ∀ y ∈ S, c {y} = c {x}) :
    S.card ≤ s.getD (x - 1) 0 := by
  by_contra hcon
  push Not at hcon
  have := hc S hS ⟨x, hx⟩ (by rw [min'_eq_of hx hmin]; exact hcon)
  obtain ⟨A, B, hA, hB, hAc, hBc, hne⟩ := this
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAc
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hBc
  rw [hmono a (hA (Finset.mem_singleton_self a)), hmono b (hB (Finset.mem_singleton_self b))] at hne
  exact hne rfl

lemma getD_le_sum (s : List ℕ) (m i : ℕ) (hi : i < m + 1) :
    s.getD i 0 ≤ (s.take (m + 1)).sum := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < s.length
  · rw [List.getElem?_eq_getElem h]
    simp only [Option.getD_some]
    apply List.le_sum_of_mem
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  · rw [List.getElem?_eq_none (by omega)]
    simp

lemma bound12 (s : List ℕ) (hs : InTree 1 2 s) (hlen : s.getD 0 0 + 1 ≤ s.length) :
    s.length ≤ 2 * s.getD 0 0 + (s.take (s.getD 0 0 + 1)).sum := by
  obtain ⟨c, hc⟩ := hs
  set n := s.length
  set m := s.getD 0 0
  have h1n : 1 ≤ n := by omega
  let C1 := (Finset.Icc 1 n).filter (fun y => c {y} = c {1})
  have hC1 : C1.card ≤ m := by
    have := mono_card hc C1 (Finset.filter_subset _ _) 1 (by simp [C1]; omega)
      (fun y hy => by simp [C1] at hy; omega) (fun y hy => by simp [C1] at hy; exact hy.2)
    exact this
  have hj : ∃ j ∈ Finset.Icc 1 (m + 1), c {j} ≠ c {1} := by
    by_contra hcon
    push Not at hcon
    have hsub : Finset.Icc 1 (m + 1) ⊆ C1 := by
      intro y hy
      have := hcon y hy
      simp only [Finset.mem_Icc] at hy
      simp [C1]; refine ⟨⟨by omega, by omega⟩, this⟩
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨j, hjI, hjc⟩ := hj
  simp only [Finset.mem_Icc] at hjI
  let Cj := (Finset.Icc j n).filter (fun y => c {y} = c {j})
  have hCj : Cj.card ≤ s.getD (j - 1) 0 := by
    apply mono_card hc Cj
      (fun y hy => by simp [Cj] at hy; simp; omega) j (by simp [Cj]; omega)
      (fun y hy => by simp [Cj] at hy; omega) (fun y hy => by simp [Cj] at hy; exact hy.2)
  have hsum := getD_le_sum s m (j - 1) (by omega)
  have hcover : Finset.Icc 1 n ⊆ C1 ∪ Cj ∪ Finset.Ico 1 j := by
    intro y hy
    simp only [Finset.mem_Icc] at hy
    by_cases hyj : y < j
    · simp; omega
    · have : c {y} = c {1} ∨ c {y} = c {j} := by
        have h2 := (c {y}).isLt
        have h3 := (c {1}).isLt
        have h4 := (c {j}).isLt
        have h5 : (c {j}).val ≠ (c {1}).val := fun h => hjc (Fin.ext h)
        rcases Nat.lt_or_ge (c {y}).val 1 with h6 | h6
        · rcases Nat.lt_or_ge (c {1}).val 1 with h7 | h7
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext (by omega)
        · rcases Nat.lt_or_ge (c {1}).val 1 with h7 | h7
          · right; exact Fin.ext (by omega)
          · left; exact Fin.ext (by omega)
      rcases this with h | h
      · simp [C1, Cj]; omega
      · simp [C1, Cj]; omega
  have := Finset.card_le_card hcover
  have h2 := (Finset.card_union_le (C1 ∪ Cj) (Finset.Ico 1 j)).trans
    (Nat.add_le_add_right (Finset.card_union_le C1 Cj) _)
  simp at this h2
  omega

lemma inTree13 (s : List ℕ) (hs : InTree 1 2 s) : InTree 1 3 (1 :: s) := by
  obtain ⟨c, hc⟩ := hs
  refine ⟨fun A => if 1 ∈ A then Fin.last 2 else Fin.castSucc (c (A.image (· - 1))), ?_⟩
  intro S hS hne hlt
  have hm := hS (S.min'_mem hne)
  simp only [Finset.mem_Icc, List.length_cons] at hm
  have hge : ∀ y ∈ S, S.min' hne ≤ y := fun y hy => S.min'_le y hy
  by_cases h1 : S.min' hne = 1
  · rw [h1] at hlt
    simp only [Nat.sub_self, List.getD_cons_zero] at hlt
    have h1S : 1 ∈ S := h1 ▸ S.min'_mem hne
    obtain ⟨y, hy, hy1⟩ := Finset.exists_mem_ne hlt 1
    refine ⟨{1}, {y}, by simpa using h1S, by simpa using hy, rfl, rfl, ?_⟩
    simp only [Finset.mem_singleton, if_true]
    rw [if_neg (fun h => hy1 h.symm)]
    exact (Fin.castSucc_lt_last _).ne'
  · set m := S.min' hne with hmdef
    have hm2 : 2 ≤ m := by omega
    have hS2 : ∀ y ∈ S, 2 ≤ y := fun y hy => le_trans hm2 (hge y hy)
    let S' := S.image (· - 1)
    have hS' : S' ⊆ Finset.Icc 1 s.length := by
      intro y hy
      simp only [S', Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h3 := hS hx
      have h4 := hS2 x hx
      simp only [Finset.mem_Icc, List.length_cons] at h3 ⊢
      omega
    have hmem : m - 1 ∈ S' := Finset.mem_image_of_mem _ (S.min'_mem hne)
    have hne' : S'.Nonempty := ⟨_, hmem⟩
    have hmin' : S'.min' hne' = m - 1 := by
      apply le_antisymm (S'.min'_le _ hmem)
      apply S'.le_min'
      intro y hy
      simp only [S', Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hge x hx
      omega
    have hcard : S'.card = S.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      have := hS2 x hx
      have := hS2 y hy
      simp only at hxy
      omega
    have hlt' : s.getD (S'.min' hne' - 1) 0 < S'.card := by
      rw [hmin', hcard]
      have e : m - 1 = (m - 1 - 1) + 1 := by omega
      rw [e, List.getD_cons_succ] at hlt
      exact hlt
    obtain ⟨A', B', hA', hB', hAc, hBc, hAB⟩ := hc S' hS' hne' hlt'
    obtain ⟨a', rfl⟩ := Finset.card_eq_one.mp hAc
    obtain ⟨b', rfl⟩ := Finset.card_eq_one.mp hBc
    have ha := hA' (Finset.mem_singleton_self a')
    have hb := hB' (Finset.mem_singleton_self b')
    simp only [S', Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have hx2 := hS2 x hx
    have hy2 := hS2 y hy
    refine ⟨{x}, {y}, by simpa using hx, by simpa using hy, rfl, rfl, ?_⟩
    have nx : (1 ∉ ({x} : Finset ℕ)) := by simp; omega
    have ny : (1 ∉ ({y} : Finset ℕ)) := by simp; omega
    simp only [if_neg nx, if_neg ny, Finset.image_singleton]
    intro h
    exact hAB (Fin.castSucc_injective _ h)


lemma child_take (q : List ℕ) (k m : ℕ) (h : m ≤ q.length) : (q ++ [k]).take m = q.take m :=
  List.take_append_of_le_length h

noncomputable def μ (q : List ℕ) : Lex (ℕ × ℕ) :=
  toLex (if q = [] then 2 else if q.length < q.getD 0 0 + 1 then 1 else 0,
    if q.length < q.getD 0 0 + 1 then q.getD 0 0 + 1 - q.length
    else 2 * q.getD 0 0 + (q.take (q.getD 0 0 + 1)).sum - q.length)

lemma μ_dec (q : List ℕ) (k : ℕ) (h : InTree 1 2 (q ++ [k])) : μ (q ++ [k]) < μ q := by
  unfold μ
  rw [Prod.Lex.toLex_lt_toLex]
  by_cases hq : q = []
  · subst hq
    left
    simp only [List.nil_append, List.cons_ne_nil, if_false, if_true]
    split_ifs <;> omega
  · have hl : 0 < q.length := List.length_pos_iff.mpr hq
    have h0 : (q ++ [k]).getD 0 0 = q.getD 0 0 := (getD_prefix (List.prefix_append q [k]) hl).symm
    have hne : q ++ [k] ≠ [] := by simp
    simp only [h0, if_neg hne, if_neg hq, List.length_append, List.length_singleton]
    set m := q.getD 0 0
    by_cases h1 : q.length + 1 < m + 1
    · right
      simp only [if_pos h1, if_pos (show q.length < m + 1 by omega)]
      refine ⟨?_, ?_⟩ <;> first | trivial | rfl | omega
    · by_cases h2 : q.length < m + 1
      · left
        simp only [if_pos h2, if_neg h1]
        omega
      · right
        simp only [if_neg h1, if_neg h2]
        have hb := bound12 (q ++ [k]) h (by rw [h0]; simp; omega)
        have ht := child_take q k (m + 1) (by omega)
        rw [h0, ht] at hb
        simp only [List.length_append, List.length_singleton] at hb
        simp only [ht]
        refine ⟨?_, ?_⟩ <;> first | trivial | rfl | omega

lemma wf12 : WellFounded (KB 1 2) := by
  refine ⟨fun x => ?_⟩
  exact acc_all (InTree 1 2) (fun a b h hb => inTree_prefix 1 2 a b h hb) μ μ_dec x

lemma isWO (d r : ℕ) (hwf : WellFounded (KB d r)) : IsWellOrder (Tree d r) (KB d r) where
  wf := hwf
  trichotomous a b h1 h2 := by
    rw [KB_iff] at h1 h2
    apply Subtype.ext
    apply enc_inj
    have := lt_trichotomy (toLex (enc a.1)) (toLex (enc b.1))
    rcases this with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2

lemma kbType_eq (d r : ℕ) [IsWellOrder (Tree d r) (KB d r)] :
    kbType d r = Ordinal.type (KB d r) := by
  unfold kbType
  have : {o : Ordinal.{0} | Nonempty (RelIso (KB d r) ((· < ·) : o.ToType → o.ToType → Prop))}
      = {Ordinal.type (KB d r)} := by
    ext o
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    rw [← Ordinal.type_eq, Ordinal.type_toType, eq_comm]
  rw [this, csInf_singleton]

lemma kbType_zero (d r : ℕ) (h : ¬ WellFounded (KB d r)) : kbType d r = 0 := by
  unfold kbType
  have : {o : Ordinal.{0} | Nonempty (RelIso (KB d r) ((· < ·) : o.ToType → o.ToType → Prop))}
      = ∅ := by
    ext o
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f⟩
    exact h (f.toRelEmbedding.wellFounded wellFounded_lt)
  rw [this, Ordinal.sInf_empty]

lemma nil_mem (d r : ℕ) (hr : 1 ≤ r) : InTree d r [] := by
  refine ⟨fun _ => ⟨0, hr⟩, ?_⟩
  intro S hS hne
  exfalso
  obtain ⟨x, hx⟩ := hne
  have := hS hx
  simp at this <;> omega

lemma two_mem : InTree 1 3 [2] := by
  refine ⟨fun _ => 0, ?_⟩
  intro S hS hne hlt
  exfalso
  have hcard : S.card ≤ 1 := by simpa using Finset.card_le_card hS
  have hm := hS (S.min'_mem hne)
  simp only [Finset.mem_Icc, List.length_cons, List.length_nil] at hm
  have h1 : S.min' hne = 1 := by omega
  rw [h1] at hlt
  simp at hlt
  omega

def emb (s : Tree 1 2) : Tree 1 3 := ⟨1 :: s.1, inTree13 s.1 s.2⟩

lemma emb_KB (s t : Tree 1 2) (h : KB 1 2 s t) : KB 1 3 (emb s) (emb t) := by
  rcases h with ⟨hp, hne⟩ | ⟨i, hs, ht, htake, hlt⟩
  · left
    refine ⟨List.prefix_cons_inj 1 |>.mpr hp, ?_⟩
    intro h
    exact hne (List.cons_injective h)
  · right
    refine ⟨i + 1, by simp [emb]; omega, by simp [emb]; omega, ?_, ?_⟩
    · simp [emb, htake]
    · simpa [emb] using hlt

end OMA.Aux

open OMA.S_mo_496260 OMA.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496260.main) := by
  intro h
  have h1 := h.1 1 2 3 le_rfl le_rfl (by norm_num)
  have := isWO 1 2 wf12
  rw [kbType_eq 1 2] at h1
  by_cases hwf3 : WellFounded (KB 1 3)
  · have := isWO 1 3 hwf3
    rw [kbType_eq 1 3] at h1
    let top : Tree 1 3 := ⟨[2], two_mem⟩
    let f : KB 1 2 ↪r Subrel (KB 1 3) (KB 1 3 · top) :=
      RelEmbedding.ofMonotone (fun s => ⟨emb s, Or.inr ⟨0, by simp [emb], by simp [top], by simp, by simp [emb, top]⟩⟩)
        (fun a b hab => emb_KB a b hab)
    have h2 := f.ordinal_type_le
    rw [Ordinal.type_subrel] at h2
    have h3 := Ordinal.typein_lt_type (KB 1 3) top
    rw [h1] at h2
    exact absurd (lt_of_le_of_lt h2 h3) (lt_irrefl _)
  · rw [kbType_zero 1 3 hwf3] at h1
    have : Nonempty (Tree 1 2) := ⟨⟨[], nil_mem 1 2 (by norm_num)⟩⟩
    exact Ordinal.type_ne_zero_of_nonempty (KB 1 2) h1
