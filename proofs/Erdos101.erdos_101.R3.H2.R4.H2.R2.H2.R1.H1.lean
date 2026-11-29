import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R1
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem subsets_count {α : Type} [DecidableEq α] (S X Y : Finset α) (hX : X ⊆ S)
    (hXY : Disjoint X Y) :
    2 ^ (S.card - (X ∪ Y).card) ≤
      (S.powerset.filter (fun A => X ⊆ A ∧ Disjoint A Y)).card := by
  have h1 : (S \ (X ∪ Y)).powerset.card = 2 ^ (S \ (X ∪ Y)).card := Finset.card_powerset _
  have h2 : S.card - (X ∪ Y).card ≤ (S \ (X ∪ Y)).card := Finset.le_card_sdiff _ _
  have h3 : (S \ (X ∪ Y)).powerset.card ≤
      (S.powerset.filter (fun A => X ⊆ A ∧ Disjoint A Y)).card := by
    refine Finset.card_le_card_of_injOn (fun T => T ∪ X) ?_ ?_
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powerset] at hT
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset (hT.trans Finset.sdiff_subset) hX,
        Finset.subset_union_right, ?_⟩
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_left hT
        (Finset.sdiff_disjoint.mono_right Finset.subset_union_right), hXY⟩
    · intro T hT T' hT' h
      rw [Finset.mem_coe, Finset.mem_powerset] at hT hT'
      have d1 : Disjoint T X := Finset.disjoint_of_subset_left hT
        (Finset.sdiff_disjoint.mono_right Finset.subset_union_left)
      have d2 : Disjoint T' X := Finset.disjoint_of_subset_left hT'
        (Finset.sdiff_disjoint.mono_right Finset.subset_union_left)
      have h' : T ∪ X = T' ∪ X := h
      calc T = (T ∪ X) \ X := (Finset.union_sdiff_cancel_right d1).symm
        _ = (T' ∪ X) \ X := by rw [h']
        _ = T' := Finset.union_sdiff_cancel_right d2
  calc 2 ^ (S.card - (X ∪ Y).card) ≤ 2 ^ (S \ (X ∪ Y)).card :=
        Nat.pow_le_pow_right (by norm_num) h2
    _ = (S \ (X ∪ Y)).powerset.card := h1.symm
    _ ≤ _ := h3

theorem avg_pick {β ι : Type} (P : Finset β) (I : Finset ι) (good : β → ι → Prop) (m : ℕ)
    (hP : P.Nonempty)
    (h : ∀ i ∈ I, ∀ C : Finset β, (∀ A ∈ P, good A i → A ∈ C) → m ≤ C.card) :
    ∃ A ∈ P, ∀ G : Finset ι, (∀ i ∈ I, good A i → i ∈ G) → m * I.card ≤ P.card * G.card := by
  classical
  have key : ∃ A ∈ P, m * I.card ≤ P.card * (I.filter (fun i => good A i)).card := by
    by_contra hcon
    have hlt : ∀ A ∈ P, P.card * (I.filter (fun i => good A i)).card < m * I.card := by
      intro A hA
      by_contra h'
      exact hcon ⟨A, hA, not_lt.mp h'⟩
    have hsum : ∑ A ∈ P, (I.filter (fun i => good A i)).card =
        ∑ i ∈ I, (P.filter (fun A => good A i)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h1 : m * I.card ≤ ∑ i ∈ I, (P.filter (fun A => good A i)).card := by
      calc m * I.card = ∑ _i ∈ I, m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun i hi =>
            h i hi _ (fun A hA hg => Finset.mem_filter.mpr ⟨hA, hg⟩))
    have h2 : ∑ A ∈ P, P.card * (I.filter (fun i => good A i)).card < ∑ _A ∈ P, m * I.card :=
      Finset.sum_lt_sum_of_nonempty hP hlt
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hsum] at h2
    exact absurd h2 (not_lt.mpr (Nat.mul_le_mul_left P.card h1))
  obtain ⟨A, hA, hbig⟩ := key
  refine ⟨A, hA, fun G hG => hbig.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro i hi
  rw [Finset.mem_filter] at hi
  exact hG i hi.1 hi.2

theorem select4096 {α β : Type} (U : Finset α) (A : Finset β) (E : β → Finset α)
    (F : α → Finset α) (hF : ∀ p ∈ U, (F p).card ≤ 2)
    (hE : ∀ i ∈ A, E i ⊆ U ∧ (E i).card = 4 ∧ ∀ p ∈ E i, Disjoint (E i) (F p)) :
    ∃ W ⊆ U, (∀ p ∈ W, Disjoint W (F p)) ∧
      ∀ G : Finset β, (∀ i ∈ A, E i ⊆ W → i ∈ G) → A.card ≤ 4096 * G.card := by
  classical
  have hcount : ∀ i ∈ A, ∀ C : Finset (Finset α),
      (∀ U0 ∈ U.powerset, (E i ⊆ U0 ∧ Disjoint U0 ((E i).biUnion F)) → U0 ∈ C) →
      2 ^ (U.card - 12) ≤ C.card := by
    intro i hi C hC
    obtain ⟨hEU, hE4, hEF⟩ := hE i hi
    have hdisj : Disjoint (E i) ((E i).biUnion F) := by
      rw [Finset.disjoint_biUnion_right]
      exact hEF
    have hYc : ((E i).biUnion F).card ≤ 8 := by
      calc ((E i).biUnion F).card ≤ ∑ p ∈ E i, (F p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ E i, 2 := Finset.sum_le_sum (fun p hp => hF p (hEU hp))
        _ = 8 := by simp [hE4]
    have hXY : (E i ∪ (E i).biUnion F).card ≤ 12 :=
      (Finset.card_union_le _ _).trans (by omega)
    refine le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      ((subsets_count U (E i) ((E i).biUnion F) hEU hdisj).trans (Finset.card_le_card ?_))
    intro U0 hU0
    rw [Finset.mem_filter] at hU0
    exact hC U0 hU0.1 hU0.2
  obtain ⟨U0, hU0, hbig⟩ := avg_pick U.powerset A
    (fun U0 i => E i ⊆ U0 ∧ Disjoint U0 ((E i).biUnion F)) (2 ^ (U.card - 12))
    ⟨U, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩ hcount
  rw [Finset.mem_powerset] at hU0
  refine ⟨U0.filter (fun p => Disjoint U0 (F p)), (Finset.filter_subset _ _).trans hU0, ?_, ?_⟩
  · intro p hp
    exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) (Finset.mem_filter.mp hp).2
  · intro G hG
    have h6 := hbig G (fun i hi hg => hG i hi (fun p hp => Finset.mem_filter.mpr
      ⟨hg.1 hp, hg.2.mono_right (Finset.subset_biUnion_of_mem F hp)⟩))
    rw [Finset.card_powerset] at h6
    have hpow : 2 ^ U.card ≤ 2 ^ (U.card - 12) * 4096 := by
      have h12 : (4096 : ℕ) = 2 ^ 12 := by norm_num
      rw [h12, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (U.card - 12) := by positivity
    have h5 : 2 ^ (U.card - 12) * A.card ≤ 2 ^ (U.card - 12) * (4096 * G.card) := by
      calc 2 ^ (U.card - 12) * A.card ≤ 2 ^ U.card * G.card := h6
        _ ≤ (2 ^ (U.card - 12) * 4096) * G.card := Nat.mul_le_mul_right _ hpow
        _ = 2 ^ (U.card - 12) * (4096 * G.card) := by ring
    exact Nat.le_of_mul_le_mul_left h5 hpos

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R1.H1 := by
  intro α ι _ V I D E hD hE
  obtain ⟨W, hWV, hW, hcov⟩ := OMA.Fable.select4096 V I E D hD hE
  exact ⟨W, hWV, hW, hcov _ (fun i hi h => Finset.mem_filter.mpr ⟨hi, h⟩)⟩
