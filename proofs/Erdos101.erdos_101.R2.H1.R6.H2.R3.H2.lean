import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R3
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem turan_arith (m a t s' s : ℕ) (h1 : m ^ 2 ≤ t * s') (h2 : s' + a ^ 2 ≤ s) :
    (m + a) ^ 2 ≤ (t + 1) * s := by
  have h3 : 2 * m * a ≤ t * a ^ 2 + s' := by
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      have hm : m = 0 := by nlinarith
      subst hm
      simp
    · have key : t * (2 * m * a) ≤ t * (t * a ^ 2 + s') := by
        zify at h1 ⊢
        nlinarith [sq_nonneg ((t : ℤ) * a - m)]
      exact Nat.le_of_mul_le_mul_left key ht
  have h4 := Nat.mul_le_mul_left (t + 1) h2
  nlinarith [h3, h1, h4]

theorem turan_aux {V : Type} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x) :
    ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      ∃ T : Finset V, T ⊆ U ∧ (∀ x ∈ T, ∀ y ∈ T, ¬ adj x y) ∧
        U.card ^ 2 ≤ T.card * ∑ x ∈ U, ((U.filter (fun y => adj x y)).card + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU
    rcases U.eq_empty_or_nonempty with hemp | hne
    · subst hemp
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨v, hv, hmin⟩ :=
        Finset.exists_min_image U (fun x => (U.filter (fun y => adj x y)).card) hne
      obtain ⟨N, hN⟩ : ∃ N, N = U.filter (fun y => adj v y) := ⟨_, rfl⟩
      obtain ⟨C, hC⟩ : ∃ C, C = insert v N := ⟨_, rfl⟩
      rw [← hN] at hmin
      have hvN : v ∉ N := by
        rw [hN]
        exact fun h => hirr v (Finset.mem_filter.mp h).2
      have hCU : C ⊆ U := by
        intro x hx
        rw [hC] at hx
        rcases Finset.mem_insert.mp hx with h | h
        · rw [h]; exact hv
        · rw [hN] at h
          exact (Finset.mem_filter.mp h).1
      have hCcard : C.card = N.card + 1 := by
        rw [hC]
        exact Finset.card_insert_of_notMem hvN
      have hsplit := Finset.card_sdiff_add_card_eq_card hCU
      have hlt : (U \ C).card < n := by omega
      obtain ⟨T', hT'U, hT'ind, hT'card⟩ := ih _ hlt (U \ C) rfl
      have hvT' : v ∉ T' := fun h =>
        (Finset.mem_sdiff.mp (hT'U h)).2 (by rw [hC]; exact Finset.mem_insert_self _ _)
      have hout : ∀ y ∈ T', ¬ adj v y := by
        intro y hy hvy
        refine (Finset.mem_sdiff.mp (hT'U hy)).2 ?_
        rw [hC, hN]
        exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hT'U hy)).1, hvy⟩)
      refine ⟨insert v T', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · rw [h]; exact hv
        · exact (Finset.mem_sdiff.mp (hT'U h)).1
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with h | h
        · rw [h] at hxy
          rcases Finset.mem_insert.mp hy with h' | h'
          · rw [h'] at hxy
            exact hirr _ hxy
          · exact hout y h' hxy
        · rcases Finset.mem_insert.mp hy with h' | h'
          · rw [h'] at hxy
            exact hout x h (hsymm _ _ hxy)
          · exact hT'ind x h y h' hxy
      · rw [Finset.card_insert_of_notMem hvT']
        have hs1 : ∑ x ∈ U \ C, (((U \ C).filter (fun y => adj x y)).card + 1) ≤
            ∑ x ∈ U \ C, ((U.filter (fun y => adj x y)).card + 1) :=
          Finset.sum_le_sum (fun x _ => Nat.succ_le_succ
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)))
        have hs2 : ∑ x ∈ U \ C, ((U.filter (fun y => adj x y)).card + 1) +
            ∑ x ∈ C, ((U.filter (fun y => adj x y)).card + 1) =
            ∑ x ∈ U, ((U.filter (fun y => adj x y)).card + 1) := Finset.sum_sdiff hCU
        have hs3 : (N.card + 1) ^ 2 ≤ ∑ x ∈ C, ((U.filter (fun y => adj x y)).card + 1) := by
          have h := Finset.card_nsmul_le_sum C
            (fun x => (U.filter (fun y => adj x y)).card + 1) (N.card + 1)
            (fun x hx => Nat.succ_le_succ (hmin x (hCU hx)))
          rw [hCcard, smul_eq_mul] at h
          rw [sq]
          exact h
        have hm : U.card = (U \ C).card + (N.card + 1) := by omega
        rw [hm]
        exact turan_arith _ _ _ _ _ hT'card (by linarith)

theorem turan_B {V : Type} [DecidableEq V] (B : Finset (V × V)) (U : Finset V) :
    ∃ T : Finset V, T ⊆ U ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x, y) ∉ B) ∧
      U.card ^ 2 ≤ T.card * (U.card + 2 * B.card) := by
  obtain ⟨T, hTU, hind, hcard⟩ :=
    turan_aux (fun x y : V => x ≠ y ∧ ((x, y) ∈ B ∨ (y, x) ∈ B))
      (fun x y h => ⟨h.1.symm, h.2.symm⟩) (fun x h => h.1 rfl) U.card U rfl
  refine ⟨T, hTU, fun x hx y hy hxy hin => hind x hx y hy ⟨hxy, Or.inl hin⟩,
    hcard.trans (Nat.mul_le_mul_left _ ?_)⟩
  have e1 : ∑ x ∈ U, (U.filter (fun y => (x, y) ∈ B)).card ≤ B.card := by
    have h : ∑ x ∈ U, (U.filter (fun y => (x, y) ∈ B)).card =
        ((U ×ˢ U).filter (fun p => p ∈ B)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_product]
    rw [h]
    exact Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
  have e2 : ∑ x ∈ U, (U.filter (fun y => (y, x) ∈ B)).card ≤ B.card := by
    have h : ∑ x ∈ U, (U.filter (fun y => (y, x) ∈ B)).card =
        ((U ×ˢ U).filter (fun p => p ∈ B)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_product_right]
    rw [h]
    exact Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
  calc ∑ x ∈ U, ((U.filter (fun y => x ≠ y ∧ ((x, y) ∈ B ∨ (y, x) ∈ B))).card + 1)
      ≤ ∑ x ∈ U, ((U.filter (fun y => (x, y) ∈ B)).card +
          (U.filter (fun y => (y, x) ∈ B)).card + 1) := by
        refine Finset.sum_le_sum (fun x _ => Nat.succ_le_succ ?_)
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro y hy
        rw [Finset.mem_filter] at hy
        rcases hy.2.2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy.1, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy.1, h⟩)
    _ = ∑ x ∈ U, (U.filter (fun y => (x, y) ∈ B)).card +
          ∑ x ∈ U, (U.filter (fun y => (y, x) ∈ B)).card + U.card := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          mul_one]
    _ ≤ U.card + 2 * B.card := by omega

theorem indep_set (V : Type) (U : Finset V) (B : Finset (V × V)) (D : ℕ)
    (hB : B.card ≤ D * U.card) :
    ∃ T : Finset V, T ⊆ U ∧ U.card ≤ (2 * D + 1) * T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x, y) ∉ B := by
  classical
  obtain ⟨T, hTU, hind, hcard⟩ := turan_B B U
  refine ⟨T, hTU, ?_, hind⟩
  rcases Nat.eq_zero_or_pos U.card with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have h2 : T.card * (U.card + 2 * B.card) ≤ T.card * (U.card + 2 * (D * U.card)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h1 : U.card * U.card ≤ U.card * ((2 * D + 1) * T.card) := by nlinarith [hcard, h2]
    exact Nat.le_of_mul_le_mul_left h1 hpos

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3.H2 := by
  intro V U E C hE hloop
  obtain ⟨T, hTU, hcard, hind⟩ := OMA.Fable.indep_set V U E C hE
  refine ⟨T, hTU, ?_, ?_⟩
  · calc U.card ≤ (2 * C + 1) * T.card := hcard
      _ ≤ (4 * (C + 1)) * T.card := Nat.mul_le_mul_right _ (by omega)
  · intro u hu v hv huv
    by_cases h : u = v
    · exact hloop (u, v) huv h
    · exact hind u hu v hv h huv
