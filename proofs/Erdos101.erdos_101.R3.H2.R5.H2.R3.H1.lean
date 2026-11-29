import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem three_color {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (E : α → Finset β) (h2 : ∀ x ∈ S, (E x).card ≤ 2)
    (hL : ∀ L, ∀ T : Finset α, T ⊆ S → (∀ x ∈ T, L ∈ E x) → T.card ≤ 2) :
    ∃ color : α → Fin 3, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → color x = color y →
      Disjoint (E x) (E y) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a S ha ih =>
    have h2' : ∀ x ∈ S, (E x).card ≤ 2 := fun x hx => h2 x (Finset.mem_insert_of_mem hx)
    have hL' : ∀ L, ∀ T : Finset α, T ⊆ S → (∀ x ∈ T, L ∈ E x) → T.card ≤ 2 :=
      fun L T hT hTL => hL L T (hT.trans (Finset.subset_insert a S)) hTL
    obtain ⟨c, hc⟩ := ih h2' hL'
    have hone : ∀ L ∈ E a, (S.filter (fun y => L ∈ E y)).card ≤ 1 := by
      intro L hLa
      have h := hL L (insert a (S.filter (fun y => L ∈ E y)))
        (Finset.insert_subset_insert a (Finset.filter_subset _ S))
        (by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hxf
          · rw [hxa]
            exact hLa
          · exact (Finset.mem_filter.mp hxf).2)
      rw [Finset.card_insert_of_notMem (fun hmem => ha (Finset.mem_filter.mp hmem).1)] at h
      omega
    have hN : (S.filter (fun y => ¬ Disjoint (E a) (E y))).card ≤ 2 := by
      have hsub : S.filter (fun y => ¬ Disjoint (E a) (E y)) ⊆
          (E a).biUnion (fun L => S.filter (fun y => L ∈ E y)) := by
        intro y hy
        obtain ⟨hyS, hnd⟩ := Finset.mem_filter.mp hy
        obtain ⟨L, hLa, hLy⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.mem_biUnion.mpr ⟨L, hLa, Finset.mem_filter.mpr ⟨hyS, hLy⟩⟩
      calc (S.filter (fun y => ¬ Disjoint (E a) (E y))).card
          ≤ ((E a).biUnion (fun L => S.filter (fun y => L ∈ E y))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ L ∈ E a, (S.filter (fun y => L ∈ E y)).card := Finset.card_biUnion_le
        _ ≤ (E a).card • 1 := Finset.sum_le_card_nsmul _ _ 1 hone
        _ ≤ 2 := by
          rw [smul_eq_mul, Nat.mul_one]
          exact h2 a (Finset.mem_insert_self a S)
    have hex : ∃ k : Fin 3, k ∉ (S.filter (fun y => ¬ Disjoint (E a) (E y))).image c := by
      by_contra hno
      have hall : ∀ k : Fin 3, k ∈ (S.filter (fun y => ¬ Disjoint (E a) (E y))).image c := by
        intro k
        by_contra hk
        exact hno ⟨k, hk⟩
      have huniv : (S.filter (fun y => ¬ Disjoint (E a) (E y))).image c = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr hall
      have hcard := Finset.card_image_le (s := S.filter (fun y => ¬ Disjoint (E a) (E y)))
        (f := c)
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨k, hk⟩ := hex
    refine ⟨Function.update c a k, ?_⟩
    intro x hx y hy hxy hcol
    rcases Finset.mem_insert.mp hx with hxa | hxS
    · rcases Finset.mem_insert.mp hy with hya | hyS
      · exact absurd (hxa.trans hya.symm) hxy
      · have hne : y ≠ a := fun h => ha (h ▸ hyS)
        rw [hxa, Function.update_self, Function.update_of_ne hne] at hcol
        rw [hxa]
        by_contra hnd
        exact hk (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hnd⟩, hcol.symm⟩)
    · rcases Finset.mem_insert.mp hy with hya | hyS
      · have hne : x ≠ a := fun h => ha (h ▸ hxS)
        rw [hya, Function.update_of_ne hne, Function.update_self] at hcol
        rw [hya]
        by_contra hnd
        have hnd' : ¬ Disjoint (E a) (E x) := fun h => hnd h.symm
        exact hk (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hnd'⟩, hcol⟩)
      · have hxa : x ≠ a := fun h => ha (h ▸ hxS)
        have hya : y ≠ a := fun h => ha (h ▸ hyS)
        rw [Function.update_of_ne hxa, Function.update_of_ne hya] at hcol
        exact hc x hxS y hyS hxy hcol

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3.H1 := by
  intro S E h2 hL
  classical
  refine OMA.Fable.three_color S E (fun x hx => le_of_eq (h2 x hx)) ?_
  intro L T hT hTL
  refine le_trans (Finset.card_le_card ?_) (hL L)
  intro x hx
  exact Finset.mem_filter.mpr ⟨hT hx, hTL x hx⟩
