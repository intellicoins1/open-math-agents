import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem hitting (V : Type) (U : Finset V) (bad : Finset V → Prop)
    (hbad : ∀ E, bad E → E.Nonempty ∧ E.card ≤ 3)
    (hpack : ∀ M : Finset (Finset V), (M : Set (Finset V)).Pairwise Disjoint →
      (∀ E ∈ M, E ⊆ U ∧ bad E) → 6 * M.card ≤ U.card) :
    ∃ T ⊆ U, U.card ≤ 2 * T.card ∧ ∀ E ⊆ T, ¬ bad E := by
  classical
  let good : Finset (Finset V) → Prop := fun M =>
    (M : Set (Finset V)).Pairwise Disjoint ∧ ∀ E ∈ M, E ⊆ U ∧ bad E
  have hne : (U.powerset.powerset.filter good).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [good]⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨_, hpw, hmem⟩ := Finset.mem_filter.mp hM
  refine ⟨U \ M.biUnion id, Finset.sdiff_subset, ?_, ?_⟩
  · have h1 : (M.biUnion id).card ≤ 3 * M.card := by
      calc (M.biUnion id).card ≤ ∑ E ∈ M, (id E).card := Finset.card_biUnion_le
        _ ≤ ∑ _E ∈ M, 3 := Finset.sum_le_sum (fun E hE => (hbad E (hmem E hE).2).2)
        _ = 3 * M.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have h2 := hpack M hpw hmem
    have h3 := Finset.le_card_sdiff (M.biUnion id) U
    omega
  · intro E hE hbE
    obtain ⟨hEne, _⟩ := hbad E hbE
    have hEU : E ⊆ U := hE.trans Finset.sdiff_subset
    have hdisj : ∀ F ∈ M, Disjoint E F := by
      intro F hF
      rw [Finset.disjoint_left]
      intro x hxE hxF
      exact (Finset.mem_sdiff.mp (hE hxE)).2 (Finset.mem_biUnion.mpr ⟨F, hF, hxF⟩)
    have hEM : E ∉ M := by
      intro h
      obtain ⟨x, hx⟩ := hEne
      exact (Finset.disjoint_left.mp (hdisj E h)) hx hx
    have hgood : good (insert E M) := by
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_insert]
        exact hpw.insert (fun F hF _ => ⟨hdisj F hF, (hdisj F hF).symm⟩)
      · intro F hF
        rcases Finset.mem_insert.mp hF with rfl | hF
        · exact ⟨hEU, hbE⟩
        · exact hmem F hF
    have hin : insert E M ∈ U.powerset.powerset.filter good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hgood⟩
      intro F hF
      exact Finset.mem_powerset.mpr (hgood.2 F hF).1
    have h4 := hmax _ hin
    rw [Finset.card_insert_of_notMem hEM] at h4
    omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro V U bad hbad hpack
  exact OMA.Fable.hitting V U bad hbad hpack
