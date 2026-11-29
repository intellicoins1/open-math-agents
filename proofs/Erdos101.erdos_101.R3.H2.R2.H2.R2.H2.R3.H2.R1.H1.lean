import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H1 := by
  intro s hs T B hT U hTU h3 hquad hU
  classical
  have hUpos : 0 < U.card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hUpos
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, _⟩ := hquad p hp
  refine ⟨?_, ?_⟩
  · have hsub : ({a, b, c, d} : Finset ℝ²) ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h1 : b ∉ ({c, d} : Finset ℝ²) := by simp [hbc, hbd]
    have h2 : a ∉ ({b, c, d} : Finset ℝ²) := by simp [hab, hac, had]
    have hcard : ({a, b, c, d} : Finset ℝ²).card = 4 := by
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_pair hcd]
    have h4 := Finset.card_le_card hsub
    omega
  · by_contra h0
    have h0' : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = 0 := by omega
    rw [h0', Nat.mul_zero] at h3
    have h5 : 0 < T.card ^ 2 := Nat.pow_pos hT
    omega
