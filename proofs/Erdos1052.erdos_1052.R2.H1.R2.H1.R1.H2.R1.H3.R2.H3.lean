import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R2.H3 := by
  intro a ha
  have hev : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hodd : ¬ 2 ∣ 1 + 2 ^ a := by omega
  refine ⟨Nat.factorization_eq_zero_of_not_dvd hodd, ?_⟩
  rw [Nat.odd_iff]
  omega
