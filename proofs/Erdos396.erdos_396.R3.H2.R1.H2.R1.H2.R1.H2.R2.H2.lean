import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro n p j _ _ h
  exact le_trans h (Nat.mul_le_mul_left _ (Nat.mod_le n _))
