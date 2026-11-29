import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3.H1 := by
  intro n p j hp
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos hp)]
  calc 2 * (n / p ^ j) * p ^ j = 2 * (n / p ^ j * p ^ j) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self n _)
