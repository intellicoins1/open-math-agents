import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hp hi hd
  have hpos : 0 < n - i := by omega
  have hle : p ≤ n - i := Nat.le_of_dvd hpos hd
  exact ⟨by omega, Nat.div_pos hle hp.pos, (Nat.mul_div_cancel' hd).symm⟩
