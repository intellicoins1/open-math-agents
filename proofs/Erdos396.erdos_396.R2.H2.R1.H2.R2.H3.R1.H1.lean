import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1.H1 := by
  intro n p i hi hin h
  obtain ⟨c, hc⟩ := h
  have hn : n = p * c + i := by omega
  rw [hn, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hi
