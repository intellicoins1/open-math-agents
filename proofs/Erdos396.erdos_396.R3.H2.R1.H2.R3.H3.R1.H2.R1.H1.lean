import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro n k p hkn hnp
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  have h1 := Nat.le_of_dvd (by omega) h
  omega
