import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro n k p i hkn hik hnp
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  have h1 := Nat.le_of_dvd (by omega) h
  omega
