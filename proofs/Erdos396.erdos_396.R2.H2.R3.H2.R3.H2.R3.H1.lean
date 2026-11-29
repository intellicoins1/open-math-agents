import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3.H1 := by
  intro n p i hi h
  exact (Nat.le_of_dvd (by omega) h).trans (Nat.sub_le n i)
