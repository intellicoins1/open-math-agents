import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R2_H2_R1
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R2_H2_R1.H1 := by
  intro k t p hp hpk
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd ((Nat.Prime.dvd_factorial hp).mpr hpk) (k + 1)) t
