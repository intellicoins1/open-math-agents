import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm h2
  constructor
  · intro h
    by_contra hD
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    refine h m.minFac hp ?_ (by omega) (Nat.minFac_dvd m)
    intro h2'
    exact h2 (h2' ▸ Nat.minFac_dvd m)
  · intro h r hr _ hrD hrm
    have h3 := Nat.minFac_le_of_dvd hr.two_le hrm
    omega
