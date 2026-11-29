import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R1_H2_R1
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R1_H2_R1.H2 := by
  intro x
  exact exists_nat_gt x
