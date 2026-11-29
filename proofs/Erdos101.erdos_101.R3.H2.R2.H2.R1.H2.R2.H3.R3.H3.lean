import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H3 := by
  intro a b hab c hc h
  have h1 : c • (b - a) = 0 := by simpa using h
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact hc h2
  · exact hab (sub_eq_zero.mp h2).symm
