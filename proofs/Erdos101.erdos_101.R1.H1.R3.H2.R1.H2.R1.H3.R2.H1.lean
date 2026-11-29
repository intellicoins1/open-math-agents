import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2.H1 := by
  intro W f h
  classical
  exact Finset.card_le_mul_card_image W 3 h
