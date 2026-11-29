import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro S F hF T h t ht
  obtain ⟨h4, h5, h6⟩ := h t ht
  exact ⟨fun e => h4 (by rw [e]), fun e => h5 (by rw [e]), fun e => h6 (by rw [e]),
    hF _ t.1.2, hF _ t.2.1.2, hF _ t.2.2.2⟩
