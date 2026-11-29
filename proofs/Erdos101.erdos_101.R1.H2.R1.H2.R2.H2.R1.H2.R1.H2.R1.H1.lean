import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro X Y B h
  classical
  calc B.card ≤ ((X ×ˢ Y).image (fun p => line[ℝ, p.1, p.2])).card := Finset.card_le_card (by
        intro L hL
        obtain ⟨x, hx, y, hy, hxy⟩ := h L hL
        exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hxy.symm⟩)
    _ ≤ (X ×ˢ Y).card := Finset.card_image_le
    _ = X.card * Y.card := Finset.card_product X Y
