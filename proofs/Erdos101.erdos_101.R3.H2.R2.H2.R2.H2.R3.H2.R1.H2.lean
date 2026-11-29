import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    [DecidablePred fun p : ℝ² => p ∈ L]
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem line_thru {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  rw [hcol.affineSpan_eq_of_ne (by simp) (by simp) hne,
    hcol.affineSpan_eq_of_ne (by simp) (by simp) hab]

theorem pairs {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  classical
  let T : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun q => q ∈ L)).offDiag
  have hT : ∀ L ∈ A, (T L).card = 12 := by
    intro L hL
    simp only [T]
    rw [Finset.offDiag_card, four_pts (hA L hL)]
  have hdisj : ∀ L ∈ A, ∀ L' ∈ A, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    exact hne ((line_thru (hA L hL) h1.1.2 h1.2.1.2 h1.2.2).symm.trans
      (line_thru (hA L' hL') h2.1.2 h2.2.1.2 h2.2.2))
  have hsub : A.biUnion T ⊆ S.offDiag := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨L, _, hx⟩ := hx
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2.1.1, hx.2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at hcard
  rw [Nat.mul_comm]
  exact hcard

theorem lines_sub (S : Finset ℝ²) [DecidableEq (AffineSubspace ℝ ℝ²)] :
    linesWithPointsFor 4 (S : Set ℝ²) ⊆
      (((S ×ˢ S).image (fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2]) :
        Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) := by
  rintro L ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_coe.mp ha, Finset.mem_coe.mp hb⟩, rfl⟩)

theorem lines_ncard_le (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card ^ 2 := by
  classical
  have h1 := Set.ncard_le_ncard (lines_sub S) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 : ((S ×ˢ S).image (fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2])).card ≤ (S ×ˢ S).card :=
    Finset.card_image_le
  rw [Finset.card_product, ← sq] at h2
  exact h1.trans h2

theorem lines_ncard_12 (S : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card ^ 2 := by
  classical
  have hfin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite :=
    (Finset.finite_toSet _).subset (lines_sub S)
  have h := pairs (S := S) (A := hfin.toFinset) (fun L hL => hfin.mem_toFinset.mp hL)
  rw [Set.ncard_eq_toFinset_card _ hfin, sq]
  exact h.trans (Nat.sub_le _ _)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H2 := by
  intro X
  exact OMA.Fable.lines_ncard_le X
