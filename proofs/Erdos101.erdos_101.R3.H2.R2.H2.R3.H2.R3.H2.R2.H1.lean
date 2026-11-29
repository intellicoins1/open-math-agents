import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2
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

theorem three_lines_le {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hp : p ∈ S)
    [DecidablePred fun L : AffineSubspace ℝ ℝ² => p ∈ L] :
    3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card := by
  classical
  have hdisj : ∀ L ∈ A.filter (fun L => p ∈ L), ∀ L' ∈ A.filter (fun L => p ∈ L), L ≠ L' →
      Disjoint ((S.filter (fun q => q ∈ L)).erase p) ((S.filter (fun q => q ∈ L')).erase p) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro q hq hq'
    rw [Finset.mem_erase, Finset.mem_filter] at hq hq'
    rw [Finset.mem_filter] at hL hL'
    exact hne ((line_thru (hA L hL.1) hL.2 hq.2.2 (Ne.symm hq.1)).symm.trans
      (line_thru (hA L' hL'.1) hL'.2 hq'.2.2 (Ne.symm hq'.1)))
  have hcard : ∀ L ∈ A.filter (fun L => p ∈ L),
      ((S.filter (fun q => q ∈ L)).erase p).card = 3 := by
    intro L hL
    rw [Finset.mem_filter] at hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL.2⟩), four_pts (hA L hL.1)]
  have hsub : (A.filter (fun L => p ∈ L)).biUnion
      (fun L => (S.filter (fun q => q ∈ L)).erase p) ⊆ S.erase p := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨L, _, hqL⟩ := hq
    rw [Finset.mem_erase, Finset.mem_filter] at hqL
    exact Finset.mem_erase.mpr ⟨hqL.1, hqL.2.1⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hp] at h1
  have h2 : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

theorem twelve_le {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  classical
  have hdc : ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card =
      ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : ∑ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ ∑ _p ∈ S, (S.card - 1) :=
    Finset.sum_le_sum (fun p hp => by
      have h2 := three_lines_le hA hp
      omega)
  rw [← Finset.mul_sum, hdc, Finset.sum_congr rfl (fun L hL => four_pts (hA L hL)),
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2.H1 := by
  intro U L hL
  classical
  refine ⟨?_, OMA.Fable.twelve_le hL⟩
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (g := fun _ => 4) (fun l hl => ?_)).trans ?_
  · rw [← Finset.card_filter]
    exact OMA.Fable.four_pts (hL l hl)
  · rw [Finset.sum_const, smul_eq_mul, mul_comm]
