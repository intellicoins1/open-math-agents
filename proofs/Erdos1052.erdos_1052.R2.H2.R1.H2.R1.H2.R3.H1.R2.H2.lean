import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H1_R2
import Mathlib

namespace OMA.Fable

theorem pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hs

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H1_R2.H2 := by
  intro n hU
  exact ⟨hU.2, OMA.Fable.pf hU⟩
