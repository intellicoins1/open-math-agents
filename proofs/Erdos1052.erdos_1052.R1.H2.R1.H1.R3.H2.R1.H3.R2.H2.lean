import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R2
import Mathlib

namespace OMA.Fable

theorem pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R2.H2 := by
  intro n hU
  exact ⟨hU.2, OMA.Fable.pf hU⟩
