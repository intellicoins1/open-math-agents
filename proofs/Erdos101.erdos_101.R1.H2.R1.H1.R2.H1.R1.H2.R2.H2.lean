import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem totalDegree_pderiv_le (i : Fin 2) (F : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree := by
  classical
  have hF : MvPolynomial.pderiv i F = ∑ v ∈ F.support,
      MvPolynomial.pderiv i (MvPolynomial.monomial v (MvPolynomial.coeff v F)) := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff F]
    rw [map_sum]
  rw [hF]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le ?_
  intro s hs
  rw [MvPolynomial.pderiv_monomial]
  refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [Finsupp.tsub_apply]
  exact Nat.sub_le _ _

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R2.H2 := by
  intro F
  exact OMA.Fable.totalDegree_pderiv_le 1 F
