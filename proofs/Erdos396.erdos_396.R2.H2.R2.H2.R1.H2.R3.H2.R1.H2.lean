import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1.H2 := by
  intro n p hp _
  classical
  refine Finset.card_le_card ?_
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨?_, hj.2⟩
  have h1 : 1 ≤ j := (Finset.mem_Ico.mp hj.1).1
  rw [Finset.mem_Icc]
  refine ⟨h1, Nat.le_log_of_pow_le hp.one_lt ?_⟩
  have h2 : (n / p ^ (j - 1)) % p ≤ n / p ^ (j - 1) := Nat.mod_le _ _
  have h3 : p ^ (j - 1) * (n / p ^ (j - 1)) ≤ n := Nat.mul_div_le n (p ^ (j - 1))
  have h4 : p ^ j = p ^ (j - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel h1]
  have h5 : p ^ (j - 1) * p ≤ p ^ (j - 1) * (2 * (n / p ^ (j - 1))) :=
    Nat.mul_le_mul_left _ (le_trans hj.2 (Nat.mul_le_mul_left 2 h2))
  have h6 : p ^ (j - 1) * (2 * (n / p ^ (j - 1))) = 2 * (p ^ (j - 1) * (n / p ^ (j - 1))) := by
    ring
  omega
