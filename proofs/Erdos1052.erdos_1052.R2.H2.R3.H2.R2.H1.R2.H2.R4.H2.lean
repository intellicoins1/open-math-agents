import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4.H2 := by
  intro q h5
  obtain ⟨k, hk⟩ := h5
  have h1 : 2 ^ (1 + q).factorization 2 % 31 = 1 := by
    rw [hk, pow_mul, Nat.pow_mod]
    norm_num
  have h2 := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h3 : (2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q)) % 31 =
      ordCompl[2] (1 + q) % 31 := by
    rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod]
  rw [← h3, h2]
