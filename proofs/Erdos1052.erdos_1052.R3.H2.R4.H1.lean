import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4.H1 := by
  intro a q ha hq hd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hsplit : 2 ^ a.factorization 2 * (a / 2 ^ a.factorization 2) = a :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd a 2)
  have hd' : q ∣ (2 ^ (a / 2 ^ a.factorization 2)) ^ (2 ^ a.factorization 2) + 1 := by
    rw [← pow_mul, mul_comm, hsplit, add_comm]
    exact hd
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hd'
  exact Dvd.intro_left k (by omega)
