import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H1 := by
  intro r q hq hd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 2 ^ (2 ^ r) := dvd_pow_self 2 (by positivity)
    omega
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hd
  exact Dvd.intro_left k (by omega)
