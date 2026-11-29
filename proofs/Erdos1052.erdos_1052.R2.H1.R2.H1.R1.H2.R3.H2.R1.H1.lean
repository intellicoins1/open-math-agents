import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1.H1 := by
  intro p q r hp hp2 h
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      rw [h0, pow_zero] at h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact h0
  refine ⟨hr, ?_⟩
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hq
  have h1 : p ∣ q ^ r := dvd_pow hq (by omega)
  have h2 : p ∣ 1 + q ^ r - q ^ r := Nat.dvd_sub h h1
  rw [Nat.add_sub_cancel] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
