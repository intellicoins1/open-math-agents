import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R2.H1 := by
  intro q r hq hr h32 hc
  have h2 := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc] at h2
  have hpow : 2 ^ (1 + q).factorization 2 % 31 = 2 ^ ((1 + q).factorization 2 % 5) % 31 := by
    conv_lhs => rw [← Nat.div_add_mod ((1 + q).factorization 2) 5, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  intro h1
  have h3 : (1 + q) % 31 = 1 := by
    rw [← h2, Nat.mul_mod, hpow, ← Nat.mul_mod]
    exact h1
  have h4 : 31 ∣ q := by omega
  have h5 : 31 = q := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h4
  subst h5
  have hodd : ¬ 2 ∣ r := by
    rw [← hc]
    exact Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
  have hdvd : r ∣ 2 ^ 5 := ⟨2 ^ (1 + 31).factorization 2, by rw [mul_comm]; exact h2.symm⟩
  have hcop : Nat.Coprime r (2 ^ 5) :=
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm).pow_right 5
  have hr1 : r = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
  omega
