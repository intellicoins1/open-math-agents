import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib

namespace OMA.Fable

theorem pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hs

theorem fermat_dvd_odd_part (n : ℕ) (hn : 0 < n)
    (hpf : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdvd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hpf, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hodd : Odd (2 ^ n.factorization 2 + 1) :=
    (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  have hdn : 2 ^ n.factorization 2 + 1 ∣ n :=
    (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdvd
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ n.factorization 2) := by
    rw [add_comm]
    exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  have hsplit : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  apply hcop.dvd_of_dvd_mul_left
  rw [hsplit]
  exact hdn

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro n hU
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases ha : n.factorization 2 = 0
  · rw [ha, pow_zero, Nat.div_one]
    exact hU.2
  · have hd := OMA.Fable.fermat_dvd_odd_part n hU.2 (OMA.Fable.pf hU) (by omega)
    have hpos : 0 < n / 2 ^ n.factorization 2 :=
      Nat.div_pos (Nat.le_of_dvd hU.2 (Nat.ordProj_dvd n 2)) (by positivity)
    have h1 := Nat.le_of_dvd hpos hd
    have h2 : n.factorization 2 < 2 ^ n.factorization 2 := Nat.lt_pow_self (by norm_num)
    omega
