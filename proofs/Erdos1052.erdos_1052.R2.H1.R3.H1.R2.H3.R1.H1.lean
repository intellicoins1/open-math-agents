import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1
import Mathlib

namespace OMA.Fable

theorem pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hs

theorem odd_primes_le (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have h1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
    rw [Finset.mem_erase] at hp
    have hpp := (Nat.mem_primeFactors.mp hp.2).1
    have hodd : Odd p := hpp.eq_two_or_odd'.resolve_left hp.1
    exact even_iff_two_dvd.mp (odd_one.add_odd hodd.pow)
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  rw [Finset.prod_const] at h1
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h]
    exact h1.trans h2
  have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self] at h4
  omega

theorem two_adic_part (n : ℕ) (hn : 0 < n)
    (hpf : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    [DecidablePred fun p => p ≠ 2 ∧ n.factorization p = 1]
    (h4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    3 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 ∧
      9 ≤ 2 ^ n.factorization 2 + 1 := by
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆
      n.primeFactors.erase 2 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_erase.mpr ⟨hp.2.1, hp.1⟩
  have h1 := odd_primes_le n hn hpf
  have h2 := Finset.card_le_card hsub
  have h3 : 3 ≤ n.factorization 2 := by omega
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
  have hd2 : 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
    apply hcop.dvd_of_dvd_mul_left
    rw [hsplit]
    exact hdn
  have h8 : 2 ^ 3 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) h3
  exact ⟨h3, hd2, by omega⟩

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1.H1 := by
  intro n hU h4
  exact OMA.Fable.two_adic_part n hU.2 (OMA.Fable.pf hU) h4
