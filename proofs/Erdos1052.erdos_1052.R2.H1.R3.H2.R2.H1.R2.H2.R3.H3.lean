import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R3
import Mathlib

namespace OMA.Fable

theorem pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hs

theorem unitary_two_part (n : ℕ) (hpos : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  have hn0 : n ≠ 0 := by omega
  have h2 : 2 ∣ n := by
    by_contra hodd
    have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact hodd hpn
      have hpodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
      have h3 : Even (p ^ n.factorization p + 1) := hpodd.add_one
      rw [Nat.add_comm]
      exact even_iff_two_dvd.mp h3
    have hpow : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hprod, ← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ hev
    have hcard : n.primeFactors.card ≤ 1 := by
      by_contra hc
      have h4 : 2 ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 (by omega)
      have h5 : 2 ^ 2 ∣ 2 * n := dvd_trans h4 hpow
      have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [e4] at h5
      omega
    rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
    · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp, Finset.prod_empty] at hprod
      omega
    · have hone : n.primeFactors.card = 1 := by omega
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hone
      have hqm : q ∈ n.primeFactors := by
        rw [hq]
        exact Finset.mem_singleton_self q
      have hqp := Nat.prime_of_mem_primeFactors hqm
      have hdn : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
      rw [hq, Finset.prod_singleton] at hprod
      have h6 : q ^ n.factorization q ∣ 1 + q ^ n.factorization q := by
        rw [hprod]
        exact Dvd.dvd.mul_left hdn 2
      have h7 : q ^ n.factorization q ∣ 1 := by
        have h := Nat.dvd_sub h6 (dvd_refl _)
        rwa [Nat.add_sub_cancel] at h
      have h8 : q ^ n.factorization q = 1 := Nat.dvd_one.mp h7
      have h9 : 1 ≤ n.factorization q :=
        (hqp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hqm)
      have h10 : q ≤ q ^ n.factorization q := Nat.le_self_pow (by omega) q
      have h11 := hqp.two_le
      omega
  have ha : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2
  refine ⟨ha, ?_⟩
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  have hsplit : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hc1 : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    have h' : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 * 2 ^ n.factorization 2) :=
    Nat.Coprime.mul_right hc1 (Nat.Coprime.pow_right _ hc1)
  have hd2 : 2 ^ n.factorization 2 + 1 ∣ 2 * 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
    rw [Nat.mul_assoc, hsplit, Nat.add_comm]
    exact hd
  exact hcop.dvd_of_dvd_mul_left hd2

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R3.H3 := by
  intro n h
  exact OMA.Fable.unitary_two_part n h.2 (OMA.Fable.pf h)
