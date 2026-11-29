import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2
import Mathlib

namespace OMA.Fable

theorem pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hs

theorem simple_unique (n : ℕ) (hn : 0 < n)
    (hpf : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) {q s r : ℕ}
    (hq : q ∈ n.primeFactors) (hq1 : n.factorization q = 1)
    (hs : s ∈ n.primeFactors) (hs1 : n.factorization s = 1)
    (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr1 : n.factorization r = 1)
    (h1 : r ∣ q + 1) (h2 : r ∣ s + 1) : q = s := by
  by_contra hne
  have hrp := (Nat.mem_primeFactors.mp hr).1
  have hsub : ({q, s} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hq
    · exact hs
  have hprod : ∏ p ∈ ({q, s} : Finset ℕ), (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hpf]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hne, hq1, hs1, pow_one, pow_one, add_comm 1 q, add_comm 1 s] at hprod
  have hsq : r * r ∣ 2 * n := (Nat.mul_dvd_mul h1 h2).trans hprod
  have hodd : Odd r := hrp.eq_two_or_odd'.resolve_left hr2
  have hrn : r * r ∣ n := (Nat.coprime_two_right.mpr (hodd.mul hodd)).dvd_of_dvd_mul_left hsq
  have h2le : 2 ≤ n.factorization r :=
    (hrp.pow_dvd_iff_le_factorization hn.ne').mp (by rw [pow_two]; exact hrn)
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2.H1 := by
  intro n hU P q hq s hs r hr h1 h2
  simp only [P, Finset.mem_filter] at hq hs hr
  exact OMA.Fable.simple_unique n hU.2 (OMA.Fable.pf hU) hq.1 hq.2.2 hs.1 hs.2.2 hr.1 hr.2.1 hr.2.2 h1 h2
