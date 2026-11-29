import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H1_R3
import Mathlib

namespace OMA.Fable

theorem two_pow_succ_dvd (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 5 ≤ a)
    (hE : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    2 ^ a + 1 ∣ c * (∏ p ∈ S, p) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact absurd hc (by decide)
  have hb0 : 2 ^ a * c ≠ 0 := Nat.mul_ne_zero (by positivity) hc0
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c, hb0⟩
  have hfac : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Nat.factorization_pow]
    have h2 : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
    have h4 : c.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => by
        rcases hc with ⟨m, hm⟩
        omega)
    simp [h2, h4]
  have hdu : 1 + 2 ^ (2 ^ a * c).factorization 2 ∣
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) :=
    Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2mem
  rw [hfac] at hdu
  have hd2 : 1 + 2 ^ a ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hE]
    exact Dvd.dvd.mul_right hdu _
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    have h1 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have e : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * (∏ p ∈ S, p)) := by ring
  rw [e] at hd2
  rw [add_comm]
  exact hcop.dvd_of_dvd_mul_left hd2

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H1_R3.H2 := by
  intro c a S hc ha _ hE
  exact OMA.Fable.two_pow_succ_dvd c a S hc ha hE
