import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1
import Mathlib

namespace OMA.Fable

theorem prod_two_pow_mul (a c : ℕ) (ha : 0 < a) (hc : Odd c) :
    (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) =
      (2 ^ a + 1) * (∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hc) ⟨0, rfl⟩
  have h2a : (2 ^ a) ≠ 0 := by positivity
  have hcop : Nat.Coprime (2 ^ a) c := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hc)
  have hp2 : (2 ^ a).primeFactors = {2} := Nat.primeFactors_prime_pow (by omega) Nat.prime_two
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a hc0, hp2, Finset.insert_eq]
  have h2not : 2 ∉ c.primeFactors := by
    intro h
    exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    have h2mem : 2 ∈ (2 ^ a).primeFactors := by
      rw [hp2]
      exact Finset.mem_singleton_self 2
    rw [Nat.factorization_eq_of_coprime_left hcop (List.mem_toFinset.mp h2mem),
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  rw [hpf, Finset.prod_insert h2not, hf2, add_comm 1 (2 ^ a)]
  congr 1
  refine Finset.prod_congr rfl (fun s hs => ?_)
  rw [Nat.factorization_eq_of_coprime_right hcop (List.mem_toFinset.mp hs)]

theorem fermat_dvd_tail (a c : ℕ) (ha : 0 < a) (hc : Odd c) (S : Finset ℕ)
    (h : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    2 ^ a + 1 ∣ c * ∏ p ∈ S, p := by
  rw [prod_two_pow_mul a c ha hc] at h
  have h1 : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have e : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by ring
    rw [e, ← h, mul_assoc]
    exact Dvd.intro _ rfl
  have hodd : Odd (2 ^ a + 1) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  exact (Nat.Coprime.pow_right (a + 1) (Nat.coprime_two_right.mpr hodd)).dvd_of_dvd_mul_left h1

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H1 := by
  intro c a hc ha S b u h
  exact ⟨OMA.Fable.prod_two_pow_mul a c (by omega) hc,
    OMA.Fable.fermat_dvd_tail a c (by omega) hc S h⟩
