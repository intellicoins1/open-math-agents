import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2
import Mathlib

namespace OMA.Fable

theorem fact_two_of_mod_four (x : ℕ) (h : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx : x ≠ 0 := by omega
  have h1 : 1 ≤ x.factorization 2 := by
    refine (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp ?_
    rw [pow_one]
    omega
  have h2 : ¬ 2 ≤ x.factorization 2 := by
    intro h2
    have h3 := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr h2
    have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [e4] at h3
    omega
  omega

theorem one_add_pow_mod_four (p e : ℕ) (hodd : p % 2 = 1) (h : Even e ∨ p % 4 = 1) :
    (1 + p ^ e) % 4 = 2 := by
  have hpe : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hsq : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        rcases hmod with h | h
        · rw [h]
        · rw [h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq]
      simp
    · rw [Nat.pow_mod, h]
      simp
  omega

theorem two_le_fact_two (p e : ℕ) (h3 : p % 4 = 3) (he : Odd e) :
    2 ≤ (1 + p ^ e).factorization 2 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, h3]
  have hpe : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, h3]
    simp
  have hx : 1 + p ^ (2 * k + 1) ≠ 0 := by omega
  refine (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp ?_
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [e4]
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H1 := by
  intro p e hp h2 h
  exact OMA.Fable.fact_two_of_mod_four _
    (OMA.Fable.one_add_pow_mod_four p e (Nat.odd_iff.mp (hp.odd_of_ne_two h2)) h)
