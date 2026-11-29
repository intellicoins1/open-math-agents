import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2
import Mathlib

namespace OMA.Fable

theorem lte_two (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    (1 + 2 ^ a).factorization p ≤ (2 ^ (p - 1) - 1).factorization p + a.factorization p := by
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    have h : ¬ 2 ∣ 1 + 2 ^ a := by
      have h1 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact Nat.zero_le _
  · have hfact : Fact p.Prime := ⟨hp⟩
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      obtain ⟨k, hk⟩ := hodd
      omega
    have hx : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow (by omega)
    have hfer : p ∣ 2 ^ (p - 1) - 1 := by
      have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      exact (Nat.modEq_iff_dvd' (by omega)).mp h.symm
    have hnd : ¬ p ∣ 2 ^ (p - 1) := by
      intro h
      have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      omega
    have hlte := padicValNat.pow_sub_pow (p := p) hodd hx hfer hnd (n := 2 * a) (by omega)
    have hdvd : 1 + 2 ^ a ∣ (2 ^ (p - 1)) ^ (2 * a) - 1 ^ (2 * a) := by
      have e : (2 ^ (p - 1)) ^ (2 * a) - 1 ^ (2 * a) = (2 ^ (2 * a)) ^ (p - 1) - 1 ^ (p - 1) := by
        rw [one_pow, one_pow, ← pow_mul, ← pow_mul, mul_comm]
      rw [e]
      have h1 : 2 ^ (2 * a) - 1 ∣ (2 ^ (2 * a)) ^ (p - 1) - 1 ^ (p - 1) :=
        Nat.sub_dvd_pow_sub_pow _ _ _
      have h2 : 1 + 2 ^ a ∣ 2 ^ (2 * a) - 1 := by
        have e2 : 2 ^ (2 * a) - 1 = (2 ^ a) ^ 2 - 1 ^ 2 := by
          rw [← pow_mul, mul_comm a 2, one_pow]
        rw [e2, Nat.pow_two_sub_pow_two, add_comm]
        exact dvd_mul_right _ _
      exact h2.trans h1
    have hne : (2 ^ (p - 1)) ^ (2 * a) - 1 ^ (2 * a) ≠ 0 := by
      rw [one_pow]
      have h1 : 1 < (2 ^ (p - 1)) ^ (2 * a) := Nat.one_lt_pow (by omega) hx
      omega
    have h1 : (1 + 2 ^ a).factorization p ≤
        ((2 ^ (p - 1)) ^ (2 * a) - 1 ^ (2 * a)).factorization p :=
      (Nat.factorization_le_iff_dvd (by positivity) hne).mpr hdvd p
    have h6 : padicValNat p (2 * a) = padicValNat p a := by
      rw [padicValNat.mul (by norm_num) (by omega),
        padicValNat.eq_zero_of_not_dvd (fun h => by
          have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
          omega), zero_add]
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at h1
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2.H1 := by
  intro p a hp ha
  exact OMA.Fable.lte_two p a hp ha
