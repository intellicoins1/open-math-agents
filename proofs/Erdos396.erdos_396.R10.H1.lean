import OMAReductions.R_Erdos396_erdos_396_R10
import Mathlib

namespace OMA.Fable

theorem prime_dvd_desc (p n : ℕ) (hp : p.Prime) :
    ∀ m, p ∣ n.descFactorial m → ∃ i < m, p ∣ n - i := by
  intro m
  induction m with
  | zero =>
    intro h
    rw [Nat.descFactorial_zero] at h
    exact absurd h hp.not_dvd_one
  | succ m ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨m, Nat.lt_succ_self m, h1⟩
    · obtain ⟨i, hi, hd⟩ := ih h2
      exact ⟨i, Nat.lt_succ_of_lt hi, hd⟩

theorem big_prime_split (k n : ℕ) (hk : k < n) :
    (Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n → ∀ p : ℕ, p.Prime → 3 ≤ p →
      2 * n < 3 * p → ¬ p ∣ Nat.descFactorial n (k + 1)) ∧
    ((∀ p : ℕ, p.Prime → p = 2 ∨ 3 * p ≤ 2 * n →
        (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p) →
      (∀ p : ℕ, p.Prime → 3 ≤ p → 2 * n < 3 * p → ¬ p ∣ Nat.descFactorial n (k + 1)) →
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n) := by
  have hd0 : Nat.descFactorial n (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  constructor
  · intro hdvd p hp h3 hbig hpd
    have hpn : p ≤ n := by
      obtain ⟨i, hi, hdi⟩ := prime_dvd_desc p n hp (k + 1) hpd
      have h4 := Nat.le_of_dvd (by omega) hdi
      omega
    have hz := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
      (by omega : 2 < n) hpn hbig
    have hpc : p ∣ Nat.centralBinom n := hpd.trans hdvd
    have h5 := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hpc
    omega
  · intro hsmall hbigp
    rw [← Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
    intro p
    by_cases hp : p.Prime
    · by_cases hc : p = 2 ∨ 3 * p ≤ 2 * n
      · exact hsmall p hp hc
      · have h2 := hp.two_le
        have h3 : 3 ≤ p := by omega
        have hb : 2 * n < 3 * p := by omega
        rw [Nat.factorization_eq_zero_of_not_dvd (hbigp p hp h3 hb)]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10.H1 := by
  intro k n hk
  exact OMA.Fable.big_prime_split k n hk
