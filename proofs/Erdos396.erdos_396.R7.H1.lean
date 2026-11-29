import OMAReductions.R_Erdos396_erdos_396_R7
import Mathlib

namespace OMA.Fable

theorem val_desc (p n : ℕ) [Fact p.Prime] : ∀ k : ℕ, k ≤ n →
    padicValNat p (n.descFactorial k) = ∑ i ∈ Finset.range k, padicValNat p (n - i) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have h1 : n - k ≠ 0 := by omega
    have h2 : n.descFactorial k ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [Nat.descFactorial_succ, padicValNat.mul h1 h2, ih (by omega), Finset.sum_range_succ,
      Nat.add_comm]

theorem desc_dvd_central_of_digits (k n : ℕ) (hk : k < n)
    (h : ∀ p : ℕ, p.Prime → p ≤ n →
      (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) +
        (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum) :
    Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  have hd0 : Nat.descFactorial n (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  rw [← Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, val_desc p n (k + 1) (by omega)]
    by_cases hpn : p ≤ n
    · have h1 := h p hp hpn
      have h2 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
      have e : 2 * n = n + n := two_mul n
      rw [e] at h1
      rw [Nat.centralBinom_eq_two_mul_choose, e]
      have h3 : (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) ≤
          (p - 1) * padicValNat p ((n + n).choose n) := by omega
      have h4 := hp.two_le
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    · have hz : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
        Finset.sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (fun hd => by
          have h5 := Finset.mem_range.mp hi
          have h6 := Nat.le_of_dvd (by omega) hd
          omega))
      rw [hz]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7.H1 := by
  intro k n hk h
  exact OMA.Fable.desc_dvd_central_of_digits k n hk h
