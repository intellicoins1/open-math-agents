import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R2_H1_R3
import Mathlib

namespace OMA.Fable

theorem two_adic_count (c : ℕ) (hc : Odd c) (a : ℕ) (S : Finset ℕ) (ha : 5 ≤ a)
    (hP : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hE : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact absurd hc (by decide)
  have hb0 : 2 ^ a * c ≠ 0 := Nat.mul_ne_zero (by positivity) hc0
  have hodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    obtain ⟨hpp, hnd⟩ := hP p hp
    rcases hpp.eq_two_or_odd with h | h
    · exfalso
      apply hnd
      rw [h]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
    · exact h
  have hu0 : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hs0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hp0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have h1 : ((∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p))).factorization 2 =
      ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2 := by rw [hE]
  rw [Nat.factorization_mul hu0 hs0, Nat.factorization_mul (Nat.mul_ne_zero (by norm_num) hb0) hp0,
    Nat.factorization_mul (by norm_num) hb0, Nat.factorization_mul (by positivity) hc0,
    Nat.factorization_prod (S := S) (g := fun p => 1 + p) (fun p _ => by positivity),
    Nat.factorization_prod (S := S) (g := fun p => p) (fun p hp => (hP p hp).1.ne_zero)] at h1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply] at h1
  have h2 : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have h3 : (2 ^ a).factorization 2 = a := by
    rw [Nat.factorization_pow]
    simp [h2]
  have h4 : c.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by
      rcases hc with ⟨m, hm⟩
      omega)
  have h5 : ∑ p ∈ S, p.factorization 2 = 0 :=
    Finset.sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (fun h => by
      have := hodd p hp
      omega))
  rw [h2, h3, h4, h5] at h1
  have hsum : (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := by omega
  refine ⟨hsum, ?_⟩
  have hone : ∀ t ∈ S, 1 ≤ (1 + t).factorization 2 := by
    intro t ht
    have h6 := hodd t ht
    exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (by omega)
  calc S.card = ∑ _t ∈ S, 1 := by simp
    _ ≤ ∑ t ∈ S, (1 + t).factorization 2 := Finset.sum_le_sum hone
    _ ≤ a + 1 := hsum

theorem two_adic_count34 (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 5 ≤ a)
    (hP : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hE : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 := by
  have hsum := (two_adic_count c hc a S ha hP hE).1
  have hodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    obtain ⟨hpp, hnd⟩ := hP p hp
    rcases hpp.eq_two_or_odd with h | h
    · exfalso
      apply hnd
      rw [h]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
    · exact h
  have hpt : ∀ t ∈ S, (if t % 4 = 3 then 1 else 0) + 1 ≤ (1 + t).factorization 2 := by
    intro t ht
    have h6 := hodd t ht
    split_ifs with h3
    · have h4 : (2 : ℕ) ^ 2 ∣ 1 + t := by
        rw [show (2 : ℕ) ^ 2 = 4 from rfl]
        omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4
    · exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (by omega)
  calc (S.filter (fun p => p % 4 = 3)).card + S.card
      = ∑ t ∈ S, ((if t % 4 = 3 then 1 else 0) + 1) := by
        rw [Finset.sum_add_distrib, Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ t ∈ S, (1 + t).factorization 2 := Finset.sum_le_sum hpt
    _ ≤ a + 1 := hsum

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R2_H1_R3.H3 := by
  intro c a S hc ha hP hE
  exact OMA.Fable.two_adic_count34 c a S hc ha hP hE
