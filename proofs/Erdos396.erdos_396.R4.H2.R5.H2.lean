import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5
import Mathlib

namespace OMA.Fable

theorem fact_pow_witness (k m : ℕ) (hm : 1 ≤ m) :
    k < m * (k + 2).factorial ^ (k + 1) - 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ m * (k + 2).factorial ^ (k + 1) - 1 + 1) ∧
    (∀ p i : ℕ, p.Prime → k + 1 < p → i ≤ k → ¬ p ∣ m * (k + 2).factorial ^ (k + 1) - 1 - i →
      (m * (k + 2).factorial ^ (k + 1) - 1 - i).factorization p = 0) := by
  have h1 : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial _
  have h2 : (k + 2).factorial ≤ (k + 2).factorial ^ (k + 1) := Nat.le_self_pow (by omega) _
  have h3 : (k + 2).factorial ^ (k + 1) ≤ m * (k + 2).factorial ^ (k + 1) :=
    Nat.le_mul_of_pos_left _ hm
  refine ⟨by omega, fun p hp hpk => ?_,
    fun p i hp _ _ hnd => Nat.factorization_eq_zero_of_not_dvd hnd⟩
  have h4 : m * (k + 2).factorial ^ (k + 1) - 1 + 1 = m * (k + 2).factorial ^ (k + 1) := by omega
  rw [h4]
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd ((Nat.Prime.dvd_factorial hp).mpr (by omega)) _) _

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5.H2 := by
  intro k m hm
  exact OMA.Fable.fact_pow_witness k m hm
