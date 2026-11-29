import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2
import Mathlib

namespace OMA.Fable

theorem digit_sum_iff (p n : ℕ) (hp : p.Prime) :
    p ∣ n.centralBinom ↔ (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  have hp1 : 1 ≤ p - 1 := by
    have h2 := hp.two_le
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    hp.dvd_iff_one_le_factorization (Nat.choose_pos (by omega)).ne', Nat.factorization_def _ hp]
  constructor
  · intro hv
    have h3 : 1 ≤ (p - 1) * padicValNat p ((n + n).choose n) := Nat.mul_pos hp1 hv
    omega
  · intro hlt
    by_contra hv
    have hz : padicValNat p ((n + n).choose n) = 0 := by omega
    rw [hz, Nat.mul_zero] at h
    omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2.H2 := by
  intro p n hp h
  exact (OMA.Fable.digit_sum_iff p n hp).mpr h
