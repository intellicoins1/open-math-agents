import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2
import Mathlib

namespace OMA.Fable

theorem four_pow_bound : ∀ r : ℕ, 3 ^ r * (r + 3) ≤ 3 * 4 ^ r := by
  intro r
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h3 : 3 ^ r * (3 * r + 12) ≤ 3 ^ r * (4 * (r + 3)) := Nat.mul_le_mul_left _ (by omega)
    calc 3 ^ (r + 1) * (r + 1 + 3) = 3 ^ r * (3 * r + 12) := by ring
      _ ≤ 3 ^ r * (4 * (r + 3)) := h3
      _ = 4 * (3 ^ r * (r + 3)) := by ring
      _ ≤ 4 * (3 * 4 ^ r) := Nat.mul_le_mul_left _ ih
      _ = 3 * 4 ^ (r + 1) := by ring

theorem term_bound (T p r : ℕ) (hp : 2 ≤ p) :
    2 * 4 ^ r * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) ≤ 3 ^ r * T := by
  have h4 : 4 * ((p + 1) / 2) ≤ 3 * p := by omega
  have h5 : 4 ^ r * ((p + 1) / 2) ^ r ≤ 3 ^ r * p ^ r := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h4 r
  have h6 : T / p ^ (r + 1) * p ^ (r + 1) ≤ T := Nat.div_mul_le_self T _
  calc 2 * 4 ^ r * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r)
      = 2 * (T / p ^ (r + 1)) * (4 ^ r * ((p + 1) / 2) ^ r) := by ring
    _ ≤ 2 * (T / p ^ (r + 1)) * (3 ^ r * p ^ r) := Nat.mul_le_mul_left _ h5
    _ = 3 ^ r * ((T / p ^ (r + 1)) * (2 * p ^ r)) := by ring
    _ ≤ 3 ^ r * ((T / p ^ (r + 1)) * (p * p ^ r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp))
    _ = 3 ^ r * ((T / p ^ (r + 1)) * p ^ (r + 1)) := by rw [pow_succ']
    _ ≤ 3 ^ r * T := Nat.mul_le_mul_left _ h6

theorem sqrt_sum_bound (P : Finset ℕ) (M D : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∃ r N : ℕ, ∀ T ≥ N, D * (Nat.sqrt (M * T) + 1 +
      ∑ p ∈ P, (T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r) ≤ T := by
  obtain ⟨r, hr_def⟩ : ∃ r, r = 6 * D * P.card := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ C, C = ∑ p ∈ P, ((p + 1) / 2) ^ r := ⟨_, rfl⟩
  refine ⟨r, 16 * D ^ 2 * M + 4 * D * (1 + C), fun T hT => ?_⟩
  have hsplit : ∑ p ∈ P, (T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r =
      ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r + C := by
    rw [hC_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have hX : 2 * 4 ^ r * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r ≤
      P.card * (3 ^ r * T) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ P, 2 * 4 ^ r * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r)
        ≤ ∑ _p ∈ P, 3 ^ r * T :=
          Finset.sum_le_sum (fun p hp => term_bound T p r (hP p hp).two_le)
      _ = P.card * (3 ^ r * T) := by rw [Finset.sum_const, smul_eq_mul]
  have hr := four_pow_bound r
  have e : r + 3 = 3 * (2 * D * P.card + 1) := by
    rw [hr_def]
    ring
  rw [e] at hr
  have h7 : 3 ^ r * (2 * D * P.card + 1) ≤ 4 ^ r := by
    have h70 : 3 * (3 ^ r * (2 * D * P.card + 1)) ≤ 3 * 4 ^ r := by
      calc 3 * (3 ^ r * (2 * D * P.card + 1)) = 3 ^ r * (3 * (2 * D * P.card + 1)) := by ring
        _ ≤ 3 * 4 ^ r := hr
    exact Nat.le_of_mul_le_mul_left h70 (by norm_num)
  have hr2 : 2 * D * P.card * 3 ^ r ≤ 4 ^ r := by
    calc 2 * D * P.card * 3 ^ r = 3 ^ r * (2 * D * P.card) := by ring
      _ ≤ 3 ^ r * (2 * D * P.card + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ 4 ^ r := h7
  have hDX : 4 * D * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r ≤ T := by
    have h8 : 4 ^ r * (4 * D * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) ≤ 4 ^ r * T := by
      calc 4 ^ r * (4 * D * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r)
          = 2 * D * (2 * 4 ^ r * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) := by ring
        _ ≤ 2 * D * (P.card * (3 ^ r * T)) := Nat.mul_le_mul_left _ hX
        _ = (2 * D * P.card * 3 ^ r) * T := by ring
        _ ≤ 4 ^ r * T := Nat.mul_le_mul_right _ hr2
    exact Nat.le_of_mul_le_mul_left h8 (by positivity)
  have h9 : 16 * D ^ 2 * M ≤ T := le_trans (Nat.le_add_right _ _) hT
  have hC : 4 * D * (1 + C) ≤ T := le_trans (Nat.le_add_left _ _) hT
  have hS : 4 * D * Nat.sqrt (M * T) ≤ T := by
    have h10 : (4 * D * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := by
      calc (4 * D * Nat.sqrt (M * T)) ^ 2
          = 16 * D ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
        _ ≤ 16 * D ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
        _ = (16 * D ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right _ h9
        _ = T ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h10
  rw [hsplit]
  have hfin : 4 * (D * (Nat.sqrt (M * T) + 1 +
      (∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r + C))) ≤ 4 * T := by
    calc 4 * (D * (Nat.sqrt (M * T) + 1 +
          (∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r + C)))
        = 4 * D * Nat.sqrt (M * T) + 4 * D * (1 + C) +
          4 * D * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r := by ring
      _ ≤ T + T + T := Nat.add_le_add (Nat.add_le_add hS hC) hDX
      _ ≤ 4 * T := by omega
  exact Nat.le_of_mul_le_mul_left hfin (by norm_num)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2.H1 := by
  intro P M D hP
  exact OMA.Fable.sqrt_sum_bound P M D hP
