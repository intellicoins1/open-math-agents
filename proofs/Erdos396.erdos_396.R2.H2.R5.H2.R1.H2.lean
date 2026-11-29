import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R1
import Mathlib

namespace OMA.Fable

theorem two_mul_le_sq_add_one (r : ℕ) : 2 * r ≤ r * r + 1 := by
  induction r with
  | zero => norm_num
  | succ n ih => nlinarith [Nat.zero_le (n * n)]

theorem pow_cmp_64_81 (s : ℕ) (hs : 5 ≤ s) : 8 * 64 ^ s ≤ 3 * 81 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    omega

theorem sqrt_tail_ineq (k M : ℕ) : ∃ a : ℕ, ∀ s T : ℕ, a ≤ s → (2 ^ s) ^ (4 * s + 1) ≤ T →
    (k + 1) * (Nat.sqrt (M * T) + 1) + 2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)
      ≤ T / (2 ^ s) := by
  refine ⟨8 * (k + 1) ^ 2 * (M + 1) + 5, fun s T hs hT => ?_⟩
  have hQ : 0 < 2 ^ s := pow_pos (by norm_num) s
  have hW : 0 < 3 ^ (4 * s + 1) := pow_pos (by norm_num) _
  have hs5 : 5 ≤ s := by omega
  have hslt : s < 2 ^ s := @Nat.lt_two_pow_self s
  have hcQ : 8 * (k + 1) ^ 2 * (M + 1) ≤ 2 ^ s := by omega
  have hQ3 : 2 ^ s * (2 ^ s * 2 ^ s) ≤ T := by
    refine le_trans ?_ hT
    calc 2 ^ s * (2 ^ s * 2 ^ s) = (2 ^ s) ^ 3 := by ring
      _ ≤ (2 ^ s) ^ (4 * s + 1) := Nat.pow_le_pow_right hQ (by omega)
  have hT1 : 1 ≤ T := by
    have h1 : 1 ≤ 2 ^ s * (2 ^ s * 2 ^ s) := Nat.mul_pos hQ (Nat.mul_pos hQ hQ)
    omega
  have hr2 : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
  have hr1 : (Nat.sqrt (M * T) + 1) * (Nat.sqrt (M * T) + 1) ≤ 2 * ((M + 1) * T) := by
    have h := two_mul_le_sq_add_one (Nat.sqrt (M * T))
    have e : (Nat.sqrt (M * T) + 1) * (Nat.sqrt (M * T) + 1)
        = Nat.sqrt (M * T) * Nat.sqrt (M * T) + 2 * Nat.sqrt (M * T) + 1 := by ring
    have e2 : (M + 1) * T = M * T + T := by ring
    rw [e, e2]
    omega
  have h1 : 2 * (2 ^ s * ((k + 1) * (Nat.sqrt (M * T) + 1))) ≤ T := by
    rw [← Nat.mul_self_le_mul_self_iff]
    calc 2 * (2 ^ s * ((k + 1) * (Nat.sqrt (M * T) + 1)))
          * (2 * (2 ^ s * ((k + 1) * (Nat.sqrt (M * T) + 1))))
        = 4 * (k + 1) ^ 2 * (2 ^ s * 2 ^ s)
            * ((Nat.sqrt (M * T) + 1) * (Nat.sqrt (M * T) + 1)) := by ring
      _ ≤ 4 * (k + 1) ^ 2 * (2 ^ s * 2 ^ s) * (2 * ((M + 1) * T)) :=
          Nat.mul_le_mul_left _ hr1
      _ = 8 * (k + 1) ^ 2 * (M + 1) * (2 ^ s * 2 ^ s) * T := by ring
      _ ≤ 2 ^ s * (2 ^ s * 2 ^ s) * T :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcQ)
      _ ≤ T * T := Nat.mul_le_mul_right _ hQ3
  have hpow : 2 * (2 ^ s * (2 * 2 ^ (4 * s + 1) * 2 ^ s)) ≤ 3 ^ (4 * s + 1) := by
    have e64 : (64 : ℕ) ^ s = 2 ^ (6 * s) := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
    have e81 : (81 : ℕ) ^ s = 3 ^ (4 * s) := by
      rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul]
    have e1 : 2 * (2 ^ s * (2 * 2 ^ (4 * s + 1) * 2 ^ s)) = 8 * 64 ^ s := by
      rw [e64]; ring
    have e2 : 3 ^ (4 * s + 1) = 3 * 81 ^ s := by
      rw [e81]; ring
    rw [e1, e2]
    exact pow_cmp_64_81 s hs5
  have h2 : 2 * (2 ^ s * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1))) ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ hW
    calc 2 * (2 ^ s * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1))) * 3 ^ (4 * s + 1)
        = 2 * 2 ^ s * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1) * 3 ^ (4 * s + 1)) := by
          ring
      _ ≤ 2 * 2 ^ s * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T) :=
          Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 2 * (2 ^ s * (2 * 2 ^ (4 * s + 1) * 2 ^ s)) * T := by ring
      _ ≤ 3 ^ (4 * s + 1) * T := Nat.mul_le_mul_right _ hpow
      _ = T * 3 ^ (4 * s + 1) := Nat.mul_comm _ _
  rw [Nat.le_div_iff_mul_le hQ]
  calc ((k + 1) * (Nat.sqrt (M * T) + 1)
          + 2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) * 2 ^ s
      = 2 ^ s * ((k + 1) * (Nat.sqrt (M * T) + 1))
          + 2 ^ s * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) := by ring
    _ ≤ T := by omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1.H2 := by
  intro k M
  exact OMA.Fable.sqrt_tail_ineq k M
