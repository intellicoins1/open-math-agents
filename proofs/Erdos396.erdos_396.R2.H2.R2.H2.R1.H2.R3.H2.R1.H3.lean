import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1.H3 := by
  intro n p j hp
  have hpos : 0 < p ^ j := pow_pos hp j
  have h1 : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [Nat.div_add_mod]
      _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
  have h2 : (2 * n) / p ^ j = 2 * (n / p ^ j) + 2 * (n % p ^ j) / p ^ j := by
    rw [h1, Nat.mul_add_div hpos]
  rw [h2]
  constructor
  · intro h
    have h3 := Nat.div_pos h hpos
    omega
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    rw [Nat.div_eq_of_lt hlt] at h
    omega
