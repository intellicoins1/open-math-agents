import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1.H1 := by
  intro n q hq
  have h0 := Nat.div_add_mod n q
  have h1 : q * (2 * (n / q)) = 2 * (q * (n / q)) := by ring
  have h : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by omega
  have h2 : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
    rw [h, Nat.mul_add_div hq]
  rw [h2]
  constructor
  · intro h3
    by_contra h4
    have h5 : (2 * (n % q)) / q = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · intro h3
    have h5 : 0 < (2 * (n % q)) / q := Nat.div_pos h3 hq
    omega
