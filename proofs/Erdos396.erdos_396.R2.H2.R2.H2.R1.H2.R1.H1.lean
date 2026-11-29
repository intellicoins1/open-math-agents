import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Fable


end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n p i j hi hin h
  obtain ⟨c, hc⟩ := h
  have hp : 0 < p := by omega
  have hn : n = p * c + i := by omega
  have h0 : n % p = i := by
    rw [hn, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hi
  have h1 : n / p = c := by
    rw [hn, Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.add_zero]
  have h2 : (n - i) / p = c := by
    rw [hc, Nat.mul_div_cancel_left c hp]
  rw [pow_succ', Nat.mod_mul, h0, h1, h2, Nat.add_comm]
