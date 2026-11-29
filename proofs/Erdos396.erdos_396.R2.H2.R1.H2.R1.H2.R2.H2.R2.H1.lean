import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

namespace OMA.Fable

theorem sub_mod_div (n p i : ℕ) (h : n % p = i) : (n - i) / p = n / p := by
  subst h
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    simp
  · have h0 := Nat.div_add_mod n p
    have h1 : n - n % p = p * (n / p) := by omega
    rw [h1, Nat.mul_div_cancel_left _ hp]

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n p i r h
  rw [OMA.Fable.sub_mod_div n p i h, pow_succ', Nat.div_div_eq_div_mul]
