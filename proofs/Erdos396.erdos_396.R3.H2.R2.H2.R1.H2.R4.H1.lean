import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4
import Mathlib

namespace OMA.Fable

theorem term_eq (q n : ℕ) (hq : 0 < q) :
    (2 * n) / q - 2 * (n / q) = (2 * (n % q)) / q := by
  have h0 := Nat.div_add_mod n q
  have h1 : q * (2 * (n / q)) = 2 * (q * (n / q)) := by ring
  have h : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by omega
  have h2 : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
    rw [h, Nat.mul_add_div hq]
  rw [h2, Nat.add_sub_cancel_left]

theorem sum_le (s : Finset ℕ) (p n : ℕ) (hp : 0 < p)
    [DecidablePred fun j => p ^ j ≤ 2 * (n % p ^ j)] :
    ∑ j ∈ s, ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      (s.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Finset.card_filter]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hq : 0 < p ^ j := Nat.pow_pos hp
  rw [term_eq (p ^ j) n hq]
  have hr : n % p ^ j < p ^ j := Nat.mod_lt n hq
  split_ifs with hle
  · have h3 : (2 * (n % p ^ j)) / p ^ j < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    omega
  · exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H1 := by
  intro n p hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hq : 0 < p ^ j := Nat.pow_pos hp.pos
  rw [OMA.Fable.term_eq (p ^ j) n hq]
  have hr : n % p ^ j < p ^ j := Nat.mod_lt n hq
  split_ifs with hle
  · have h3 : (2 * (n % p ^ j)) / p ^ j < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    have h4 : 1 ≤ (2 * (n % p ^ j)) / p ^ j := (Nat.one_le_div_iff hq).mpr hle
    omega
  · exact (Nat.div_eq_of_lt (by omega)).symm
