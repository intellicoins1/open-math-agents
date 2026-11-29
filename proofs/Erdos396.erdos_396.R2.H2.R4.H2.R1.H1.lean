import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1
import Mathlib

namespace OMA.Fable

theorem carry_of_digit (n p r : ℕ) (h : p ≤ 2 * ((n / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ h
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem digit_of_carry (p q : ℕ) : ∀ j : ℕ, 1 ≤ j → p ^ j ≤ 2 * (q % p ^ j) →
    ∃ r : ℕ, p ≤ 2 * ((q / p ^ r) % p) := by
  intro j
  induction j with
  | zero =>
    intro h
    exact absurd h (by omega)
  | succ j ih =>
    intro _ h
    rw [Nat.mod_pow_succ, pow_succ] at h
    by_cases hd : p ≤ 2 * (q / p ^ j % p)
    · exact ⟨j, hd⟩
    · have hd' : 2 * (q / p ^ j % p) + 1 ≤ p := by omega
      have h1 : p ^ j * (2 * (q / p ^ j % p) + 1) ≤ p ^ j * p := Nat.mul_le_mul_left _ hd'
      have h2 : p ^ j * (2 * (q / p ^ j % p) + 1) =
          2 * (p ^ j * (q / p ^ j % p)) + p ^ j := by ring
      have h3 : 2 * (q % p ^ j + p ^ j * (q / p ^ j % p)) =
          2 * (q % p ^ j) + 2 * (p ^ j * (q / p ^ j % p)) := by ring
      have h4 : p ^ j ≤ 2 * (q % p ^ j) := by omega
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rw [pow_zero, Nat.mod_one] at h4
        exact absurd h4 (by omega)
      · exact ih hj h4

theorem odd_quot_of_digit (p q r d : ℕ) (hp : 2 ≤ p) (hr : r < p) (hd : d ∈ p.digits q)
    (hbig : p ≤ 2 * d) :
    ∃ j m : ℕ, 2 ≤ j ∧ (2 * m + 1) * p ^ j ≤ 2 * (p * q + r) ∧
      2 * (p * q + r) < (2 * m + 2) * p ^ j := by
  obtain ⟨s, hs, hsd⟩ := List.mem_iff_getElem.mp hd
  have hdig : d = q / p ^ s % p := by
    rw [← hsd, ← Nat.getD_digits q s hp, List.getD_eq_getElem _ _ hs]
  have hn : (p * q + r) / p ^ (s + 1) % p = d := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr,
      Nat.add_zero, hdig]
  have hc := carry_of_digit (p * q + r) p (s + 1) (by rw [hn]; exact hbig)
  have hq : 0 < p ^ (s + 1 + 1) := Nat.pow_pos (by omega)
  have hdm := Nat.div_add_mod (p * q + r) (p ^ (s + 1 + 1))
  have hlt := Nat.mod_lt (p * q + r) hq
  refine ⟨s + 1 + 1, (p * q + r) / p ^ (s + 1 + 1), by omega, ?_, ?_⟩
  · calc (2 * ((p * q + r) / p ^ (s + 1 + 1)) + 1) * p ^ (s + 1 + 1)
        = 2 * (p ^ (s + 1 + 1) * ((p * q + r) / p ^ (s + 1 + 1))) + p ^ (s + 1 + 1) := by ring
      _ ≤ 2 * (p ^ (s + 1 + 1) * ((p * q + r) / p ^ (s + 1 + 1))) +
          2 * ((p * q + r) % p ^ (s + 1 + 1)) := Nat.add_le_add_left hc _
      _ = 2 * (p ^ (s + 1 + 1) * ((p * q + r) / p ^ (s + 1 + 1)) +
          (p * q + r) % p ^ (s + 1 + 1)) := by ring
      _ = 2 * (p * q + r) := by rw [hdm]
  · calc 2 * (p * q + r)
        = 2 * (p ^ (s + 1 + 1) * ((p * q + r) / p ^ (s + 1 + 1)) +
          (p * q + r) % p ^ (s + 1 + 1)) := by rw [hdm]
      _ < 2 * (p ^ (s + 1 + 1) * ((p * q + r) / p ^ (s + 1 + 1)) + p ^ (s + 1 + 1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hlt _) (by norm_num)
      _ = (2 * ((p * q + r) / p ^ (s + 1 + 1)) + 2) * p ^ (s + 1 + 1) := by ring

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1.H1 := by
  intro p q r d hp hr hd hbig
  exact OMA.Fable.odd_quot_of_digit p q r d hp hr hd hbig
