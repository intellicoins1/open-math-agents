import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3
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

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3.H1 := by
  classical
  refine ⟨?_, ?_⟩
  · intro m p hp hm
    refine Finset.card_le_card_of_injOn (fun s => s + 1) ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      have hc := OMA.Fable.carry_of_digit m p s hs.2
      have hlog : s + 1 ≤ Nat.log p (2 * m) := Nat.le_log_of_pow_le hp.one_lt
        (le_trans hc (Nat.mul_le_mul_left _ (Nat.mod_le m _)))
      exact ⟨⟨Nat.succ_le_succ (Nat.zero_le s), Nat.lt_succ_of_le hlog⟩, hc⟩
    · intro a _ b _ hab
      exact Nat.succ_injective hab
  · intro k Q r d M hQ hd hT
    obtain ⟨T, hTM, hTle⟩ := hT
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hTM
    have hTM' : M ≤ T := le_trans (le_max_left _ _) hTM
    have hQT : T ≤ Q * T := Nat.le_mul_of_pos_left T hQ
    refine ⟨Q * T + r, by omega, ?_⟩
    have h1 : Q * T + r ≤ (Q + r) * T := by
      calc Q * T + r ≤ Q * T + r * T := Nat.add_le_add_left (Nat.le_mul_of_pos_right r hT1) _
        _ = (Q + r) * T := (Nat.add_mul Q r T).symm
    refine le_trans (le_trans h1 (Nat.mul_le_mul_left (Q + r)
      (le_trans hTle (Nat.mul_le_mul_left d ?_)))) (le_of_eq (Nat.mul_assoc _ _ _).symm)
    refine Finset.card_le_card_of_injOn (fun t => Q * t + r) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ht.1 hQ) r, ht.2⟩
    · intro a _ b _ hab
      have h2 : Q * a + r = Q * b + r := hab
      exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel h2)
