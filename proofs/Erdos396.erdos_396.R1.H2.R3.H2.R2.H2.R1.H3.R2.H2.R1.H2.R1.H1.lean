import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Fable

theorem digit_of_pow_dvd (p n L r : ℕ) (hp : 2 ≤ p) (hL : p ^ L ∣ n + 1) (hr : r < L) :
    n / p ^ r % p = p - 1 := by
  obtain ⟨c, hc⟩ := (pow_dvd_pow p (show r + 1 ≤ L by omega)).trans hL
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := by
    rcases c with _ | c'
    · simp at hc
    · exact ⟨c', rfl⟩
  have hA : 0 < p ^ r := Nat.pow_pos (by omega)
  have hp1 : p - 1 + 1 = p := by omega
  have e1 : p ^ r * (p * c' + (p - 1)) + p ^ r = p ^ (r + 1) * (c' + 1) := by
    rw [pow_succ]
    calc p ^ r * (p * c' + (p - 1)) + p ^ r = p ^ r * (p * c' + (p - 1 + 1)) := by ring
      _ = p ^ r * (p * c' + p) := by rw [hp1]
      _ = p ^ r * p * (c' + 1) := by ring
  have hn : n = p ^ r * (p * c' + (p - 1)) + (p ^ r - 1) := by omega
  have hlt : p ^ r - 1 < p ^ r := by omega
  have hlt2 : p - 1 < p := by omega
  rw [hn, Nat.mul_add_div hA, Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hlt2]

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro n p L i hp hin hiL hL
  have hp2 := hp.two_le
  have hv : padicValNat p (n - i) < L := by
    by_contra hcon
    have h1 : p ^ L ∣ n - i := (pow_dvd_pow p (not_lt.mp hcon)).trans pow_padicValNat_dvd
    have h2 : p ^ L ∣ n + 1 - (n - i) := Nat.dvd_sub hL h1
    have h3 : n + 1 - (n - i) = i + 1 := by omega
    rw [h3] at h2
    have h4 := Nat.le_of_dvd (by omega) h2
    omega
  have hL1 : 1 ≤ L := by omega
  have hlog : L ≤ Nat.log p n + 1 := by
    have h1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hL
    have h2 : p ^ L = p ^ (L - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    have h3 : 2 * p ^ (L - 1) ≤ p ^ (L - 1) * p := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ hp2
    have h4 : p ^ (L - 1) ≤ n := by omega
    have h5 := Nat.le_log_of_pow_le hp.one_lt h4
    omega
  have hL' : padicValNat p (n - i) ≤ (Finset.Icc 1 L).card := by
    rw [Nat.card_Icc]
    omega
  refine le_trans hL' (Finset.card_le_card ?_)
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hj.1, by omega⟩, ?_⟩
  rw [OMA.Fable.digit_of_pow_dvd p n L (j - 1) hp2 hL (by omega)]
  omega
