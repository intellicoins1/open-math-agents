import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2
import Mathlib

namespace OMA.Fable

theorem carry_term_low (p n i j : ℕ) (hp : 0 < p) (hip : i < p) (hin : i ≤ n) (hj : 1 ≤ j)
    (hd : p ^ j ∣ n - i) : (2 * n) / p ^ j - 2 * (n / p ^ j) = (2 * i) / p ^ j := by
  obtain ⟨q, hq⟩ := hd
  have hpos : 0 < p ^ j := pow_pos hp j
  have hple : p ≤ p ^ j := Nat.le_self_pow (by omega) p
  have hlt : i < p ^ j := by omega
  have hn : n = p ^ j * q + i := by omega
  have h1 : n / p ^ j = q := by
    rw [hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have h2 : (2 * n) / p ^ j = 2 * q + (2 * i) / p ^ j := by
    have e : 2 * n = p ^ j * (2 * q) + 2 * i := by
      rw [hn]
      ring
    rw [e, Nat.mul_add_div hpos]
  rw [h1, h2, Nat.add_sub_cancel_left]

theorem sum_split_low (p k n i : ℕ) (hp : p.Prime) (hkp : k < p) (hik : i ≤ k) (hkn : k < n)
    (hd : p ∣ n - i) :
    ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))
      = (2 * i) / p + ∑ j ∈ Finset.Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n)),
          ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hni : n - i ≠ 0 := by omega
  have hv1 : 1 ≤ padicValNat p (n - i) := one_le_padicValNat_of_dvd hni hd
  have hpv : p ^ padicValNat p (n - i) ∣ n - i := pow_padicValNat_dvd
  have hvL : padicValNat p (n - i) ≤ Nat.log p (2 * n) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have hle := Nat.le_of_dvd (by omega) hpv
    omega
  have e1 : Finset.Icc 1 (Nat.log p (2 * n)) = Finset.Ioc 0 (Nat.log p (2 * n)) := by
    ext j
    rw [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have e2 : Finset.Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n))
      = Finset.Ioc (padicValNat p (n - i)) (Nat.log p (2 * n)) := by
    ext j
    rw [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [e1, e2, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hvL]
  congr 1
  rw [Finset.sum_eq_single 1]
  · rw [carry_term_low p n i 1 hp.pos (by omega) (by omega) (le_refl 1)
      (by rw [pow_one]; exact hd), pow_one]
  · intro j hj hj1
    rw [Finset.mem_Ioc] at hj
    have hdj : p ^ j ∣ n - i := dvd_trans (pow_dvd_pow p hj.2) hpv
    rw [carry_term_low p n i j hp.pos (by omega) (by omega) (by omega) hdj]
    apply Nat.div_eq_of_lt
    have h2 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
    have h3 : 2 * p ≤ p ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right p hp.two_le
    omega
  · intro h
    exact absurd (Finset.mem_Ioc.mpr ⟨Nat.one_pos, hv1⟩) h

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2.H1 := by
  intro p k n i hp hkp hik hkn hd
  exact OMA.Fable.sum_split_low p k n i hp hkp hik hkn hd
