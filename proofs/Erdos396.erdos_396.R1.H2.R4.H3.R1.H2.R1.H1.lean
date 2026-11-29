import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1
import Mathlib

namespace OMA.Fable

theorem kummer_Ico (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p (n + n) < b) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  simp only [← two_mul]

theorem kummer_Icc (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [kummer_Ico p n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff, two_mul]

theorem neg_shift_val (m i p s : ℕ) (hp : p.Prime) (hi : 0 < i) (h2 : 2 * i ≤ p ^ s)
    (hd : p ^ (s + i.factorization p) ∣ m + i) :
    m.factorization p ≤ m.centralBinom.factorization p := by
  have hpv : p ^ i.factorization p ∣ i := Nat.ordProj_dvd i p
  have hvi : p ^ i.factorization p ≤ i := Nat.le_of_dvd hi hpv
  have hvs : i.factorization p < s := by
    by_contra hcon
    have h3 : p ^ s ≤ p ^ i.factorization p := Nat.pow_le_pow_right hp.pos (not_lt.mp hcon)
    omega
  have hmv : m.factorization p ≤ i.factorization p := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm]
      simp
    · by_contra hcon
      have h3 : p ^ (i.factorization p + 1) ∣ m :=
        (hp.pow_dvd_iff_le_factorization hm.ne').mpr (by omega)
      have h4 : p ^ (i.factorization p + 1) ∣ m + i := (pow_dvd_pow p (by omega)).trans hd
      have h5 : p ^ (i.factorization p + 1) ∣ m + i - m := Nat.dvd_sub h4 h3
      rw [Nat.add_sub_cancel_left] at h5
      have h6 := (hp.pow_dvd_iff_le_factorization hi.ne').mp h5
      omega
  have hcar : ∀ j ∈ Finset.Icc s (s + i.factorization p), p ^ j ≤ 2 * (m % p ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hsj : p ^ s ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
    obtain ⟨c, hc⟩ := (pow_dvd_pow p hj.2).trans hd
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := by
      rcases c with _ | c'
      · rw [Nat.mul_zero] at hc
        omega
      · exact ⟨c', rfl⟩
    have hm : m = p ^ j * c' + (p ^ j - i) := by
      rw [Nat.mul_succ] at hc
      omega
    have hmod : m % p ^ j = p ^ j - i := by
      rw [hm, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  have hsub : Finset.Icc s (s + i.factorization p) ⊆
      (Finset.Icc 1 (Nat.log p (2 * m))).filter (fun j => p ^ j ≤ 2 * (m % p ^ j)) := by
    intro j hj
    have hc := hcar j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, Nat.le_log_of_pow_le hp.one_lt
      (le_trans hc (Nat.mul_le_mul_left _ (Nat.mod_le m _)))⟩, hc⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, ← kummer_Icc p m hp] at hcard
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1.H1 := by
  intro m i p s hp hi h2 hd
  exact OMA.Fable.neg_shift_val m i p s hp hi h2 hd
