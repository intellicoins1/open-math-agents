import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  by_cases hex : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i, hik, hdi⟩ := hex
    refine ⟨i, hik, Finset.sum_eq_single i (fun j hj hji => ?_)
      (fun hi => absurd (Finset.mem_range.mpr (by omega)) hi)⟩
    rw [Finset.mem_range] at hj
    apply padicValNat.eq_zero_of_not_dvd
    intro hdj
    rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
    · have h1 : p ∣ (n - j) - (n - i) := Nat.dvd_sub hdj hdi
      have h2 : (n - j) - (n - i) = i - j := by omega
      rw [h2] at h1
      have h3 := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 : p ∣ (n - i) - (n - j) := Nat.dvd_sub hdi hdj
      have h2 : (n - i) - (n - j) = j - i := by omega
      rw [h2] at h1
      have h3 := Nat.le_of_dvd (by omega) h1
      omega
  · refine ⟨0, Nat.zero_le k, ?_⟩
    have hz : ∑ j ∈ Finset.range (k + 1), padicValNat p (n - j) = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        rw [Finset.mem_range] at hj
        exact padicValNat.eq_zero_of_not_dvd (fun h => hex ⟨j, by omega, h⟩))
    rw [hz]
    exact (padicValNat.eq_zero_of_not_dvd (fun h => hex ⟨0, Nat.zero_le k, h⟩)).symm
