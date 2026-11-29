import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1
import Mathlib

namespace OMA.Fable

theorem prime_count_le (K : ℕ) [DecidablePred Nat.Prime] :
    ∃ L₀ : ℕ, ∀ N ≥ L₀, K * ((Finset.range N).filter Nat.Prime).card ≤ N := by
  have h := Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num)
  have hlog : ∀ᶠ x : ℝ in Filter.atTop, 2 * (K : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h.and hlog)
  refine ⟨⌈X⌉₊ + 1, fun N hN => ?_⟩
  have hNX : X ≤ (N : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at h2
    linarith
  obtain ⟨hpi, hl⟩ := hX (N : ℝ) hNX
  rw [Nat.floor_natCast] at hpi
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlogpos : 0 < Real.log (N : ℝ) := by linarith
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h2 := Real.log_two_lt_d9
    rw [h4]
    linarith
  have hcard : ((Finset.range N).filter Nat.Prime).card ≤ Nat.primeCounting N := by
    have h1 : ((Finset.range N).filter Nat.Prime).card = Nat.primeCounting' N := by
      rw [← Nat.primesBelow_card_eq_primeCounting']
      unfold Nat.primesBelow
      congr
    rw [h1]
    exact Nat.monotone_primeCounting' (Nat.le_succ N)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h7 : (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) := Nat.cast_nonneg _
  have h5 : (Nat.primeCounting N : ℝ) * Real.log N ≤ (Real.log 4 + 1 / 2) * N := by
    rw [← le_div_iff₀ hlogpos]
    exact hpi
  have h6 : (Nat.primeCounting N : ℝ) * Real.log N ≤ 2 * N := by nlinarith
  have hreal : (K : ℝ) * (Nat.primeCounting N : ℝ) ≤ (N : ℝ) := by nlinarith
  have hnat : K * Nat.primeCounting N ≤ N := by exact_mod_cast hreal
  exact le_trans (Nat.mul_le_mul_left _ hcard) hnat

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro A _
  exact OMA.Fable.prime_count_le A
