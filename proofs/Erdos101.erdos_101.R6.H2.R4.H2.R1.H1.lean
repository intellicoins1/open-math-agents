import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4_H2_R1
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem pigeon4 {α : Type} (Q : Finset α) (c : α → ℕ) (N : ℕ) (hc : ∀ q ∈ Q, c q ≤ 4)
    (hN : N ≤ ∑ q ∈ Q, c q) :
    ∃ (k : ℕ) (Qk : Finset α), 1 ≤ k ∧ k ≤ 4 ∧ Qk ⊆ Q ∧ N ≤ 4 * (k * Qk.card) ∧
      ∀ q ∈ Qk, c q = k := by
  classical
  have hk : ∀ k : ℕ, ∑ q ∈ Q, (if c q = k then k else 0) =
      (Q.filter (fun q => c q = k)).card * k := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hsum : ∑ q ∈ Q, c q = ∑ q ∈ Q, ((if c q = 1 then 1 else 0) +
      (if c q = 2 then 2 else 0) + (if c q = 3 then 3 else 0) + (if c q = 4 then 4 else 0)) := by
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have h4 := hc q hq
    generalize c q = m at h4 ⊢
    interval_cases m <;> simp
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hk 1, hk 2,
    hk 3, hk 4] at hN
  by_contra hcon
  have h : ∀ k, 1 ≤ k → k ≤ 4 → 4 * (k * (Q.filter (fun q => c q = k)).card) < N := by
    intro k h1 h4
    by_contra hlt
    exact hcon ⟨k, Q.filter (fun q => c q = k), h1, h4, Finset.filter_subset _ _, not_lt.mp hlt,
      fun q hq => (Finset.mem_filter.mp hq).2⟩
  have a1 := h 1 (by norm_num) (by norm_num)
  have a2 := h 2 (by norm_num) (by norm_num)
  have a3 := h 3 (by norm_num) (by norm_num)
  have a4 := h 4 (by norm_num) (by norm_num)
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R1.H1 := by
  intro A Q B D _ hc hN
  exact OMA.Fable.pigeon4 Q _ (B.card * D) hc hN
