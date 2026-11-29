import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem clean_lines (R L : Finset (ℝ × ℝ)) (q : ℝ × ℝ)
    (A C D : Finset (ℝ × ℝ))
    (hA : ∀ l ∈ A, l ∈ L ∧ q.2 = l.1 * q.1 + l.2)
    (hC : ∀ l ∈ L, q.2 = l.1 * q.1 + l.2 →
      (∀ r ∈ R, r.2 = l.1 * r.1 + l.2 → r = q) → l ∈ C)
    (hD : ∀ r ∈ R, r.1 ≠ q.1 → r ∈ D) : A.card ≤ C.card + D.card := by
  classical
  have hsub : A ⊆ C ∪ ((D.filter (fun r => r.1 ≠ q.1)).biUnion
      (fun r => A.filter (fun l => r.2 = l.1 * r.1 + l.2))) := by
    intro l hl
    obtain ⟨hlL, hlq⟩ := hA l hl
    by_cases hu : ∀ r ∈ R, r.2 = l.1 * r.1 + l.2 → r = q
    · exact Finset.mem_union_left _ (hC l hlL hlq hu)
    · rw [not_forall] at hu
      obtain ⟨r, hr⟩ := hu
      rw [Classical.not_imp] at hr
      obtain ⟨hrR, hr2⟩ := hr
      rw [Classical.not_imp] at hr2
      obtain ⟨hrl, hrq⟩ := hr2
      have hr1 : r.1 ≠ q.1 := by
        intro h1
        apply hrq
        refine Prod.ext h1 ?_
        rw [hrl, hlq, h1]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_filter.mpr ⟨hD r hrR hr1, hr1⟩, Finset.mem_filter.mpr ⟨hl, hrl⟩⟩)
  have hfib : ∀ r ∈ D.filter (fun r => r.1 ≠ q.1),
      (A.filter (fun l => r.2 = l.1 * r.1 + l.2)).card ≤ 1 := by
    intro r hr
    have hr1 : r.1 ≠ q.1 := (Finset.mem_filter.mp hr).2
    refine Finset.card_le_one.mpr (fun l hl l' hl' => ?_)
    have e1 := (Finset.mem_filter.mp hl).2
    have e2 := (hA l (Finset.mem_filter.mp hl).1).2
    have e1' := (Finset.mem_filter.mp hl').2
    have e2' := (hA l' (Finset.mem_filter.mp hl').1).2
    have hz : (l.1 - l'.1) * (r.1 - q.1) = 0 := by linear_combination e1' - e1 - e2' + e2
    have hs : l.1 = l'.1 := by
      rcases mul_eq_zero.mp hz with h | h
      · linarith
      · exact absurd (sub_eq_zero.mp h) hr1
    refine Prod.ext hs ?_
    rw [hs] at e2
    linarith
  calc A.card ≤ (C ∪ ((D.filter (fun r => r.1 ≠ q.1)).biUnion
        (fun r => A.filter (fun l => r.2 = l.1 * r.1 + l.2)))).card := Finset.card_le_card hsub
    _ ≤ C.card + ((D.filter (fun r => r.1 ≠ q.1)).biUnion
        (fun r => A.filter (fun l => r.2 = l.1 * r.1 + l.2))).card := Finset.card_union_le _ _
    _ ≤ C.card + ∑ r ∈ D.filter (fun r => r.1 ≠ q.1),
        (A.filter (fun l => r.2 = l.1 * r.1 + l.2)).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ C.card + ∑ _r ∈ D.filter (fun r => r.1 ≠ q.1), 1 :=
      Nat.add_le_add_left (Finset.sum_le_sum hfib) _
    _ ≤ C.card + D.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset _ _)) _

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1.H1 := by
  intro R L q hq onLine clean
  classical
  refine OMA.Fable.clean_lines R L q _ _ _ ?_ ?_ ?_
  · intro l hl
    exact Finset.mem_filter.mp hl
  · intro l hlL hlq hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hlL, ?_⟩, hlq⟩
    exact Finset.card_eq_one.mpr ⟨q, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨hq, hlq⟩,
        fun r hr => hu r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2⟩⟩
  · intro r hr h1
    exact Finset.mem_filter.mpr ⟨hr, h1⟩
