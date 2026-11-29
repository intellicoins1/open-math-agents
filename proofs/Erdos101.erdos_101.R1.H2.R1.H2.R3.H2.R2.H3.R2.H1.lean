import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R2
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem mem_line_swap {a z b : ℝ²} (hza : z ≠ a) (hzb : z ∈ line[ℝ, a, b]) :
    b ∈ line[ℝ, a, z] := by
  have hc : Collinear ℝ ({z, a, b} : Set ℝ²) := collinear_insert_of_mem_affineSpan_pair hzb
  exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm hza)

theorem pinned_pairs (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (z : ℝ²)
    (hz : z ∈ S) (X : Finset (ℝ² × ℝ²))
    (hX : ∀ p ∈ X, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ z ≠ p.1 ∧ z ≠ p.2 ∧
      z ∈ line[ℝ, p.1, p.2]) : X.card ≤ 2 * S.card := by
  classical
  have hfib : ∀ a ∈ X.image Prod.fst, (X.filter (fun p => p.1 = a)).card ≤ 2 := by
    intro a _
    by_contra hcon
    have h3 : 2 < (X.filter (fun p => p.1 = a)).card := by omega
    obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp h3
    rw [Finset.mem_filter] at hp1 hp2 hp3
    obtain ⟨hp1X, e1⟩ := hp1
    obtain ⟨hp2X, e2⟩ := hp2
    obtain ⟨hp3X, e3⟩ := hp3
    obtain ⟨haS, hb1S, hab1, hza1, hzb1, hl1⟩ := hX p1 hp1X
    obtain ⟨_, hb2S, hab2, _, hzb2, hl2⟩ := hX p2 hp2X
    obtain ⟨_, hb3S, hab3, _, hzb3, hl3⟩ := hX p3 hp3X
    rw [e1] at haS hab1 hza1 hl1
    rw [e2] at hab2 hl2
    rw [e3] at hab3 hl3
    have hb12 : p1.2 ≠ p2.2 := fun h => h12 (Prod.ext (e1.trans e2.symm) h)
    have hb13 : p1.2 ≠ p3.2 := fun h => h13 (Prod.ext (e1.trans e3.symm) h)
    have hb23 : p2.2 ≠ p3.2 := fun h => h23 (Prod.ext (e2.trans e3.symm) h)
    have hcol : Collinear ℝ ({p1.2, p2.2, p3.2, a, z} : Set ℝ²) :=
      collinear_insert_insert_insert_of_mem_affineSpan_pair (mem_line_swap hza1 hl1)
        (mem_line_swap hza1 hl2) (mem_line_swap hza1 hl3)
    have hsub : ({p1.2, p2.2, p3.2, a, z} : Set ℝ²) ⊆ (S : Set ℝ²) := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with h | h | h | h | h
      · rw [h]; exact hb1S
      · rw [h]; exact hb2S
      · rw [h]; exact hb3S
      · rw [h]; exact haS
      · rw [h]; exact hz
    have n3 : p3.2 ∉ ({a, z} : Set ℝ²) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨Ne.symm hab3, Ne.symm hzb3⟩
    have n2 : p2.2 ∉ ({p3.2, a, z} : Set ℝ²) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hb23, Ne.symm hab2, Ne.symm hzb2⟩
    have n1 : p1.2 ∉ ({p2.2, p3.2, a, z} : Set ℝ²) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hb12, hb13, Ne.symm hab1, Ne.symm hzb1⟩
    have hn : ({p1.2, p2.2, p3.2, a, z} : Set ℝ²).ncard = 5 := by
      rw [Set.ncard_insert_of_notMem n1, Set.ncard_insert_of_notMem n2,
        Set.ncard_insert_of_notMem n3, Set.ncard_pair (Ne.symm hza1)]
    exact hS _ hsub (Set.toFinite _) hn hcol
  calc X.card ≤ 2 * (X.image Prod.fst).card := Finset.card_le_mul_card_image X 2 hfib
    _ ≤ 2 * S.card := Nat.mul_le_mul_left 2 (Finset.card_le_card (by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        exact (hX p hp).1))

theorem pinned_pairs_fst (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (z : ℝ²)
    (hz : z ∈ S) (U : Finset ℝ²) (X : Finset (ℝ² × ℝ²))
    (hX : ∀ p ∈ X, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ z ≠ p.1 ∧ z ≠ p.2 ∧
      z ∈ line[ℝ, p.1, p.2])
    (hU : ∀ p ∈ X, p.1 ∈ U) : X.card ≤ 2 * U.card := by
  classical
  have hfib : ∀ a ∈ X.image Prod.fst, (X.filter (fun p => p.1 = a)).card ≤ 2 := by
    intro a _
    by_contra hcon
    have h3 : 2 < (X.filter (fun p => p.1 = a)).card := by omega
    obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp h3
    rw [Finset.mem_filter] at hp1 hp2 hp3
    obtain ⟨hp1X, e1⟩ := hp1
    obtain ⟨hp2X, e2⟩ := hp2
    obtain ⟨hp3X, e3⟩ := hp3
    obtain ⟨haS, hb1S, hab1, hza1, hzb1, hl1⟩ := hX p1 hp1X
    obtain ⟨_, hb2S, hab2, _, hzb2, hl2⟩ := hX p2 hp2X
    obtain ⟨_, hb3S, hab3, _, hzb3, hl3⟩ := hX p3 hp3X
    rw [e1] at haS hab1 hza1 hl1
    rw [e2] at hab2 hl2
    rw [e3] at hab3 hl3
    have hb12 : p1.2 ≠ p2.2 := fun h => h12 (Prod.ext (e1.trans e2.symm) h)
    have hb13 : p1.2 ≠ p3.2 := fun h => h13 (Prod.ext (e1.trans e3.symm) h)
    have hb23 : p2.2 ≠ p3.2 := fun h => h23 (Prod.ext (e2.trans e3.symm) h)
    have hcol : Collinear ℝ ({p1.2, p2.2, p3.2, a, z} : Set ℝ²) :=
      collinear_insert_insert_insert_of_mem_affineSpan_pair (mem_line_swap hza1 hl1)
        (mem_line_swap hza1 hl2) (mem_line_swap hza1 hl3)
    have hsub : ({p1.2, p2.2, p3.2, a, z} : Set ℝ²) ⊆ (S : Set ℝ²) := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with h | h | h | h | h
      · rw [h]; exact hb1S
      · rw [h]; exact hb2S
      · rw [h]; exact hb3S
      · rw [h]; exact haS
      · rw [h]; exact hz
    have n3 : p3.2 ∉ ({a, z} : Set ℝ²) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨Ne.symm hab3, Ne.symm hzb3⟩
    have n2 : p2.2 ∉ ({p3.2, a, z} : Set ℝ²) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hb23, Ne.symm hab2, Ne.symm hzb2⟩
    have n1 : p1.2 ∉ ({p2.2, p3.2, a, z} : Set ℝ²) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hb12, hb13, Ne.symm hab1, Ne.symm hzb1⟩
    have hn : ({p1.2, p2.2, p3.2, a, z} : Set ℝ²).ncard = 5 := by
      rw [Set.ncard_insert_of_notMem n1, Set.ncard_insert_of_notMem n2,
        Set.ncard_insert_of_notMem n3, Set.ncard_pair (Ne.symm hza1)]
    exact hS _ hsub (Set.toFinite _) hn hcol
  calc X.card ≤ 2 * (X.image Prod.fst).card := Finset.card_le_mul_card_image X 2 hfib
    _ ≤ 2 * U.card := Nat.mul_le_mul_left 2 (Finset.card_le_card (by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        exact hU p hp))

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  intro T U V hU hV hdisj hT z hz
  classical
  refine OMA.Fable.pinned_pairs_fst T hT z hz U _ ?_ ?_
  · intro p hp
    obtain ⟨hmem, h1, h2, h3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpU, hpV⟩ := Finset.mem_product.mp hmem
    refine ⟨hU hpU, hV hpV, ?_, h1, h2, h3⟩
    intro h
    exact Finset.disjoint_left.mp hdisj hpU (by rw [h]; exact hpV)
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
