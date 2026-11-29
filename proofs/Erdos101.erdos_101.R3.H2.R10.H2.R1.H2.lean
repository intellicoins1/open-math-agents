import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem prune_min {P E : Type} [DecidableEq P] (V : Finset P) (F : Finset E)
    (row : E → Finset P) (n k : ℕ) (hV : V.card ≤ n) (hF : n ^ 2 ≤ k * F.card)
    (hrow : ∀ e ∈ F, row e ⊆ V) :
    ∃ V' ⊆ V, ∃ F' ⊆ F, (∀ e ∈ F', row e ⊆ V') ∧ n ^ 2 ≤ 2 * k * F'.card ∧
      ∀ p ∈ V', n ≤ 2 * k * (F'.filter (fun e => p ∈ row e)).card := by
  classical
  have hne : (V.powerset.filter (fun W => 2 * k * F.card ≤
      2 * k * (F.filter (fun e => row e ⊆ W)).card + n * (V.card - W.card))).Nonempty := by
    refine ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩⟩
    rw [Finset.filter_true_of_mem hrow]
    exact Nat.le_add_right _ _
  obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hW
  obtain ⟨hWV, hinv⟩ := hW
  refine ⟨W, hWV, F.filter (fun e => row e ⊆ W), Finset.filter_subset _ _,
    fun e he => (Finset.mem_filter.mp he).2, ?_, ?_⟩
  · have h1 : n * (V.card - W.card) ≤ n * n := Nat.mul_le_mul_left n (by omega)
    nlinarith [hinv, hF, h1]
  · intro p hp
    by_contra hlt
    have hlt' : 2 * k * ((F.filter (fun e => row e ⊆ W)).filter (fun e => p ∈ row e)).card < n :=
      not_le.mp hlt
    have hsplit : (F.filter (fun e => row e ⊆ W)).card =
        (F.filter (fun e => row e ⊆ W.erase p)).card +
          ((F.filter (fun e => row e ⊆ W)).filter (fun e => p ∈ row e)).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := F.filter (fun e => row e ⊆ W)) (fun e => p ∈ row e)
      have h2 : (F.filter (fun e => row e ⊆ W)).filter (fun e => ¬ p ∈ row e) =
          F.filter (fun e => row e ⊆ W.erase p) := by
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨heF, hsub⟩, hpe⟩
          exact ⟨heF, fun x hx => Finset.mem_erase.mpr ⟨fun h => hpe (h ▸ hx), hsub hx⟩⟩
        · rintro ⟨heF, hsub⟩
          exact ⟨⟨heF, fun x hx => Finset.mem_of_mem_erase (hsub hx)⟩,
            fun hpe => (Finset.mem_erase.mp (hsub hpe)).1 rfl⟩
      rw [h2] at h
      omega
    have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨p, hp⟩
    have hWle : W.card ≤ V.card := Finset.card_le_card hWV
    have hgood : W.erase p ∈ V.powerset.filter (fun W => 2 * k * F.card ≤
        2 * k * (F.filter (fun e => row e ⊆ W)).card + n * (V.card - W.card)) := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hWV), ?_⟩
      have h2 : n * (V.card - (W.erase p).card) = n * (V.card - W.card) + n := by
        have h3 : V.card - (W.erase p).card = (V.card - W.card) + 1 := by
          rw [Finset.card_erase_of_mem hp]
          omega
        rw [h3, Nat.mul_succ]
      rw [h2]
      rw [hsplit, Nat.mul_add] at hinv
      omega
    have hm := hmin _ hgood
    rw [Finset.card_erase_of_mem hp] at hm
    omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1.H2 := by
  intro P E _ V F row n k _ hV hF hrow
  exact OMA.Fable.prune_min V F row n k hV hF hrow
