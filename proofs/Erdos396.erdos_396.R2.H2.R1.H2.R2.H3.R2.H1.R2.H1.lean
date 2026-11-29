import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2
import Mathlib

namespace OMA.Fable

theorem absorb_bound (K k L B₀ : ℕ) :
    ∃ B D : ℕ, 2 ≤ B ∧ k < B ∧ B₀ ≤ B ∧ 0 < D ∧ ∀ X C : ℕ, X ≤ (K + 1) * C →
      X + D * (L * ((k + 1) * (X / B))) ≤ D * C := by
  refine ⟨2 * (K + 1) * L * (k + 1) + B₀ + k + 2, 2 * (K + 1), by omega, by omega, by omega,
    by omega, fun X C hX => ?_⟩
  have h1 : 2 * (K + 1) * (L * ((k + 1) * (X / (2 * (K + 1) * L * (k + 1) + B₀ + k + 2)))) ≤ X := by
    calc 2 * (K + 1) * (L * ((k + 1) * (X / (2 * (K + 1) * L * (k + 1) + B₀ + k + 2))))
        = (2 * (K + 1) * L * (k + 1)) * (X / (2 * (K + 1) * L * (k + 1) + B₀ + k + 2)) := by ring
      _ ≤ (2 * (K + 1) * L * (k + 1) + B₀ + k + 2) *
            (X / (2 * (K + 1) * L * (k + 1) + B₀ + k + 2)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ X := Nat.mul_div_le X _
  have h2 : 2 * (K + 1) * C = 2 * ((K + 1) * C) := by ring
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2.H1 := by
  intro K k L B₀ hK _
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  exact OMA.Fable.absorb_bound K' k L B₀
