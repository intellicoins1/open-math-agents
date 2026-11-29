import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2
import Mathlib

namespace OMA.Fable

theorem one_add_sum_le_prod (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have h1 := ih hs
    have h2 : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hs
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℚ) ≤ 1 + f a)
    nlinarith [mul_nonneg h0 h2]

theorem sum_le_of_prod (a : ℕ) (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ x ∈ S, 0 ≤ f x)
    (h : (1 + (1 : ℚ) / ((2 : ℚ) ^ a)) * ∏ x ∈ S, (1 + f x) ≤ 2) :
    ∑ x ∈ S, f x ≤ ((2 : ℚ) ^ a - 1) / ((2 : ℚ) ^ a + 1) := by
  have ht : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have h1 := one_add_sum_le_prod S f hf
  have h2 : (1 + (1 : ℚ) / (2 : ℚ) ^ a) * (1 + ∑ x ∈ S, f x) ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h
  have h3 : (1 + (1 : ℚ) / (2 : ℚ) ^ a) * (2 : ℚ) ^ a = (2 : ℚ) ^ a + 1 := by
    field_simp
  have h4 : ((2 : ℚ) ^ a + 1) * (1 + ∑ x ∈ S, f x) ≤ 2 * (2 : ℚ) ^ a := by
    have h5 := mul_le_mul_of_nonneg_right h2 ht.le
    have h6 : (1 + (1 : ℚ) / (2 : ℚ) ^ a) * (1 + ∑ x ∈ S, f x) * (2 : ℚ) ^ a =
        ((2 : ℚ) ^ a + 1) * (1 + ∑ x ∈ S, f x) := by
      rw [← h3]
      ring
    rw [h6] at h5
    exact h5
  rw [le_div_iff₀ (by positivity)]
  linarith

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2.H1 := by
  exact ⟨fun S f hf => OMA.Fable.one_add_sum_le_prod S f hf,
    fun a S f _ hf h => OMA.Fable.sum_le_of_prod a S f hf h⟩
