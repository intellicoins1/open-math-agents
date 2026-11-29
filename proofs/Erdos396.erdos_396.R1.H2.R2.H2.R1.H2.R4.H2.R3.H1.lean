import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3
import Mathlib

namespace OMA.Fable

theorem fact_choose_legendre (p n m : ℕ) (hp : p.Prime) (hm : m ≤ n) :
    (Nat.factorial m).factorization p + (Nat.choose n m).factorization p =
      ∑ j ∈ Finset.Icc 1 (Nat.log p n), (n / p ^ j - (n - m) / p ^ j) := by
  have hf : Fact p.Prime := ⟨hp⟩
  have h1 : (Nat.factorial n).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ j := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial (Nat.lt_succ_self _)
  have h2 : (Nat.factorial (n - m)).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), (n - m) / p ^ j := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le n m)))
  have h3 : (Nat.choose n m * Nat.factorial m * Nat.factorial (n - m)).factorization p =
      (Nat.factorial n).factorization p := by
    rw [Nat.choose_mul_factorial_mul_factorial hm]
  rw [Nat.factorization_mul (Nat.mul_ne_zero (Nat.choose_pos hm).ne' (Nat.factorial_ne_zero m))
    (Nat.factorial_ne_zero (n - m)),
    Nat.factorization_mul (Nat.choose_pos hm).ne' (Nat.factorial_ne_zero m)] at h3
  have h4 : (Nat.choose n m).factorization p + (Nat.factorial m).factorization p +
      (Nat.factorial (n - m)).factorization p = (Nat.factorial n).factorization p := h3
  have h5 : ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), (n / p ^ j - (n - m) / p ^ j) =
      ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ j -
        ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), (n - m) / p ^ j :=
    Finset.sum_tsub_distrib _ (fun j _ => Nat.div_le_div_right (Nat.sub_le n m))
  have h6 : Finset.Icc 1 (Nat.log p n) = Finset.Ico 1 (Nat.log p n + 1) := by
    ext j
    rw [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h6, h5, ← h1, ← h2]
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3.H1 := by
  intro p n m hp hm
  exact OMA.Fable.fact_choose_legendre p n m hp hm
