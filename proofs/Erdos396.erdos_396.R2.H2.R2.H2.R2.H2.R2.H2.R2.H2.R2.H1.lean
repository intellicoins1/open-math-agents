import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2
import Mathlib

namespace OMA.Fable

theorem prime_dvd_desc (p n : ℕ) (hp : p.Prime) :
    ∀ m, p ∣ n.descFactorial m → ∃ i < m, p ∣ n - i := by
  intro m
  induction m with
  | zero =>
    intro h
    rw [Nat.descFactorial_zero] at h
    exact absurd h hp.not_dvd_one
  | succ m ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨m, Nat.lt_succ_self m, h1⟩
    · obtain ⟨i, hi, hd⟩ := ih h2
      exact ⟨i, Nat.lt_succ_of_lt hi, hd⟩

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.H1 := by
  intro n k p hp h
  obtain ⟨i, hi, hd⟩ := OMA.Fable.prime_dvd_desc p n hp (k + 1) h
  exact ⟨i, Nat.lt_succ_iff.mp hi, hd⟩
