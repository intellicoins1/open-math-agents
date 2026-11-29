import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3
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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  obtain ⟨i, hi, c, hc⟩ := OMA.Fable.prime_dvd_desc p m hp _ hd
  have h2 : 0 < m - i := by omega
  have h3 := Nat.le_of_dvd h2 ⟨c, hc⟩
  omega
