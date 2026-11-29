import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1.H1 := by
  intro n k p hp hk
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i, hi, hd⟩
    exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hd⟩
  · rintro ⟨i, hi, hd⟩
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hd⟩
