import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1.H1 := by
  intro S T hT
  classical
  rw [Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_le_sum (fun q _ => ?_)
  split_ifs with h
  · obtain ⟨r, hr, hd⟩ := h
    have h1 : 1 ≤ (q + 1).factorization r :=
      (hT r hr).factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
    exact h1.trans (Finset.single_le_sum (f := fun r => (q + 1).factorization r)
      (fun _ _ => Nat.zero_le _) hr)
  · exact Nat.zero_le _
