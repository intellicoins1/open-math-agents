import OMAStatements.S_mo_111344

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by
  intro n A
  have hdet : Matrix.det (A.transpose * A) = (Matrix.det A) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact pow_ne_zero_iff (Nat.succ_ne_zero 1)
