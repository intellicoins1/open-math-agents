import OMAStatements.S_mo_239833

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [mul_add, div_mul_cancel₀ _ hq', add_right_comm _ (a : ℝ) b]
  exact Int.fract_add_intCast _ _
