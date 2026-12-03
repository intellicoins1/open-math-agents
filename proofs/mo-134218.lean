import OMAStatements.S_mo_134218

lemma OMA.abs_le_exp_abs_mul (x : ℝ) : |(|x| : ℝ)| ≤ Real.exp |x| * |x| := by
  rw [abs_abs]
  exact le_mul_of_one_le_left (abs_nonneg x) (Real.one_le_exp (abs_nonneg x))

theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  exact ⟨OMA.abs_le_exp_abs_mul, continuous_abs, not_differentiableAt_abs_zero⟩
