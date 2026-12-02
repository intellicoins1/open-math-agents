import OMAStatements.S_mo_280607

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  -- At -1, the left side is 1 or 0, while the right side is -2.
  have he := congrArg (Polynomial.eval (-1 : ℚ)) h
  cases n <;> norm_num [zero_pow] at he
