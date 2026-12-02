import OMAStatements.S_mo_371999

-- Problem: About solutions of Klein-Gordon equation
-- Upstream: formal-conjectures statements/mo-371999.lean:0 (declaration OMA.S_mo_371999.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have first : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) =
      fun t : ℝ => (-a) * Real.sin t + b * Real.cos t := by
    funext t
    simpa only [mul_neg, neg_mul] using
      (((Real.hasDerivAt_cos t).const_mul a).fun_add ((Real.hasDerivAt_sin t).const_mul b)).deriv
  refine ⟨?_, by simp, ?_⟩
  · intro t
    rw [first, (((Real.hasDerivAt_sin t).const_mul (-a)).fun_add
      ((Real.hasDerivAt_cos t).const_mul b)).deriv]
    ring
  · rw [first]
    simp
