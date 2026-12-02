import OMAStatements.S_mo_337425

-- Problem: Enhanced dissipation for Kolmogorov flow
-- Upstream: formal-conjectures statements/mo-337425.lean:0 (declaration OMA.S_mo_337425.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  have h1 : (∫ x in -Real.pi..Real.pi, ∫ _y in -Real.pi..Real.pi, Real.sin x ^ 2)
      = 2 * Real.pi ^ 2 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp
    ring
  refine ⟨h1, ?_⟩
  nlinarith [Real.pi_gt_three]
