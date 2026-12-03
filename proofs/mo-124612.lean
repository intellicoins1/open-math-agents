import OMAStatements.S_mo_124612

-- Problem: Calculation of Lyapunov exponents for infinite systems of differential equations
-- Upstream: formal-conjectures statements/mo-124612.lean:0 (declaration OMA.S_mo_124612.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t _hb
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id t).const_mul (-b)).exp
    simp only [mul_one, id] at h
    convert h using 1
    ring
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp
