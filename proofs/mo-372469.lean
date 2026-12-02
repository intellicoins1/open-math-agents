import OMAStatements.S_mo_372469

-- Problem: Expectation of angle between two vectors in the image of a gaussian random matrix
-- Upstream: formal-conjectures statements/mo-372469.lean:0 (declaration OMA.S_mo_372469.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 : ⟪v, v⟫_ℝ / (‖v‖ * ‖v‖) = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, div_self (mul_ne_zero hn hn)]
  have h2 : ⟪v, -v⟫_ℝ / (‖v‖ * ‖-v‖) = -1 := by
    rw [inner_neg_right, norm_neg, real_inner_self_eq_norm_mul_norm, neg_div,
      div_self (mul_ne_zero hn hn)]
  refine ⟨?_, ?_⟩
  · rw [h1, Real.arccos_one]
  · rw [h2, Real.arccos_neg_one]
