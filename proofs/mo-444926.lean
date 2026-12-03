import OMAStatements.S_mo_444926

-- Problem: On Dirichlet eigenfunctions of a domain
-- Upstream: formal-conjectures statements/mo-444926.lean:0 (declaration OMA.S_mo_444926.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : (n : ℝ)^2 = (q : ℝ)^2 := by
    by_contra hne
    refine ha ⟨((p : ℚ)^2 - (m : ℚ)^2) / ((n : ℚ)^2 - (q : ℚ)^2), ?_⟩
    push_cast
    symm
    apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    linear_combination h
  rw [hnq] at h
  have hmp := add_right_cancel h
  have hm : (m : ℝ) = p := (sq_eq_sq₀ (by positivity) (by positivity)).1 hmp
  have hn : (n : ℝ) = q := (sq_eq_sq₀ (by positivity) (by positivity)).1 hnq
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hn⟩
