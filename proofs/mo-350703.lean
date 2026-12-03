import OMAStatements.S_mo_350703

-- Problem: Self diffeomorphism of $S^2\times S^2$
-- Upstream: formal-conjectures statements/mo-350703.lean:0 (declaration OMA.S_mo_350703.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
  have h4 : a * d + b * c = 1 := by linear_combination h3 - h1 - h2
  rcases mul_eq_zero.mp h1 with ha | hc
  · subst ha
    have hbc : b * c = 1 := by linarith
    have hb : b ≠ 0 := by rintro rfl; simp at hbc
    have hd : d = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hb
      · exact h
    exact Or.inr ⟨rfl, hd, hbc⟩
  · subst hc
    have had : a * d = 1 := by linarith
    have hd : d ≠ 0 := by rintro rfl; simp at had
    have hb : b = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hd
    exact Or.inl ⟨hb, rfl, had⟩
