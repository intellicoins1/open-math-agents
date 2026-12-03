import OMAStatements.S_mo_180963

-- Problem: $x^2+1$ attaining almost prime values
-- Upstream: formal-conjectures statements/mo-180963.lean:0 (declaration OMA.S_mo_180963.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  constructor
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have : (2 * k) ^ 2 + 1 = 4 * (k * k) + 1 := by ring
    rw [this]
    omega
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have : (2 * k + 1) ^ 2 + 1 = 4 * (k * k + k) + 2 := by ring
    rw [this]
    omega

