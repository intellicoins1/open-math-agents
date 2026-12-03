import OMAStatements.S_mo_128231

-- Problem: Is the connected sum of knots an isometry?
-- Upstream: formal-conjectures statements/mo-128231.lean:0 (declaration OMA.S_mo_128231.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c h1 h2 h3 x y hxy
  have := h3 (φ x) (φ y)
  rw [h2, h2, show I x + c - (I y + c) = I x - I y by ring, hxy] at this
  exact le_antisymm (h1 x y) this
