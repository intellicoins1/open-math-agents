import OMAStatements.S_mo_132093

-- Problem: Degree and Family of Scheme
-- Upstream: formal-conjectures statements/mo-132093.lean:0 (declaration OMA.S_mo_132093.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  refine ⟨fun x0 x1 y0 y1 => by ring, fun a b c d h => ?_⟩
  have ha := h 1 0 1 0
  have hb := h 1 0 0 1
  have hc := h 0 1 1 0
  have hd := h 0 1 0 1
  simp at ha hb hc hd
  exact ⟨ha, hb, hc, hd⟩
