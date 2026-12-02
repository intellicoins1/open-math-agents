import OMAStatements.S_mo_334047

-- Problem: On the singular value distribution of Vandermonde matrix with nodes on the unit circle
-- Upstream: formal-conjectures statements/mo-334047.lean:0 (declaration OMA.S_mo_334047.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_334047.main := by
  intro K _ n
  constructor
  · intro x
    refine ⟨∑ j, x j, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct]
  · intro c
    refine ⟨Pi.single 0 c, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_pi_single']
