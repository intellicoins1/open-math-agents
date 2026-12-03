import OMAStatements.S_arxiv_2610_22550

-- Problem: Local Projected Controllability of Nonlocal Continuity Equations
-- Upstream: formal-conjectures statements/arxiv-2610.22550.lean:0 (declaration OMA.S_arxiv_2610_22550.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  have hm : OMA.S_arxiv_2610_22550.mean w
      (fun i => OMA.S_arxiv_2610_22550.mean w x + t * (x i - OMA.S_arxiv_2610_22550.mean w x))
      = OMA.S_arxiv_2610_22550.mean w x := by
    have hx : OMA.S_arxiv_2610_22550.mean w x = ∑ i, w i * x i := rfl
    generalize OMA.S_arxiv_2610_22550.mean w x = m at hx ⊢
    unfold OMA.S_arxiv_2610_22550.mean
    have hp : ∀ i, w i * (m + t * (x i - m)) = ((1 - t) * m) * w i + t * (w i * x i) := by
      intro i
      ring
    rw [Finset.sum_congr rfl (fun i _ => hp i), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hw, ← hx]
    ring
  unfold OMA.S_arxiv_2610_22550.variance
  rw [hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
