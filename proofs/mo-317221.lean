import OMAStatements.S_mo_317221

-- Problem: Expectation of the exitpoint distance for the symmetric random walk
-- Upstream: formal-conjectures statements/mo-317221.lean:0 (declaration OMA.S_mo_317221.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  cases n with
  | zero => omega
  | succ k =>
    have hbefore := hprev k (Nat.lt_succ_self k)
    have hbounded := hstep k
    omega

