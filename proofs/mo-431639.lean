import OMAStatements.S_mo_431639

-- Problem: Screened Poisson equation
-- Upstream: formal-conjectures statements/mo-431639.lean:0 (declaration OMA.S_mo_431639.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.mo431639_hd (a b lam : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t))
      ((a * lam) * Real.exp (lam*x) + (b * -lam) * Real.exp (-lam*x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => lam * t) lam x := by
    simpa using (hasDerivAt_id x).const_mul lam
  have h2 : HasDerivAt (fun t : ℝ => -lam * t) (-lam) x := by
    simpa using (hasDerivAt_id x).const_mul (-lam)
  have e1 := (h1.exp).const_mul a
  have e2 := (h2.exp).const_mul b
  exact (e1.add e2).congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have hd : deriv (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t)) =
      fun t => (a * lam) * Real.exp (lam*t) + (b * -lam) * Real.exp (-lam*t) := by
    funext t
    exact (OMA.mo431639_hd a b lam t).deriv
  rw [hd, (OMA.mo431639_hd (a * lam) (b * -lam) lam x).deriv]
  ring
