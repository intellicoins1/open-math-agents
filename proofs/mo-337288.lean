import OMAStatements.S_mo_337288

open scoped ContDiff

-- Problem: A relaxed form of quantitative transversality
-- Upstream: formal-conjectures statements/mo-337288.lean:0 (declaration OMA.S_mo_337288.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_337288.main := by
  intro n hn f hf δ ε hδ hε
  set i0 : Fin n := ⟨0, hn⟩
  have hfC : ContDiffOn ℝ 1 f (Metric.ball 0 1) :=
    (hf.contDiffOn (n := 1) Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
  have hcont : ContinuousOn (fderiv ℝ f) (Metric.ball 0 1) :=
    hfC.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hsub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)).exists_bound_of_continuousOn
    (hcont.mono hsub)
  set K : ℝ := (|C| + ε + 1) / δ with hK
  set g : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun w => (δ : ℂ) * Complex.exp (((K * (w i0).re : ℝ) : ℂ) * Complex.I) with hg
  have hgC : ContDiff ℝ ∞ g := by
    have h0 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) => K * (w i0).re) :=
      contDiff_const.mul (Complex.reCLM.contDiff.comp
        ((EuclideanSpace.proj i0 : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
    exact contDiff_const.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h0).mul contDiff_const))
  refine ⟨g, hgC.contDiffOn, ?_, ?_⟩
  · intro z _
    simp only [g, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, mul_one, le_refl]
  · intro z hz _
    set e0 : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i0 (1 : ℂ)
    have hzb : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      hsub (Metric.ball_subset_closedBall hz)
    have hfd : DifferentiableAt ℝ f z :=
      (hfC.differentiableOn one_ne_zero z hzb).differentiableAt (Metric.isOpen_ball.mem_nhds hzb)
    have hgd : DifferentiableAt ℝ g z := hgC.differentiable (by simp) z
    -- derivative of g along e0
    have h1 : HasDerivAt (fun t : ℝ => g (z + t • e0)) (fderiv ℝ g z e0) 0 := by
      have hgd' : HasFDerivAt g (fderiv ℝ g z) (z + (id (0:ℝ)) • e0) := by
        simpa using hgd.hasFDerivAt
      have := hgd'.comp_hasDerivAt (x := (0:ℝ))
        (((hasDerivAt_id (0:ℝ)).smul_const e0).const_add z)
      simp only [id, one_smul] at this
      exact this
    have hfun : (fun t : ℝ => g (z + t • e0)) =
        fun t : ℝ => (δ : ℂ) * Complex.exp (((K * ((z i0).re + t) : ℝ) : ℂ) * Complex.I) := by
      funext t
      simp [g, e0]
    have h2 : HasDerivAt (fun t : ℝ => (δ : ℂ) * Complex.exp (((K * ((z i0).re + t) : ℝ) : ℂ) * Complex.I))
        ((δ : ℂ) * (Complex.exp (((K * ((z i0).re + 0) : ℝ) : ℂ) * Complex.I) * (((K * 1 : ℝ) : ℂ) * Complex.I))) 0 := by
      have a : HasDerivAt (fun t : ℝ => K * ((z i0).re + t)) (K * 1) 0 :=
        ((hasDerivAt_id (0:ℝ)).const_add ((z i0).re)).const_mul K
      exact ((a.ofReal_comp.mul_const Complex.I).cexp).const_mul (δ : ℂ)
    rw [hfun] at h1
    have heq := h1.unique h2
    have hng : ‖fderiv ℝ g z e0‖ = δ * K := by
      have hK0 : 0 < K := by rw [hK]; positivity
      rw [heq]
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos hδ, mul_one, one_mul, abs_of_pos hK0]
    have hnf : ‖fderiv ℝ f z e0‖ ≤ |C| := by
      calc ‖fderiv ℝ f z e0‖ ≤ ‖fderiv ℝ f z‖ * ‖e0‖ := (fderiv ℝ f z).le_opNorm e0
        _ = ‖fderiv ℝ f z‖ := by simp [e0]
        _ ≤ C := hC z (Metric.ball_subset_closedBall hz)
        _ ≤ |C| := le_abs_self C
    have hsum : fderiv ℝ (fun w => f w + g w) z e0 = fderiv ℝ f z e0 + fderiv ℝ g z e0 := by
      rw [show (fun w => f w + g w) = f + g from rfl, fderiv_add hfd hgd]; rfl
    have hδK : δ * K = |C| + ε + 1 := by
      rw [hK]; field_simp
    have hmain : ε < ‖fderiv ℝ (fun w => f w + g w) z e0‖ := by
      rw [hsum]
      have := norm_sub_norm_le (fderiv ℝ g z e0) (-(fderiv ℝ f z e0))
      rw [sub_neg_eq_add, norm_neg, add_comm] at this
      linarith
    unfold OMA.S_mo_337288.gradNorm
    try dsimp only
    apply lt_of_lt_of_le hmain
    apply Real.le_sqrt_of_sq_le
    have := Finset.single_le_sum (f := fun j : Fin n =>
        ‖fderiv ℝ (fun w => f w + g w) z (EuclideanSpace.single j (1:ℂ))‖ ^ 2 +
        ‖fderiv ℝ (fun w => f w + g w) z (Complex.I • EuclideanSpace.single j (1:ℂ))‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i0)
    try simp only at this
    nlinarith [sq_nonneg ‖fderiv ℝ (fun w => f w + g w) z (Complex.I • EuclideanSpace.single i0 (1:ℂ))‖]
