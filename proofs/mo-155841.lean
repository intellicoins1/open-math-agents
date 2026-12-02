import OMAStatements.S_mo_155841

open Complex

private lemma wilson_sine_zero (p : ℕ) (hp : Nat.Prime p) :
    sin ((Real.pi : ℂ) * (Gamma (p : ℂ) + 1) / (p : ℂ)) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      ZMod.wilsons_lemma, neg_add_cancel]
  obtain ⟨k, hk⟩ := hdiv
  have hΓ : Gamma (p : ℂ) = ((p - 1).factorial : ℂ) := by
    have h := Gamma_nat_eq_factorial (p - 1)
    rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Nat.sub_add_cancel hp.one_lt.le] at h
    exact h
  have hcast : ((p - 1).factorial : ℂ) + 1 = (p : ℂ) * k := by exact_mod_cast hk
  have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hΓ, hcast, show (Real.pi : ℂ) * ((p : ℂ) * k) / p = k * (Real.pi : ℂ) by
    apply (div_eq_iff hp₀).2
    ring]
  exact sin_nat_mul_pi k

private lemma analyticAt_gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Gamma z := by
  apply DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re})
  · intro w hw
    change 0 < w.re at hw
    refine (differentiableAt_Gamma w (fun m hm => ?_)).differentiableWithinAt
    have hr : w.re = -(m : ℝ) := by
      simpa only [neg_re, natCast_re] using congrArg re hm
    exact (not_le_of_gt hw) (hr.le.trans (neg_nonpos.mpr (Nat.cast_nonneg m)))
  · exact (isOpen_lt continuous_const continuous_re).mem_nhds hz

private lemma deriv_im_eq_zero {g : ℂ → ℂ} {x : ℝ} {b : ℂ} (hg : HasDerivAt g b (x : ℂ))
    (hr : ∀ t : ℝ, (g t).im = 0) : b.im = 0 := by
  have h : HasDerivAt (fun t : ℝ => (g t).im) b.im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x hg.comp_ofReal
  have heq : (fun t : ℝ => (g t).im) = fun _ => (0 : ℝ) := funext hr
  rw [heq] at h
  exact h.unique (hasDerivAt_const x (0 : ℝ))

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  intro p hp
  let f (z : ℂ) := sin ((Real.pi : ℂ) * z)
  let g (z : ℂ) := sin ((Real.pi : ℂ) * (Gamma z + 1) / z)
  change analyticOrderAt (fun z => f z ^ 2 + g z ^ 2) (p : ℂ) = 2
  have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_re : 0 < (p : ℂ).re := by simpa using (Nat.cast_pos.mpr hp.pos : 0 < (p : ℝ))
  have hΓ : AnalyticAt ℂ Gamma (p : ℂ) := analyticAt_gamma_of_re_pos hp_re
  have hf : AnalyticAt ℂ f (p : ℂ) := by unfold f; fun_prop
  have hg : AnalyticAt ℂ g (p : ℂ) :=
    analyticAt_sin.comp ((analyticAt_const.mul (hΓ.add analyticAt_const)).div analyticAt_id hp₀)
  have hf₀ : f (p : ℂ) = 0 := by simpa [f, mul_comm] using sin_nat_mul_pi p
  have hg₀ : g (p : ℂ) = 0 := wilson_sine_zero p hp
  let a : ℝ := Real.cos (Real.pi * (p : ℝ)) * Real.pi
  have ha : a ≠ 0 := by
    unfold a
    rw [mul_comm Real.pi (p : ℝ), Real.cos_nat_mul_pi]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) Real.pi_ne_zero
  have hdf : HasDerivAt f (a : ℂ) (p : ℂ) := by
    simpa only [a, ofReal_mul, ofReal_cos, ofReal_natCast] using
      (hasDerivAt_const_mul (x := (p : ℂ)) (Real.pi : ℂ)).csin
  let b := deriv g (p : ℂ)
  have hdg : HasDerivAt g b (p : ℂ) := hg.differentiableAt.hasDerivAt
  have hb : b.im = 0 := by
    apply deriv_im_eq_zero (x := (p : ℝ)) (by simpa only [ofReal_natCast] using hdg)
    intro t
    simp only [g, Gamma_ofReal, ← ofReal_one, ← ofReal_add, ← ofReal_mul, ← ofReal_div,
      ← ofReal_sin, ofReal_im]
  -- Both factors have the same nonzero real part of their derivative.
  have hab : (I * b).re = 0 := by simp [mul_re, hb]
  have hplus : AnalyticAt ℂ (fun z => f z + I * g z) (p : ℂ) :=
    hf.add (analyticAt_const.mul hg)
  have hminus : AnalyticAt ℂ (fun z => f z - I * g z) (p : ℂ) :=
    hf.sub (analyticAt_const.mul hg)
  have hdplus : HasDerivAt (fun z => f z + I * g z) ((a : ℂ) + I * b) (p : ℂ) :=
    hdf.add (hdg.const_mul I)
  have hdminus : HasDerivAt (fun z => f z - I * g z) ((a : ℂ) - I * b) (p : ℂ) :=
    hdf.sub (hdg.const_mul I)
  have hplus_order := hplus.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [hf₀, hg₀]) (by
      rw [hdplus.deriv]
      intro h
      exact ha (by simpa only [add_re, ofReal_re, hab, add_zero, zero_re] using congrArg re h))
  have hminus_order := hminus.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [hf₀, hg₀]) (by
      rw [hdminus.deriv]
      intro h
      exact ha (by simpa only [sub_re, ofReal_re, hab, sub_zero, zero_re] using congrArg re h))
  have hfactor : (fun z => f z ^ 2 + g z ^ 2) =
      (fun z => f z + I * g z) * (fun z => f z - I * g z) := by
    funext z
    calc
      f z ^ 2 + g z ^ 2 = f z ^ 2 - I ^ 2 * g z ^ 2 := by rw [I_sq]; ring
      _ = (f z + I * g z) * (f z - I * g z) := by ring
  rw [hfactor, analyticOrderAt_mul hplus hminus, hplus_order, hminus_order] <;> norm_num
