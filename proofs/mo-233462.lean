import OMAStatements.S_mo_233462

-- Earlier formal proof of the same target: MattGaiser, PR 108085.
-- Sebastian Goette suggested the change of variables to a fixed box.
-- uses note #820554
-- uses note #822545

open MeasureTheory Set Filter
open scoped Topology Pointwise

namespace Mo233462

open OMA.S_mo_233462

theorem measurable_kernel (H K : ℝ) : Measurable (kernel H K) := by
  unfold kernel
  fun_prop

theorem kernel_first_term_le {H K x y : ℝ} (hH : 0 < 2*H-1)
    (hK : K < 1) (hd : 2*H*K-2 ≤ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x*y)^(2*H-1) * (x^(2*H)+y^(2*H))^(K-2) ≤ x^(2*H*K-2) := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [Real.zero_rpow hH.ne', Real.rpow_nonneg]
  let m := max x y
  have hxm : x ≤ m := le_max_left _ _
  have hym : y ≤ m := le_max_right _ _
  have hm : 0 < m := hx'.trans_le hxm
  have hsum : m^(2*H) ≤ x^(2*H)+y^(2*H) := by
    rcases le_total x y with h | h
    · rw [show m = y from max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
    · rw [show m = x from max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)
  have hprod := Real.rpow_le_rpow (mul_nonneg hx hy)
    (mul_le_mul hxm hym hy hm.le) hH.le
  have hneg := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hm _)
    hsum (show K-2 ≤ 0 by linarith)
  calc
    _ ≤ (m*m)^(2*H-1) * (m^(2*H))^(K-2) :=
      mul_le_mul hprod hneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (mul_nonneg hm.le hm.le) _)
    _ = m^(2*H*K-2) := by
      rw [Real.mul_rpow hm.le hm.le, ← Real.rpow_add hm, ← Real.rpow_mul hm.le,
        ← Real.rpow_add hm]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hx' hxm hd

theorem kernel_scale {H K T : ℝ} (hT : 0 < T) (p : ℝ × ℝ)
    (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) :
    kernel H K (T • p) = T^(2*H*K-2) * kernel H K p := by
  have hprod : (T*p.1*(T*p.2))^(2*H-1) =
      T^(2*(2*H-1))*(p.1*p.2)^(2*H-1) := by
    rw [show T*p.1*(T*p.2) = (T*T)*(p.1*p.2) by ring,
      Real.mul_rpow (mul_nonneg hT.le hT.le) (mul_nonneg hx hy),
      Real.mul_rpow hT.le hT.le, ← Real.rpow_add hT,
      show (2*H-1)+(2*H-1) = 2*(2*H-1) by ring]
  have hsum : ((T*p.1)^(2*H)+(T*p.2)^(2*H))^(K-2) =
      T^((2*H)*(K-2))*(p.1^(2*H)+p.2^(2*H))^(K-2) := by
    rw [Real.mul_rpow hT.le hx, Real.mul_rpow hT.le hy, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg hT.le _)
        (add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)),
      ← Real.rpow_mul hT.le]
  have hdiag : |T*p.1-T*p.2|^(2*H*K-2) =
      T^(2*H*K-2)*|p.1-p.2|^(2*H*K-2) := by
    rw [← mul_sub, abs_mul, abs_of_pos hT, Real.mul_rpow hT.le (abs_nonneg _)]
  have hcombine : T^(2*(2*H-1))*T^((2*H)*(K-2)) = T^(2*H*K-2) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  simp only [kernel, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hprod, hsum, hdiag]
  trans |T^(2*H*K-2)*((p.1*p.2)^(2*H-1)*(p.1^(2*H)+p.2^(2*H))^(K-2) +
    (2*H*K-1)*|p.1-p.2|^(2*H*K-2))|
  · congr 1
    rw [← hcombine]
    ring
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hT.le _)]

theorem integrable_power_on_square {d T : ℝ} (hd : -1 < d) (hT : 0 < T) :
    IntegrableOn (fun p : ℝ × ℝ => p.1^d) (square T) (volume.prod volume) := by
  have hr : IntervalIntegrable (fun x : ℝ => x^d) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' hd
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hr
  rw [square, IntegrableOn, ← Measure.prod_restrict]
  exact Integrable.comp_fst hi _

theorem integrable_abs_power {d T : ℝ} (hd : -1 < d) (hT : 0 < T) :
    IntegrableOn (fun x : ℝ => |x|^d) (Icc (-T) T) := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hT.le)).mp ?_
  apply intervalIntegrable_of_even (by intro x; simp only [abs_neg])
  intro t ht
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
  have hpow : IntegrableOn (fun x : ℝ => x^d) (Icc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hd)
  refine hpow.congr_fun ?_ measurableSet_Icc
  intro x hx
  simp only [abs_of_nonneg hx.1]

theorem integrable_diagonal_on_square {d T : ℝ} (hd : -1 < d) (hT : 0 < T) :
    IntegrableOn (fun p : ℝ × ℝ => |p.1-p.2|^d) (square T) (volume.prod volume) := by
  let s := Icc (0 : ℝ) T ×ˢ Icc (-T) T
  have hs : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
  have hbox : IntegrableOn (fun p : ℝ × ℝ => |p.2|^d) s (volume.prod volume) := by
    change IntegrableOn _ (Icc (0 : ℝ) T ×ˢ Icc (-T) T) _
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.comp_snd (integrable_abs_power hd hT) _
  have hind := (integrable_indicator_iff hs).mpr hbox
  have hcomp := (measurePreserving_prod_sub_swap (volume : Measure ℝ) volume)
    |>.integrable_comp_of_integrable hind
  refine hcomp.integrableOn.congr_fun ?_ (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  have hp' : (p.2, p.1-p.2) ∈ s := by
    exact ⟨hp.2, ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩⟩
  simp only [Function.comp_apply, indicator_of_mem hp']

theorem square_measurable (T : ℝ) : MeasurableSet (square T) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem integrable_kernel_on_square {H K T : ℝ} (hH : 0 < 2*H-1)
    (hK : K < 1) (hHK : 1 < 2*H*K) (hd : 2*H*K-2 < 0) (hT : 0 < T) :
    IntegrableOn (kernel H K) (square T) := by
  have hr := integrable_power_on_square (d := 2*H*K-2) (by linarith) hT
  have hdia := integrable_diagonal_on_square (d := 2*H*K-2) (by linarith) hT
  rw [Measure.volume_eq_prod]
  refine Integrable.mono' (hr.add (hdia.const_mul (2*H*K-1)))
    (measurable_kernel H K).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (square_measurable T)] with p hp
  have hx : 0 ≤ p.1 := hp.1.1
  have hy : 0 ≤ p.2 := hp.2.1
  have hcoef : 0 ≤ 2*H*K-1 := by linarith
  have hsum : 0 ≤ (p.1*p.2)^(2*H-1) * (p.1^(2*H)+p.2^(2*H))^(K-2) +
      (2*H*K-1)*|p.1-p.2|^(2*H*K-2) := by positivity
  simp only [Real.norm_eq_abs, kernel, abs_of_nonneg hsum, Pi.add_apply]
  exact add_le_add (kernel_first_term_le hH hK hd.le hx hy) le_rfl

abbrev BoxPoint := (ℝ × ℝ) × (ℝ × ℝ)

theorem integrable_kernel_product {H K T : ℝ}
    (hk : IntegrableOn (kernel H K) (square T)) :
    IntegrableOn (fun z : BoxPoint => kernel H K z.1 * kernel H K z.2)
      (square T ×ˢ square T) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact Integrable.mul_prod hk hk

theorem integrable_weighted_kernel {H K θ T : ℝ} (hθ : 0 < θ)
    (hk : IntegrableOn (kernel H K) (square T)) :
    IntegrableOn (integrand H K θ) (square T ×ˢ square T) := by
  have hbound := (integrable_kernel_product hk).const_mul (Real.exp (2*θ*T))
  refine Integrable.mono' hbound ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold integrand
    exact (((Real.measurable_exp.comp (by fun_prop)).mul
      (Real.measurable_exp.comp (by fun_prop))).mul
      ((measurable_kernel H K).comp measurable_fst)).mul
      ((measurable_kernel H K).comp measurable_snd)
  filter_upwards [ae_restrict_mem ((square_measurable T).prod (square_measurable T))] with z hz
  have hk1 : 0 ≤ kernel H K z.1 := abs_nonneg _
  have hk2 : 0 ≤ kernel H K z.2 := abs_nonneg _
  have hf : 0 ≤ integrand H K θ z := by unfold integrand; positivity
  have ht1 : z.1.1 - z.2.1 ≤ T := by linarith [hz.1.1.2, hz.2.1.1]
  have ht2 : z.1.2 - z.2.2 ≤ T := by linarith [hz.1.2.2, hz.2.2.1]
  have he : θ*(z.1.1-z.2.1) + θ*(z.1.2-z.2.2) ≤ 2*θ*T := by
    linarith [mul_le_mul_of_nonneg_left ht1 hθ.le, mul_le_mul_of_nonneg_left ht2 hθ.le]
  rw [Real.norm_eq_abs, abs_of_nonneg hf]
  unfold integrand
  rw [← Real.exp_add, mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (mul_nonneg hk1 hk2)

noncomputable def shiftedExponent (z : BoxPoint) : ℝ :=
  z.1.1 + z.1.2 - z.2.1 - z.2.2 - 2

noncomputable def normalizedKernel (H K θ T : ℝ) (z : BoxPoint) : ℝ :=
  Real.exp (θ * shiftedExponent z * T) * (kernel H K z.1 * kernel H K z.2)

theorem shiftedExponent_nonpos {z : BoxPoint} (hz : z ∈ square 1 ×ˢ square 1) :
    shiftedExponent z ≤ 0 := by
  unfold shiftedExponent
  linarith [hz.1.1.2, hz.1.2.2, hz.2.1.1, hz.2.2.1]

theorem normalized_kernel_tendsto {H K θ : ℝ} (hθ : 0 < θ) (hH : 0 < 2*H-1)
    (hd : 2*H*K-2 < 0) {z : BoxPoint} (hz : z ∈ square 1 ×ˢ square 1) :
    Tendsto (fun T => normalizedKernel H K θ T z) atTop (𝓝 0) := by
  rcases lt_or_eq_of_le (shiftedExponent_nonpos hz) with hlt | heq
  · have hexp := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg hθ hlt))
    simpa only [normalizedKernel, Function.comp_apply, id_eq, zero_mul] using
      hexp.mul_const (kernel H K z.1 * kernel H K z.2)
  · unfold shiftedExponent at heq
    have hcorner : z.2 = (0, 0) := by
      apply Prod.ext
      · exact le_antisymm (by linarith [hz.1.1.2, hz.1.2.2, hz.2.2.1]) hz.2.1.1
      · exact le_antisymm (by linarith [hz.1.1.2, hz.1.2.2, hz.2.1.1]) hz.2.2.1
    have hzero : kernel H K (0, 0) = 0 := by
      simp [kernel, Real.zero_rpow hH.ne', Real.zero_rpow hd.ne]
    simpa only [normalizedKernel, hcorner, hzero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))

theorem normalized_integral_tendsto {H K θ : ℝ} (hθ : 0 < θ) (hH : 0 < 2*H-1)
    (hd : 2*H*K-2 < 0) (hk : IntegrableOn (kernel H K) (square 1)) :
    Tendsto (fun T => ∫ z in square 1 ×ˢ square 1, normalizedKernel H K θ T z)
      atTop (𝓝 0) := by
  have hs : MeasurableSet (square 1 ×ˢ square 1) :=
    (square_measurable 1).prod (square_measurable 1)
  have hf (T : ℝ) : Measurable (normalizedKernel H K θ T) := by
    unfold normalizedKernel
    exact (Real.measurable_exp.comp (by unfold shiftedExponent; fun_prop)).mul
      (((measurable_kernel H K).comp measurable_fst).mul
        ((measurable_kernel H K).comp measurable_snd))
  let μ : Measure BoxPoint := volume.restrict (square 1 ×ˢ square 1)
  have hdom : ∀ᶠ T in atTop, ∀ᵐ z ∂μ,
      ‖normalizedKernel H K θ T z‖ ≤ kernel H K z.1 * kernel H K z.2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    filter_upwards [ae_restrict_mem hs] with z hz
    have hp : 0 ≤ kernel H K z.1 * kernel H K z.2 :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have he : Real.exp (θ * shiftedExponent z * T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hθ.le (shiftedExponent_nonpos hz)) hT)
    simp only [normalizedKernel, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
    exact mul_le_of_le_one_left hp he
  have hlim : ∀ᵐ z ∂μ,
      Tendsto (fun T => normalizedKernel H K θ T z) atTop (𝓝 0) :=
    (ae_restrict_mem hs).mono (fun _ hz => normalized_kernel_tendsto hθ hH hd hz)
  simpa only [μ, integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (f := fun _ => (0 : ℝ))
    (fun z => kernel H K z.1 * kernel H K z.2)
    (Eventually.of_forall fun T => (hf T).aestronglyMeasurable)
    hdom (integrable_kernel_product hk) hlim

theorem scaled_box {T : ℝ} (hT : 0 < T) :
    T • (square 1 ×ˢ square 1) = square T ×ˢ square T := by
  simp only [square, Set.smul_set_prod, LinearOrderedField.smul_Icc hT, mul_zero, mul_one]

theorem integral_on_scaled_box (f : BoxPoint → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ z in square T ×ˢ square T, f z) =
      T^4 * (∫ z in square 1 ×ˢ square 1, f (T • z)) := by
  have hdim : Module.finrank ℝ BoxPoint = 4 := by
    norm_num [BoxPoint, Module.finrank_prod]
  have : Measure.IsAddHaarMeasure (volume : Measure BoxPoint) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (ℝ × ℝ)).prod volume)
    exact Measure.prod.instIsAddHaarMeasure _ _
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure BoxPoint)
    f (square 1 ×ˢ square 1) hT
  rw [scaled_box hT, hdim, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hT.ne'), one_mul]

theorem integralValue_normalized {H K θ σ C T : ℝ} (hT : 0 < T) :
    integralValue H K θ σ C T =
      (σ^4*C^2)/4 * (∫ z in square 1 ×ˢ square 1, normalizedKernel H K θ T z) := by
  have hpoint (z : BoxPoint) (hz : z ∈ square 1 ×ˢ square 1) :
      integrand H K θ (T • z) =
        (Real.exp (2*θ*T) * (T^(2*H*K-2) * T^(2*H*K-2))) *
          normalizedKernel H K θ T z := by
    have he : θ*(T*z.1.1-T*z.2.1) + θ*(T*z.1.2-T*z.2.2) =
        θ * shiftedExponent z * T + 2*θ*T := by unfold shiftedExponent; ring
    simp only [integrand, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      kernel_scale hT z.1 hz.1.1.1 hz.1.2.1, kernel_scale hT z.2 hz.2.1.1 hz.2.2.1]
    rw [← Real.exp_add, he, Real.exp_add, normalizedKernel]
    ring
  have hintegral :
      (∫ z in square 1 ×ˢ square 1, integrand H K θ (T • z)) =
        (Real.exp (2*θ*T) * (T^(2*H*K-2) * T^(2*H*K-2))) *
          (∫ z in square 1 ×ˢ square 1, normalizedKernel H K θ T z) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun ((square_measurable 1).prod (square_measurable 1)) hpoint
  have hp : T^4 * (T^(2*H*K-2) * T^(2*H*K-2)) = T^(4*H*K) := by
    rw [← Real.rpow_natCast T 4, ← Real.rpow_add hT, ← Real.rpow_add hT]
    congr 1
    push_cast
    ring
  have hc : T^4 * (Real.exp (2*θ*T) * (T^(2*H*K-2) * T^(2*H*K-2))) =
      T^(4*H*K) * Real.exp (2*θ*T) := by
    rw [← hp]
    ring
  change (σ^4*C^2)/(4*T^(4*H*K)*Real.exp (2*θ*T)) *
    (∫ z in square T ×ˢ square T, integrand H K θ z) = _
  rw [integral_on_scaled_box _ hT, hintegral, ← mul_assoc (T^4), hc]
  field_simp [(Real.rpow_pos_of_pos hT (4*H*K)).ne', (Real.exp_pos (2*θ*T)).ne']

end Mo233462

open OMA.S_mo_233462 Mo233462

theorem OMA.solution : type_of% @OMA.S_mo_233462.main := by
  intro H K θ σ C hH hH1 _hK hK1 hHK hθ
  have hmul : 2*H*K < 2*H := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hK1 (show 0 < 2*H by positivity)
  have hHexp : 0 < 2*H-1 := by linarith
  have hexp : 2*H*K-2 < 0 := by linarith
  have hk (T : ℝ) (hT : 0 < T) : IntegrableOn (kernel H K) (square T) :=
    integrable_kernel_on_square hHexp hK1 hHK hexp hT
  constructor
  · intro T hT
    simpa only [Measure.volume_eq_prod] using integrable_weighted_kernel hθ (hk T hT)
  · use 0
    have h := (normalized_integral_tendsto hθ hHexp hexp (hk 1 zero_lt_one)).const_mul
      (σ^4*C^2/4)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (integralValue_normalized hT).symm
