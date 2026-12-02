import OMAStatements.S_mo_421637

-- uses note #590515

-- The base density has an integrable reciprocal near the origin and Gaussian tails.

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace OMA.Mo421637

noncomputable def weight (x : ℝ) : ℝ :=
  Real.sqrt (min 1 |x|) * Real.exp (-x ^ 2)

-- weight

lemma weight_continuous : Continuous weight := by
  unfold weight
  fun_prop

lemma weight_nonneg (x : ℝ) : 0 ≤ weight x := by
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

lemma weight_pos {x : ℝ} (hx : x ≠ 0) : 0 < weight x := by
  exact mul_pos (Real.sqrt_pos.2 (lt_min (by norm_num) (abs_pos.2 hx))) (Real.exp_pos _)

lemma weight_neg (x : ℝ) : weight (-x) = weight x := by
  simp [weight]

lemma weight_tail {x : ℝ} (hx : 1 ≤ x) : weight x = Real.exp (-x ^ 2) := by
  simp [weight, abs_of_nonneg (by linarith : 0 ≤ x), min_eq_left hx]

lemma weight_le_gaussian (x : ℝ) : weight x ≤ Real.exp (-x ^ 2) := by
  unfold weight
  have h : Real.sqrt (min 1 |x|) ≤ 1 := by
    calc
      Real.sqrt (min 1 |x|) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (min_le_left _ _)
      _ = 1 := Real.sqrt_one
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

lemma weight_le_one (x : ℝ) : weight x ≤ 1 :=
  (weight_le_gaussian x).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

lemma weight_four_le_sq (x : ℝ) : weight x ^ 4 ≤ x ^ 2 := by
  have hmin : 0 ≤ min 1 |x| := le_min zero_le_one (abs_nonneg _)
  have hw : weight x ≤ Real.sqrt (min 1 |x|) := by
    unfold weight
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))) (Real.sqrt_nonneg _)
  calc
    weight x ^ 4 ≤ Real.sqrt (min 1 |x|) ^ 4 := pow_le_pow_left₀ (weight_nonneg x) hw _
    _ = (min 1 |x|)^2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hmin]
    _ ≤ |x|^2 := pow_le_pow_left₀ hmin (min_le_right _ _) _
    _ = x^2 := sq_abs x

lemma weight_four_le_weight (x : ℝ) : weight x ^ 4 ≤ weight x := by
  calc
    weight x ^ 4 = weight x ^ 3 * weight x := by ring
    _ ≤ 1 * weight x := mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_left₀ (weight_nonneg x) (weight_le_one x) 3)
      (weight_nonneg x)
    _ = weight x := one_mul _

lemma gauss_moment : Integrable (fun x : ℝ => (1 + x^2) * Real.exp (-x^2)) := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-x^2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have h2 : Integrable (fun x : ℝ => x^2 * Real.exp (-x^2)) := by
    simpa only [neg_one_mul, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (-1 : ℝ) < 2)
  exact (h0.add h2).congr (ae_of_all _ fun x => by simp [add_mul])

lemma weight_moment : Integrable (fun x : ℝ => (1 + x^2) * weight x) := by
  have hw := weight_continuous
  apply gauss_moment.mono' (by fun_prop)
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (weight_nonneg x))]
    exact mul_le_mul_of_nonneg_left (weight_le_gaussian x) (by positivity)

lemma weight_integrable : Integrable weight := by
  apply weight_moment.mono' weight_continuous.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (weight_nonneg x)]
    nlinarith [mul_nonneg (sq_nonneg x) (weight_nonneg x)]

lemma weight_four_integrable : Integrable (fun x => weight x ^ 4) := by
  apply weight_integrable.mono' ((weight_continuous.pow _).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖weight x ^ 4‖ ≤ weight x
    rw [Real.norm_of_nonneg (pow_nonneg (weight_nonneg x) 4)]
    exact weight_four_le_weight x

-- path

lemma weighted_cauchy {μ : Measure ℝ} {w u : ℝ → ℝ}
    (hw : ∀ᵐ x ∂μ, 0 < w x) (hwM : Measurable w) (huM : Measurable u)
    (hwu : Integrable (fun x => u x ^ 2 * w x) μ)
    (hwi : Integrable (fun x => (w x)⁻¹) μ) :
    (∫ x, u x ∂μ)^2 ≤ (∫ x, u x ^ 2 * w x ∂μ) * ∫ x, (w x)⁻¹ ∂μ := by
  let f := fun x => |u x| * Real.sqrt (w x)
  let k := fun x => (Real.sqrt (w x))⁻¹
  have ef : (fun x => f x ^ 2) =ᵐ[μ] fun x => u x ^ 2 * w x := by
    filter_upwards [hw] with x hx
    simp [f, mul_pow, sq_abs, Real.sq_sqrt hx.le]
  have ek : (fun x => k x ^ 2) =ᵐ[μ] fun x => (w x)⁻¹ := by
    filter_upwards [hw] with x hx
    simp [k, inv_pow, Real.sq_sqrt hx.le]
  have efk : (fun x => f x * k x) =ᵐ[μ] fun x => ‖u x‖ := by
    filter_upwards [hw] with x hx
    simp [f, k, (Real.sqrt_pos.2 hx).ne', Real.norm_eq_abs]
  have hf : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq (by fun_prop)]
    exact hwu.congr ef.symm
  have hk : MemLp k (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq (by fun_prop)]
    exact hwi.congr ek.symm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ fun x => show 0 ≤ f x by dsimp [f]; positivity)
    (ae_of_all _ fun x => show 0 ≤ k x by dsimp [k]; positivity) hf hk
  simp only [Real.rpow_two, integral_congr_ae ef, integral_congr_ae ek,
    integral_congr_ae efk, ← Real.sqrt_eq_rpow] at h
  have hn := (norm_integral_le_integral_norm (f := u) (μ := μ)).trans h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rwa [mul_pow, Real.sq_sqrt (integral_nonneg_of_ae (hw.mono fun x hx => by positivity)),
    Real.sq_sqrt (integral_nonneg_of_ae (hw.mono fun x hx => by positivity)),
    Real.norm_eq_abs, sq_abs] at hsq

lemma weight_inv_bound {R x : ℝ} (hx : x ∈ Ioc 0 R) :
    (weight x)⁻¹ ≤ Real.exp (R^2) * (x ^ (-(1/2) : ℝ) + 1) := by
  have h0 : 0 < x := hx.1
  have hR : 0 ≤ R := h0.le.trans hx.2
  have he : Real.exp (x^2) ≤ Real.exp (R^2) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ h0.le hx.2 2)
  have hp : 0 ≤ x ^ (-(1/2) : ℝ) := Real.rpow_nonneg h0.le _
  rw [weight, mul_inv_rev, ← Real.exp_neg, neg_neg, abs_of_pos h0]
  refine mul_le_mul he ?_ (by positivity) (by positivity)
  by_cases h : x ≤ 1
  · rw [min_eq_right h, Real.sqrt_eq_rpow, Real.rpow_neg h0.le]
    linarith
  · rw [min_eq_left (le_of_not_ge h), Real.sqrt_one, inv_one]
    linarith

lemma reciprocal_interval {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x => (weight x)⁻¹) (Ioc 0 R) ∧
    (∫ x in Ioc 0 R, (weight x)⁻¹) ≤ 3 * Real.exp (2 * R^2) := by
  have hrpow := intervalIntegral.intervalIntegrable_rpow'
    (a := 0) (b := R) (by norm_num : (-1 : ℝ) < -(1/2))
  have hv : IntegrableOn (fun x : ℝ => x ^ (-(1/2) : ℝ) + 1) (Ioc 0 R) :=
    (hrpow.add intervalIntegrable_const).1
  have hw : IntegrableOn (fun x => (weight x)⁻¹) (Ioc 0 R) := by
    have hm := weight_continuous.measurable
    apply (hv.const_mul (Real.exp (R^2))).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (weight_nonneg x))]
    exact weight_inv_bound hx
  refine ⟨hw, (setIntegral_mono_on hw (hv.const_mul _) measurableSet_Ioc
    (fun x hx => weight_inv_bound hx)).trans ?_⟩
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_add hrpow intervalIntegrable_const,
    integral_rpow (Or.inl (by norm_num)), intervalIntegral.integral_const]
  simp only [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0),
    sub_zero, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt R ≤ 1 + R^2 := by
    by_cases h : R ≤ 1
    · have := Real.sqrt_le_sqrt h
      rw [Real.sqrt_one] at this
      linarith [sq_nonneg R]
    · have h1 : 1 ≤ R := le_of_not_ge h
      have h2 : Real.sqrt R ≤ R := by
        calc
          Real.sqrt R ≤ Real.sqrt (R^2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = R := Real.sqrt_sq hR
      nlinarith [mul_nonneg hR (sub_nonneg.2 h1)]
  have hr : R ≤ 1 + R^2 := by nlinarith [sq_nonneg (R - 1)]
  have he := Real.add_one_le_exp (R^2)
  rw [show 2 * R^2 = R^2 + R^2 by ring, Real.exp_add]
  calc
    Real.exp (R^2) * (Real.sqrt R / (1 / 2) + R) ≤
        Real.exp (R^2) * (3 * Real.exp (R^2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith
    _ = _ := by ring

lemma path_bound_pos {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hi : Integrable (fun x => deriv g x ^ 2 * weight x)) {R : ℝ} (hR : 0 ≤ R) :
    (g R - g 0)^2 ≤ 3 * Real.exp (2 * R^2) * ∫ x, deriv g x ^ 2 * weight x := by
  have hr := reciprocal_interval hR
  have fpos : ∀ᵐ x ∂volume.restrict (Ioc 0 R), 0 < weight x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact weight_pos (ne_of_gt hx.1)
  have hd : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hftc : (∫ x in Ioc 0 R, deriv g x) = g R - g 0 := by
    rw [← intervalIntegral.integral_of_le hR]
    apply intervalIntegral.integral_deriv_eq_sub
    · exact fun x _ => hg.differentiable (by norm_num) x
    · exact hd.intervalIntegrable 0 R
  have hcs := weighted_cauchy fpos weight_continuous.measurable hd.measurable
    hi.integrableOn hr.1
  rw [hftc] at hcs
  have hA : (∫ x in Ioc 0 R, deriv g x ^ 2 * weight x) ≤
      ∫ x, deriv g x ^ 2 * weight x :=
    setIntegral_le_integral hi (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (weight_nonneg x))
  have hB : 0 ≤ ∫ x in Ioc 0 R, (weight x)⁻¹ :=
    integral_nonneg (fun x => inv_nonneg.mpr (weight_nonneg x))
  refine hcs.trans (le_trans (mul_le_mul hA hr.2 hB ?_) (mul_comm _ _).le)
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (weight_nonneg x)

-- hardy

lemma integrable_weighted_bounded {F W : ℝ → ℝ} (hF : AEStronglyMeasurable F volume)
    (hW : Integrable W) (hW0 : ∀ x, 0 ≤ W x) {C : ℝ} (h : ∀ x, ‖F x‖ ≤ C) :
    Integrable (fun x => F x * W x) := by
  refine (hW.const_mul C).mono' (hF.mul hW.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hW0 x)]
  exact mul_le_mul_of_nonneg_right (h x) (hW0 x)

lemma energy_integrable {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Integrable (fun x => deriv g x ^ 2 * weight x) := by
  have hd := hg.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous hd
  refine integrable_weighted_bounded (hd.pow 2).aestronglyMeasurable weight_integrable
    weight_nonneg (C := C^2) (fun x => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2

lemma anchor_integrable {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => ((1 + x^2) * (g x - g 0)^2) * weight x) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  have hf : Continuous (fun x => (g x - g 0)^2) := by fun_prop
  have h := integrable_weighted_bounded hf.aestronglyMeasurable
    weight_moment (fun x => mul_nonneg (by positivity) (weight_nonneg x))
    (C := (C + ‖g 0‖)^2) (fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le (g x) (g 0)).trans (add_le_add (hC x) le_rfl)) 2)
  exact h.congr (ae_of_all _ fun x => by dsimp; ring)

lemma gaussian_tail_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    (∫ x in Ioi 1, x^2 * (g x - g 0)^2 * weight x) ≤
      2 * (g 1 - g 0)^2 + 4 * ∫ x, (deriv g x)^2 * weight x := by
  let F := fun x : ℝ => x * Real.exp (-x^2) * (g x - g 0)^2
  let B := fun x : ℝ => x^2 * (g x - g 0)^2 * weight x
  let D := fun x : ℝ => (deriv g x)^2 * weight x
  have hb : Integrable B := by
    have hg' := hg.continuous
    have hw := weight_continuous
    apply (anchor_integrable hg.continuous hc).mono' (by dsimp [B]; fun_prop)
    exact ae_of_all _ fun x => by
      rw [show B x = x^2 * (g x - g 0)^2 * weight x by rfl, Real.norm_of_nonneg (by
        exact mul_nonneg (by positivity) (weight_nonneg x))]
      rw [add_mul, one_mul, add_mul]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (weight_nonneg x))
  have hd : Integrable D := energy_integrable hg hc
  let G := fun x : ℝ => (1 - 2*x^2) * Real.exp (-x^2) * (g x - g 0)^2 +
    2*x * Real.exp (-x^2) * (g x - g 0) * deriv g x
  have hG (x : ℝ) : HasDerivAt F (G x) x := by
    have h₁ : HasDerivAt (fun t : ℝ => Real.exp (-t^2))
        (Real.exp (-x^2) * -(2*x)) x := by
      convert (((hasDerivAt_id x).pow 2).neg.exp) using 1 <;>
        simp [Pi.neg_apply, Pi.pow_apply, id]
    have h₂ := (((hg.differentiable (by norm_num) x).hasDerivAt).sub_const (g 0)).pow 2
    have h := ((hasDerivAt_id x).mul h₁).mul h₂
    change HasDerivAt F _ x at h
    convert h using 1
    simp [G, id, Pi.mul_apply, Pi.pow_apply]
    ring
  have hle (x : ℝ) (hx : 1 ≤ x) : G x + (1/2) * B x ≤ 2 * D x := by
    have hx2 : 1 ≤ x^2 := by nlinarith
    have h : (1 - 2*x^2) * (g x - g 0)^2 + 2*x*(g x - g 0)*deriv g x
        + (1/2)*x^2*(g x - g 0)^2 ≤ 2*(deriv g x)^2 := by
      nlinarith [sq_nonneg (x*(g x - g 0) - 2*deriv g x),
        mul_nonneg (sub_nonneg.2 hx2) (sq_nonneg (g x - g 0))]
    dsimp only [G, B, D]
    rw [weight_tail hx]
    nlinarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (-x^2)).le]
  have hGc : Continuous G := by
    dsimp only [G]
    have hcont := hg.continuous_deriv (by norm_num)
    have hgc := hg.continuous
    fun_prop
  have hfinite (R : ℝ) (hR : 1 ≤ R) :
      (∫ x in (1 : ℝ)..R, B x) ≤ 2 * (g 1 - g 0)^2 + 4 * ∫ x, D x := by
    have hGi : IntervalIntegrable G volume 1 R := hGc.intervalIntegrable _ _
    have hBi : IntervalIntegrable B volume 1 R := hb.intervalIntegrable
    have hDi : IntervalIntegrable D volume 1 R := hd.intervalIntegrable
    have hi : (∫ x in (1 : ℝ)..R, G x + (1/2) * B x) ≤ ∫ x in (1 : ℝ)..R, 2 * D x :=
      intervalIntegral.integral_mono_on hR (hGi.add (hBi.const_mul _)) (hDi.const_mul _)
        (fun x hx => hle x hx.1)
    rw [intervalIntegral.integral_add hGi (hBi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub' F (funext fun x => (hG x).deriv)
        (fun x _ => (hG x).differentiableAt) hGc.continuousOn] at hi
    have hR0 : 0 ≤ F R := by dsimp [F]; positivity
    have h1 : F 1 ≤ (g 1 - g 0)^2 := by
      dsimp [F]
      rw [one_mul]
      simpa using mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (1 : ℝ)))) (sq_nonneg (g 1 - g 0))
    have hDle : (∫ x in (1 : ℝ)..R, D x) ≤ ∫ x, D x := by
      rw [intervalIntegral.integral_of_le hR]
      exact setIntegral_le_integral hd (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (weight_nonneg x))
    linarith
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 1 hb.integrableOn tendsto_id)
    ((eventually_ge_atTop (1 : ℝ)).mono fun R hR => hfinite R hR)

lemma reflect_energy {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (fun x => deriv (fun y => g (-y)) x ^ 2 * weight x) =
      fun x => deriv g (-x) ^ 2 * weight (-x) := by
  ext x
  have h := ((hg.differentiable (by norm_num) (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).deriv
  have hd : deriv (fun y => g (-y)) x = -deriv g (-x) := by
    simpa [Function.comp_def] using h
  rw [hd, neg_sq, weight_neg]

lemma energy_neg_eq {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ x, deriv (fun y => g (-y)) x ^ 2 * weight x) =
      ∫ x, deriv g x ^ 2 * weight x := by
  rw [reflect_energy hg]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding (fun x : ℝ => deriv g x^2 * weight x)

lemma path_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℝ) :
    (g x - g 0)^2 ≤ 3 * Real.exp (2 * x^2) * ∫ y, deriv g y ^ 2 * weight y := by
  by_cases hx : 0 ≤ x
  · exact path_bound_pos hg (energy_integrable hg hc) hx
  · have hgn : ContDiff ℝ 1 (fun y => g (-y)) := hg.comp contDiff_id.neg
    have hcn : HasCompactSupport (fun y => g (-y)) :=
      hc.comp_homeomorph (Homeomorph.neg ℝ)
    have hb := path_bound_pos hgn (energy_integrable hgn hcn) (le_of_lt (neg_pos.mpr (lt_of_not_ge hx)))
    simpa only [neg_neg, neg_zero, neg_sq, energy_neg_eq hg] using hb

lemma anchor_bound_pos {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x in Ioi 0, ((1 + x^2) * (g x - g 0)^2) * weight x) ≤
      (18 * Real.exp 2 + 8) * ∫ x, deriv g x ^ 2 * weight x := by
  let B := fun x : ℝ => ((1 + x^2) * (g x - g 0)^2) * weight x
  let E := ∫ x, deriv g x ^ 2 * weight x
  have hE : 0 ≤ E := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (weight_nonneg x)
  have hb : Integrable B := anchor_integrable hg.continuous hc
  have hlocal (x : ℝ) (hx : x ∈ Ioc 0 1) : (g x - g 0)^2 ≤ 3 * Real.exp 2 * E := by
    apply (path_bound hg hc x).trans
    have hh : 2*x^2 ≤ 2 := by nlinarith [hx.1, hx.2, mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by norm_num)) hE
  have hnear : (∫ x in Ioc 0 1, B x) ≤ 6 * Real.exp 2 * E := by
    have hi : IntegrableOn (fun _ : ℝ => 6 * Real.exp 2 * E) (Ioc 0 1) :=
      integrableOn_const (by simp)
    refine (setIntegral_mono_on hb.integrableOn hi measurableSet_Ioc (fun x hx => ?_)).trans_eq ?_
    · have h₂ : 1 + x^2 ≤ 2 := by nlinarith [hx.1, hx.2, mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)]
      calc
        B x ≤ (2 * (3 * Real.exp 2 * E)) * 1 := by
          dsimp only [B]
          exact mul_le_mul (mul_le_mul h₂ (hlocal x hx) (sq_nonneg _) (by norm_num))
            (weight_le_one x) (weight_nonneg x) (by positivity)
        _ = _ := by ring
    · simp [integral_const, measureReal_def, Real.volume_Ioc]
  have hfar : (∫ x in Ioi 1, B x) ≤ (12 * Real.exp 2 + 8) * E := by
    have h2 : Integrable (fun x => x^2 * (g x - g 0)^2 * weight x) := by
      have hg' := hg.continuous
      have hw := weight_continuous
      refine hb.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (weight_nonneg x))]
      dsimp [B]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
        (weight_nonneg x)
    have hineq : (∫ x in Ioi 1, B x) ≤
        2 * ∫ x in Ioi 1, x^2 * (g x - g 0)^2 * weight x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hb.integrableOn (h2.const_mul _).integrableOn measurableSet_Ioi
        (fun x hx => ?_)
      have h : 1 + x^2 ≤ 2*x^2 := by nlinarith [mem_Ioi.mp hx]
      dsimp only [B]
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (sq_nonneg (g x - g 0))) (weight_nonneg x)]
    have htail := gaussian_tail_bound hg hc
    have h1 := hlocal 1 (by simp)
    linarith
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx
      by_cases h : x ≤ 1
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (h | h)
      · exact h.1
      · linarith
  change (∫ x in Ioi 0, B x) ≤ _
  rw [hsplit, setIntegral_union (by exact disjoint_left.2 fun x hx hy => (not_lt_of_ge hx.2) hy)
    measurableSet_Ioi hb.integrableOn hb.integrableOn]
  linarith

lemma anchor_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x, ((1 + x^2) * (g x - g 0)^2) * weight x) ≤
      (36 * Real.exp 2 + 16) * ∫ x, deriv g x ^ 2 * weight x := by
  let B := fun x : ℝ => ((1 + x^2) * (g x - g 0)^2) * weight x
  have hb : Integrable B := anchor_integrable hg.continuous hc
  have hp := anchor_bound_pos hg hc
  have hgn : ContDiff ℝ 1 (fun y => g (-y)) := hg.comp contDiff_id.neg
  have hcn : HasCompactSupport (fun y => g (-y)) :=
    hc.comp_homeomorph (Homeomorph.neg ℝ)
  have hn := anchor_bound_pos hgn hcn
  rw [energy_neg_eq hg] at hn
  have hn' : (∫ x in Iio 0, B x) ≤
      (18 * Real.exp 2 + 8) * ∫ x, deriv g x ^ 2 * weight x := by
    rw [← show (∫ x in Ioi (0 : ℝ), B (-x)) = ∫ x in Iio 0, B x by
      simpa only [neg_zero, integral_Iic_eq_integral_Iio] using integral_comp_neg_Ioi 0 B]
    simpa only [B, neg_sq, weight_neg, neg_zero] using hn
  have hsplit : (∫ x in Iio (0 : ℝ), B x) + (∫ x in Ioi (0 : ℝ), B x) = ∫ x, B x := by
    have h := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hb
    rwa [compl_Iio, integral_Ici_eq_integral_Ioi] at h
  change (∫ x, B x) ≤ _
  linarith

-- entropy

lemma entropy_scalar {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    s * Real.log c + s - c ≤ s * Real.log s := by
  rcases eq_or_lt_of_le hs with h | hs
  · rw [← h]
    simp [hc.le]
  have h := Real.self_sub_one_le_mul_log (div_nonneg hs.le hc.le)
  rw [Real.log_div hs.ne' hc.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hc.le
  have h₁ : (s / c - 1) * c = s - c := by field_simp [hc.ne']
  have h₂ : (s / c * (Real.log s - Real.log c)) * c = s * (Real.log s - Real.log c) := by
    field_simp
  rw [h₁, h₂] at h'
  linarith

lemma entropy_remainder {y b E x : ℝ} (hE : 0 < E)
    (hpath : (y - b)^2 ≤ 3 * Real.exp (2*x^2) * E) :
    y^2 * Real.log (y^2) - Real.log (b^2 + E) * y^2 - y^2 + (b^2 + E) ≤
      100 * (1 + x^2) * ((y - b)^2 + E) := by
  let c := Real.sqrt (b^2 + E)
  let t := |y| / c
  have hC : 0 < b^2 + E := by positivity
  have hc : 0 < c := Real.sqrt_pos.2 hC
  have hc2 : c^2 = b^2 + E := Real.sq_sqrt hC.le
  have ht : 0 ≤ t := div_nonneg (abs_nonneg _) hc.le
  have htc : t*c = |y| := div_mul_cancel₀ _ hc.ne'
  have ht2 : t^2*c^2 = y^2 := by
    rw [← mul_pow, htc, sq_abs]
  have hδ : (|y| - c)^2 ≤ 2 * ((y-b)^2 + E) := by
    have hb : |b| ≤ c := by
      calc
        |b| = Real.sqrt (b^2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ c := Real.sqrt_le_sqrt (by linarith)
    have hcb : (c - |b|)^2 ≤ E := by
      have hb2 := sq_abs b
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (abs_nonneg b)]
    have hp := abs_add_le (y-b) b
    rw [sub_add_cancel] at hp
    have hn := abs_add_le (b-y) y
    rw [sub_add_cancel, abs_sub_comm b y] at hn
    have hdist : |(|y| - |b|)| ≤ |y - b| := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdist2 := pow_le_pow_left₀ (abs_nonneg (|y|-|b|)) hdist 2
    simp only [sq_abs] at hdist2
    nlinarith [sq_nonneg ((|y| - |b|) + (c - |b|))]
  have ht2b : t^2 ≤ 8 * Real.exp (2*x^2) := by
    have he : 1 ≤ Real.exp (2*x^2) := Real.one_le_exp_iff.mpr (by positivity)
    have hy : y^2 ≤ 2*b^2 + 2*(y-b)^2 := by nlinarith [sq_nonneg (y-2*b)]
    have haux : t^2 * c^2 ≤ (8 * Real.exp (2*x^2)) * c^2 := by
      rw [ht2, hc2]
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg b),
        mul_nonneg (Real.exp_pos (2*x^2)).le hE.le]
    exact le_of_not_gt fun hx => (not_lt_of_ge haux) (mul_lt_mul_of_pos_right hx (by positivity))
  have hlog : Real.log (t^2) ≤ 8 + 2*x^2 := by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h]
      simp
      positivity
    · have hh := Real.log_le_log (show 0 < t^2 by positivity) ht2b
      rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hh
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hform : y^2 * Real.log (y^2) - Real.log (b^2 + E) * y^2 - y^2 + (b^2 + E) =
      c^2 * (t^2 * Real.log (t^2) - t^2 + 1) := by
    rcases eq_or_lt_of_le ht with h | h
    · have hy : y = 0 := by
        have h' := ht2
        rw [← h] at h'
        simpa using h'.symm
      rw [hy, ← h, hc2]
      ring_nf
    · rw [← hc2, ← ht2, Real.log_mul (pow_ne_zero _ h.ne') (pow_ne_zero _ hc.ne')]
      ring
  have hres : t^2 * Real.log (t^2) - t^2 + 1 ≤
      50 * (1+x^2) * (t-1)^2 := by
    rcases eq_or_lt_of_le ht with ht0 | ht1
    · rw [← ht0]
      simp
      nlinarith [sq_nonneg x]
    by_cases htle : t ≤ 2
    · rw [Real.log_pow]
      norm_num
      have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht1) (show 0 ≤ 2*t^2 by positivity)
      have hh' := mul_nonneg (show 0 ≤ 50*(1+x^2) - (2*t+1) by nlinarith [sq_nonneg x]) (sq_nonneg (t-1))
      nlinarith only [hh, hh']
    · have h2 : 2 ≤ t := le_of_lt (lt_of_not_ge htle)
      have hsq : t^2 ≤ 4*(t-1)^2 := by
        have h' := pow_le_pow_left₀ ht (show t ≤ 2*(t-1) by linarith) 2
        nlinarith only [h']
      have hz : 0 ≤ 8 + 2*x^2 := by positivity
      have hlog' := mul_le_mul_of_nonneg_left hlog (sq_nonneg t)
      have hsq' := mul_le_mul_of_nonneg_right hsq hz
      have hm := mul_nonneg (show 0 ≤ 50*(1+x^2) - 4*(8+2*x^2) by nlinarith [sq_nonneg x])
        (sq_nonneg (t-1))
      nlinarith only [hlog', hsq', hm, pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num)
        (show 1 ≤ t by linarith) 2]
  have hδ' : c^2 * (t-1)^2 = (|y|-c)^2 := by rw [← mul_pow]; congr 1; nlinarith only [htc]
  calc
    _ = _ := hform
    _ ≤ c^2 * (50*(1+x^2)*(t-1)^2) := mul_le_mul_of_nonneg_left hres (sq_nonneg c)
    _ = 50*(1+x^2) * (|y|-c)^2 := by rw [← hδ']; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 50 * (1+x^2) by positivity)
      linarith only [h]

lemma probability_entropy_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) {E A : ℝ}
    (hE : 0 ≤ E)
    (hp : ∀ x, (g x - g 0)^2 ≤ 3 * Real.exp (2*x^2) * E)
    (hi : Integrable (fun x : ℝ => 1 + x^2) μ)
    (hA : (∫ x, (1+x^2) * (g x - g 0)^2 ∂μ) ≤ A*E) :
    (∫ x, (g x)^2 * Real.log ((g x)^2) ∂μ) -
      (∫ x, (g x)^2 ∂μ) * Real.log (∫ x, (g x)^2 ∂μ) ≤
      100 * (A + ∫ x : ℝ, (1+x^2) ∂μ) * E := by
  rcases eq_or_lt_of_le hE with h0 | h0
  · have heq : g = fun _ => g 0 := by
      ext x
      have hh := hp x
      rw [← h0, mul_zero] at hh
      nlinarith [sq_nonneg (g x - g 0)]
    have hconst (x : ℝ) : g x = g 0 := congrFun heq x
    simp only [show (fun x => (g x)^2) = fun _ => (g 0)^2 by ext x; rw [hconst x],
      show (fun x => (g x)^2 * Real.log ((g x)^2)) = fun _ => (g 0)^2 * Real.log ((g 0)^2) by
        ext x; rw [hconst x], ← h0, mul_zero]
    simp
  let c := (g 0)^2 + E
  let f := fun x => (g x)^2
  let B := fun x : ℝ => (1+x^2) * (g x - g 0)^2
  let m := ∫ x, f x ∂μ
  have hci : 0 < c := by dsimp [c]; positivity
  have hfC : Continuous f := hg.pow 2
  have hfS : HasCompactSupport f := by
    exact hc.comp_left (g := fun y : ℝ => y^2) (by norm_num)
  have hfi := hfC.integrable_of_hasCompactSupport hfS (μ := μ)
  have hfl : Integrable (fun x => f x * Real.log (f x)) μ :=
    (Real.continuous_mul_log.comp hfC).integrable_of_hasCompactSupport
      (hfS.comp_left (g := fun y : ℝ => y * Real.log y) (by simp))
  have hm : 0 ≤ m := integral_nonneg fun x => sq_nonneg _
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  have hbi : Integrable B μ := by
    apply (hi.const_mul ((C + ‖g 0‖)^2)).mono' (by dsimp [B]; fun_prop)
    exact ae_of_all _ fun x => by
      rw [show B x = (1+x^2) * (g x - g 0)^2 by rfl, Real.norm_of_nonneg (by positivity)]
      have hb : ‖g x - g 0‖ ≤ C + ‖g 0‖ :=
        (norm_sub_le (g x) (g 0)).trans (add_le_add (hC x) le_rfl)
      have h : (g x - g 0)^2 ≤ (C + ‖g 0‖)^2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hb 2
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+x^2 by positivity)]
  have hpoint (x : ℝ) :
      (f x * Real.log (f x) - Real.log c * f x - f x + c) ≤
      100 * (B x + E * (1+x^2)) := by
    have h := entropy_remainder (y := g x) (b := g 0) h0 (hp x)
    dsimp [f, c, B]
    linarith only [h]
  have hLi := ((hfl.sub (hfi.const_mul (Real.log c))).sub hfi).add (integrable_const c)
  have hRi := (hbi.add (hi.const_mul E)).const_mul 100
  have h := integral_mono hLi hRi hpoint
  change (∫ x, (f x * Real.log (f x) - Real.log c * f x - f x) + c ∂μ) ≤
    ∫ x, 100 * (B x + E * (1+x^2)) ∂μ at h
  have hμ : μ.real Set.univ = 1 := by simp [measureReal_def]
  have hflc : Integrable (fun x => Real.log c * f x) μ := hfi.const_mul _
  have hsub₁ : Integrable (fun x => f x * Real.log (f x) - Real.log c * f x) μ := hfl.sub hflc
  have hsub₂ : Integrable (fun x => f x * Real.log (f x) - Real.log c * f x - f x) μ := hsub₁.sub hfi
  have hEr : Integrable (fun x : ℝ => E * (1 + x^2)) μ := hi.const_mul E
  rw [integral_add hsub₂ (integrable_const c), integral_sub hsub₁ hfi, integral_sub hfl hflc,
    integral_const_mul, integral_const, hμ, one_smul,
    integral_const_mul, integral_add hbi hEr, integral_const_mul] at h
  have hs := entropy_scalar hm hci
  change (∫ x, f x * Real.log (f x) ∂μ) - m * Real.log m ≤ _
  dsimp only [m] at hs
  linarith only [h, hs, hA]

-- measure

noncomputable def law (w : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (w x / ∫ y, w y))

lemma law_integral {w : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hZ : 0 < ∫ x, w x) (f : ℝ → ℝ) :
    (∫ x, f x ∂law w) = (∫ x, f x * w x) / ∫ x, w x := by
  let Z := ∫ x, w x
  have hmeas : Measurable (fun x => ENNReal.ofReal (w x / Z)) := by fun_prop
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f]
  have hZ' : 0 < Z := hZ
  calc
    _ = ∫ x, (f x * w x) / Z := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (ENNReal.ofReal (w x / Z)).toReal • f x = (f x * w x) / Z
      rw [ENNReal.toReal_ofReal (div_nonneg (hw0 x) hZ'.le), smul_eq_mul]
      ring
    _ = _ := integral_div _ _

lemma law_integrable {w f : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hZ : 0 < ∫ x, w x) (hf : Integrable (fun x => f x * w x)) :
    Integrable f (law w) := by
  let Z := ∫ x, w x
  have hmeas : Measurable (fun x => ENNReal.ofReal (w x / Z)) := by fun_prop
  unfold law
  rw [integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine (hf.div_const Z).congr (ae_of_all _ fun x => ?_)
  have hZ' : 0 < Z := hZ
  change (f x * w x) / Z = (ENNReal.ofReal (w x / Z)).toReal • f x
  rw [ENNReal.toReal_ofReal (div_nonneg (hw0 x) hZ'.le), smul_eq_mul]
  ring

lemma law_probability {w : ℝ → ℝ} (_hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hwi : Integrable w) (hZ : 0 < ∫ x, w x) : IsProbabilityMeasure (law w) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hwi.div_const _) (ae_of_all _ fun x => div_nonneg (hw0 x) hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

lemma weight_power_pos_integral {k : ℕ} (hi : Integrable (fun x => weight x ^ k)) :
    0 < ∫ x, weight x ^ k := by
  apply (integral_pos_iff_support_of_nonneg (fun x => pow_nonneg (weight_nonneg x) _) hi).2
  change 0 < volume (Function.support (fun x => weight x ^ k))
  have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support (fun x => weight x ^ k) := by
    intro x hx
    exact (pow_pos (weight_pos hx.1.ne') _).ne'
  have hm := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [Real.volume_Ioc] at hm
  norm_num at hm
  exact zero_lt_one.trans_le hm

abbrev SpaceOne := OMA.S_mo_421637.Space 1

noncomputable def coordinate : SpaceOne ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' := by
    intro x
    change ‖x (0 : Fin 1)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

noncomputable def potential (z : SpaceOne) : ℝ := -Real.log (weight (coordinate z))

lemma potential_measurable : Measurable potential := by
  unfold potential
  have hc : Continuous coordinate := coordinate.continuous
  have hw := weight_continuous
  fun_prop

lemma exp_potential_ae (k : ℕ) :
    (fun z => Real.exp (-(k : ℝ) * potential z)) =ᵐ[volume]
      fun z => weight (coordinate z) ^ k := by
  have hn : ∀ᵐ z : SpaceOne ∂volume, z ≠ 0 := by
    rw [ae_iff]
    have hs : {z : SpaceOne | ¬ z ≠ 0} = {0} := by ext z; simp
    rw [hs, measure_singleton]
  filter_upwards [hn] with z hz
  have hc : coordinate z ≠ 0 := by
    intro h
    exact hz (coordinate.injective (h.trans coordinate.map_zero.symm))
  change Real.exp (-(k : ℝ) * -Real.log (weight (coordinate z))) = weight (coordinate z)^k
  rw [neg_mul_neg, mul_comm (k : ℝ), ← Real.rpow_def_of_pos (weight_pos hc), Real.rpow_natCast]

lemma pot_integrable (k : ℕ) (hk : Integrable (fun x => weight x ^ k)) :
    Integrable (fun z => Real.exp (-(k : ℝ) * potential z)) := by
  refine ((coordinate.measurePreserving.integrable_comp_emb
    coordinate.toHomeomorph.measurableEmbedding).2 hk).congr (exp_potential_ae k).symm

lemma gibbs_int_transfer (k : ℕ) (f : SpaceOne → ℝ)
    (hZ : 0 < ∫ x : ℝ, weight x ^ k) :
    (∫ z, f z ∂OMA.S_mo_421637.gibbs potential k) =
      ∫ x, f (coordinate.symm x) ∂law (fun x => weight x ^ k) := by
  have he := exp_potential_ae k
  have hmass : (∫ z, Real.exp (-(k : ℝ) * potential z)) = ∫ x : ℝ, weight x ^ k := by
    rw [integral_congr_ae he]
    exact coordinate.measurePreserving.integral_comp coordinate.toHomeomorph.measurableEmbedding
      (fun x : ℝ => weight x ^ k)
  let Z := ∫ x : ℝ, weight x ^ k
  rw [OMA.S_mo_421637.gibbs, hmass, withDensity_congr_ae (he.mono fun z hz => by rw [hz])]
  have hmeas : Measurable (fun z : SpaceOne => ENNReal.ofReal (weight (coordinate z)^k / Z)) := by
    have hc := coordinate.continuous
    have hw := weight_continuous
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f,
    law_integral (w := fun x : ℝ => weight x^k) (weight_continuous.pow k).measurable
      (fun x => pow_nonneg (weight_nonneg x) _) hZ]
  have hZ' : 0 < Z := hZ
  calc
    _ = ∫ z : SpaceOne, ((fun x : ℝ => (f (coordinate.symm x) * weight x^k) / Z) ∘ coordinate) z := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change (ENNReal.ofReal (weight (coordinate z)^k / Z)).toReal • f z =
        (f (coordinate.symm (coordinate z)) * weight (coordinate z)^k) / Z
      rw [ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (weight_nonneg _) _) hZ'.le),
        smul_eq_mul, LinearIsometryEquiv.symm_apply_apply]
      ring
    _ = ∫ x : ℝ, (f (coordinate.symm x) * weight x^k) / Z :=
      coordinate.measurePreserving.integral_comp coordinate.toHomeomorph.measurableEmbedding
        (fun x : ℝ => (f (coordinate.symm x) * weight x^k) / Z)
    _ = _ := integral_div _ _

lemma norm_comp_iso {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (L : F →L[ℝ] ℝ) :
    ‖L.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖L‖ := by
  exact L.opNorm_comp_linearIsometryEquiv e

lemma deriv_eq_fderiv_norm (g : SpaceOne → ℝ) (hg : Differentiable ℝ g) (x : ℝ) :
    (deriv (g ∘ coordinate.symm) x)^2 = ‖fderiv ℝ g (coordinate.symm x)‖^2 := by
  have h := (hg (coordinate.symm x)).hasFDerivAt.comp x
    coordinate.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have h' := h.fderiv
  have h'' := norm_comp_iso coordinate.symm (fderiv ℝ g (coordinate.symm x))
  rw [← h'] at h''
  rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at h''
  rw [← h'', sq_abs]

-- cutoff

lemma compact_of_eq_zero_off_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∉ Icc a b, f x = 0) : HasCompactSupport f := by
  change IsCompact (closure (Function.support f))
  apply isCompact_Icc.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun x hx => by
    by_contra hn
    exact hx (hf x hn)) isClosed_Icc

lemma outside_Icc {a b x : ℝ} (hx : x ∉ Icc a b) : x < a ∨ b < x := by
  by_cases h : a ≤ x
  · exact Or.inr (lt_of_not_ge fun h' => hx ⟨h, h'⟩)
  · exact Or.inl (lt_of_not_ge h)

lemma transition_deriv_zero {x : ℝ} (h : x < 0 ∨ 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  rcases h with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]

lemma transition_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv (by norm_num)
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine compact_of_eq_zero_off_Icc (a := 0) (b := 1) ?_
    intro x hx
    exact transition_deriv_zero (outside_Icc hx)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun x => by simpa [Real.norm_eq_abs] using hC x⟩

noncomputable def scale (k : ℕ) : ℝ := (k : ℝ) + 2

lemma scale_ge_two (k : ℕ) : 2 ≤ scale k := by
  exact le_add_of_nonneg_left (Nat.cast_nonneg k)

lemma scale_tendsto : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop :
    Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).eventually_ge_atTop b] with k hk
  dsimp only [scale]
  linarith

noncomputable def cutoff (k : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (scale k * x) * Real.smoothTransition (scale k - x)

lemma cutoff_smooth (k : ℕ) : ContDiff ℝ ∞ (cutoff k) := by
  unfold cutoff
  fun_prop

lemma cutoff_compact (k : ℕ) : HasCompactSupport (cutoff k) := by
  refine compact_of_eq_zero_off_Icc (a := 0) (b := scale k) ?_
  intro x hx
  have h : x < 0 ∨ scale k < x := outside_Icc hx
  rcases h with h | h
  · rw [cutoff, Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [scale_ge_two k]) h.le), zero_mul]
  · rw [cutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le), mul_zero]

lemma cutoff_nonneg (k : ℕ) (x : ℝ) : 0 ≤ cutoff k x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cutoff_le_one (k : ℕ) (x : ℝ) : cutoff k x ≤ 1 := by
  unfold cutoff
  simpa only [one_mul] using mul_le_mul (Real.smoothTransition.le_one (scale k * x))
    (Real.smoothTransition.le_one (scale k - x)) (Real.smoothTransition.nonneg _) zero_le_one

lemma cutoff_deriv (k : ℕ) (x : ℝ) :
    deriv (cutoff k) x =
      scale k * deriv Real.smoothTransition (scale k * x) * Real.smoothTransition (scale k - x) -
        Real.smoothTransition (scale k * x) * deriv Real.smoothTransition (scale k - x) := by
  have hs := (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by norm_num)
  have ha := (hs (scale k*x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul (scale k))
  have hb := (hs (scale k-x)).hasDerivAt.comp x ((hasDerivAt_const x (scale k)).sub (hasDerivAt_id x))
  have h := (ha.mul hb).deriv
  change deriv (cutoff k) x = _ at h
  convert h using 1
  simp [Function.comp_apply]
  ring

noncomputable def positiveStep : ℝ → ℝ := (Ioi 0).indicator (fun _ => 1)

lemma cutoff_eventually (x : ℝ) : ∀ᶠ k in atTop, cutoff k x = positiveStep x := by
  by_cases hx : 0 < x
  · filter_upwards [scale_tendsto.eventually_ge_atTop (1 / x),
      scale_tendsto.eventually_ge_atTop (1 + x)] with k hk hk'
    rw [cutoff, Real.smoothTransition.one_of_one_le ((div_le_iff₀ hx).mp hk),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    simp [positiveStep, hx]
  · exact Eventually.of_forall fun k => by
      have hx' : x ≤ 0 := le_of_not_gt hx
      rw [cutoff, Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [scale_ge_two k]) hx'), zero_mul]
      simp [positiveStep, hx]

lemma energy_eventually_zero (x : ℝ) :
    ∀ᶠ k in atTop, deriv (cutoff k) x ^ 2 * weight x ^ 4 = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact Eventually.of_forall fun k => by
      have hneg : scale k * x < 0 := mul_neg_of_pos_of_neg (by linarith [scale_ge_two k]) hx
      rw [cutoff_deriv, transition_deriv_zero (Or.inl hneg),
        Real.smoothTransition.zero_of_nonpos hneg.le]
      ring
  · simp [weight]
  · filter_upwards [scale_tendsto.eventually_ge_atTop (2 / x),
      scale_tendsto.eventually_ge_atTop (2 + x)] with k hk hk'
    have hleft : 1 < scale k * x := by linarith [(div_le_iff₀ hx).mp hk]
    have hright : 1 < scale k - x := by linarith
    rw [cutoff_deriv, transition_deriv_zero (Or.inr hleft), transition_deriv_zero (Or.inr hright)]
    ring

lemma energy_domination {C : ℝ}
    (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C) (k : ℕ) (x : ℝ) :
    ‖deriv (cutoff k) x ^ 2 * weight x ^ 4‖ ≤
      2*C^2 * ((Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x + weight x ^ 4) := by
  let S := Real.smoothTransition
  let K := scale k
  let D := fun z => deriv S z
  let A := K * D (K*x) * S (K-x)
  let B := S (K*x) * D (K-x)
  let W := weight x ^ 4
  let J := (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x
  have hK : 0 < K := by dsimp [K]; linarith [scale_ge_two k]
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hd (y : ℝ) : D y ^ 2 ≤ C^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (D y)) (hC y) 2
  have hs (y : ℝ) : S y ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (Real.smoothTransition.nonneg y) (Real.smoothTransition.le_one y) 2
  have hB : B^2 * W ≤ C^2 * W := by
    apply mul_le_mul_of_nonneg_right _ hW
    dsimp only [B]
    rw [mul_pow]
    calc
      S (K*x)^2 * D (K-x)^2 ≤ 1 * C^2 := mul_le_mul (hs _) (hd _) (sq_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hA : A^2 * W ≤ C^2 * J := by
    by_cases hx : K*x ∈ Icc (0 : ℝ) 1
    · have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right hx.1 hK
      have hx1 : x ≤ 1 := by
        by_contra! hh
        have hh' : K*x > 1 := by
          have h2 : 2 ≤ K := scale_ge_two k
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hh.le)]
        exact (not_lt_of_ge hx.2) hh'
      have hKW : K^2 * W ≤ 1 := by
        calc
          K^2 * W ≤ K^2 * x^2 := mul_le_mul_of_nonneg_left (weight_four_le_sq x) (sq_nonneg K)
          _ = (K*x)^2 := by ring
          _ ≤ 1 := by simpa using pow_le_pow_left₀ hx.1 hx.2 2
      have hxJ : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hJ : J = 1 := indicator_of_mem hxJ _
      rw [hJ, mul_one]
      calc
        A^2 * W = (K^2 * W) * D (K*x)^2 * S (K-x)^2 := by dsimp [A]; ring
        _ ≤ 1 * C^2 * 1 := by
          apply mul_le_mul _ (hs _) (sq_nonneg _) (by positivity)
          exact mul_le_mul hKW (hd _) (sq_nonneg _) zero_le_one
        _ = _ := by ring
    · have hD : D (K*x) = 0 := transition_deriv_zero (outside_Icc hx)
      have hJ : 0 ≤ J := by
        by_cases h : x ∈ Icc (0 : ℝ) 1 <;> simp [J, h]
      simp only [A, hD, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hab : (A-B)^2 ≤ 2*(A^2+B^2) := by nlinarith [sq_nonneg (A+B)]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (weight_nonneg x) _)), cutoff_deriv]
  change (A-B)^2 * W ≤ 2*C^2 * (J+W)
  nlinarith only [mul_le_mul_of_nonneg_right hab hW, hA, hB]

lemma cutoff_energy_tendsto :
    Tendsto (fun k => ∫ x, deriv (cutoff k) x ^ 2 * weight x ^ 4) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := transition_bound
  let J := (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  have hJ : Integrable J := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℝ))
    (f := fun _ => (0 : ℝ)) (F := fun k x => deriv (cutoff k) x ^ 2 * weight x ^ 4)
    (fun x => 2*C^2 * (J x + weight x ^ 4))
    (fun k => by
      have hc := (cutoff_smooth k).continuous_deriv (by simp)
      have hw := weight_continuous
      fun_prop)
    ((hJ.add weight_four_integrable).const_mul _)
    (fun k => ae_of_all _ (energy_domination hC k))
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ((energy_eventually_zero x).mono fun _ hx => hx.symm))
  simpa using h

lemma positiveStep_mean :
    (∫ x, positiveStep x ∂law (fun y => weight y ^ 4)) = 1/2 := by
  let W := fun x => weight x ^ 4
  have hW : Integrable W := weight_four_integrable
  have hpos := weight_power_pos_integral hW
  rw [law_integral (w := W) (weight_continuous.pow 4).measurable
    (fun x => pow_nonneg (weight_nonneg x) _) hpos]
  have hf : (fun x => positiveStep x * W x) = (Ioi 0).indicator W := by
    ext x
    by_cases h : 0 < x <;> simp [positiveStep, h]
  change (∫ x, positiveStep x * W x) / (∫ x, W x) = _
  rw [hf, integral_indicator measurableSet_Ioi, div_eq_iff hpos.ne']
  have hs := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hW
  rw [compl_Iio, integral_Ici_eq_integral_Ioi] at hs
  have hsym : (∫ x in Iio (0 : ℝ), W x) = ∫ x in Ioi (0 : ℝ), W x := by
    rw [← integral_Iic_eq_integral_Iio]
    simpa only [neg_zero, W, weight_neg] using (integral_comp_neg_Ioi 0 W).symm
  linarith

lemma cutoff_entropy_tendsto :
    Tendsto (fun k => (∫ x, cutoff k x ^ 2 * Real.log (cutoff k x ^ 2) ∂law (fun y => weight y ^ 4)) -
        (∫ x, cutoff k x ^ 2 ∂law (fun y => weight y ^ 4)) *
          Real.log (∫ x, cutoff k x ^ 2 ∂law (fun y => weight y ^ 4)))
      atTop (𝓝 (-(1/2) * Real.log (1/2))) := by
  let μ := law (fun y => weight y ^ 4)
  letI : IsProbabilityMeasure μ := law_probability (weight_continuous.pow 4).measurable
    (fun x => pow_nonneg (weight_nonneg x) _) weight_four_integrable
    (weight_power_pos_integral weight_four_integrable)
  have hsq (k : ℕ) (x : ℝ) : cutoff k x ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (cutoff_nonneg k x) (cutoff_le_one k x) 2
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k x => cutoff k x ^ 2) (f := positiveStep)
    (fun _ => 1)
    (fun k => ((cutoff_smooth k).continuous.pow _).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq k x)
    (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
      filter_upwards [cutoff_eventually x] with k hk
      rw [hk]
      by_cases hx : 0 < x <;> simp [positiveStep, hx]))
  change Tendsto _ _ (𝓝 (∫ x, positiveStep x ∂law (fun y => weight y ^ 4))) at hlim
  rw [positiveStep_mean] at hlim
  have hlog := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k x => cutoff k x ^ 2 * Real.log (cutoff k x ^ 2)) (f := fun _ => 0)
    (fun _ => 1) (fun k => (Real.continuous_mul_log.comp ((cutoff_smooth k).continuous.pow 2)).aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonpos (Real.mul_log_nonpos (sq_nonneg _) (hsq k x))]
      linarith only [Real.self_sub_one_le_mul_log (sq_nonneg (cutoff k x)), sq_nonneg (cutoff k x)]) (ae_of_all _ fun x =>
        tendsto_const_nhds.congr' (by
          filter_upwards [cutoff_eventually x] with k hk
          rw [hk]
          by_cases hx : 0 < x <;> simp [positiveStep, hx]))
  have hm := (Real.continuous_mul_log.continuousAt (x := (1/2 : ℝ))).tendsto.comp hlim
  simpa [μ, Function.comp_def, neg_mul] using hlog.sub hm

-- final

lemma base_lsi : ∃ rate : ℝ, 0 < rate ∧ OMA.S_mo_421637.logSobolev
    (OMA.S_mo_421637.gibbs potential 1) rate := by
  let w := weight
  let Z := ∫ x, w x
  have hZ : 0 < Z := by
    have hi : Integrable (fun x => weight x^1) := by simpa using weight_integrable
    simpa [Z, w] using weight_power_pos_integral hi
  have hw := weight_continuous.measurable
  let μ := law w
  letI : IsProbabilityMeasure μ := law_probability hw weight_nonneg weight_integrable hZ
  let A := (36 * Real.exp 2 + 16) / Z
  let M := ∫ x : ℝ, (1 + x^2) ∂μ
  have hA : 0 < A := div_pos (by positivity) hZ
  have hM : 0 ≤ M := integral_nonneg fun x => by positivity
  let C := 100 * (A+M) * Z
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2 / C, div_pos (by norm_num) hC, ?_⟩
  intro q hq hqc
  let g := q ∘ coordinate.symm
  have hg : ContDiff ℝ ∞ g :=
    hq.comp coordinate.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hgc : HasCompactSupport g := hqc.comp_homeomorph coordinate.symm.toHomeomorph
  let E := ∫ x, deriv g x ^ 2 * w x
  have hE : 0 ≤ E := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (weight_nonneg x)
  have hanch : (∫ x, (1+x^2) * (g x - g 0)^2 ∂μ) ≤ A*E := by
    rw [show μ = law w by rfl, law_integral hw weight_nonneg hZ]
    have h := div_le_div_of_nonneg_right (anchor_bound hg1 hgc) hZ.le
    simpa [A, E, w, mul_div_right_comm] using h
  have hmi := law_integrable hw weight_nonneg hZ weight_moment
  have hent := probability_entropy_bound hg.continuous hgc hE (path_bound hg1 hgc) hmi hanch
  have htransfer (f : SpaceOne → ℝ) :
      (∫ z, f z ∂OMA.S_mo_421637.gibbs potential 1) =
        ∫ x, f (coordinate.symm x) ∂μ := by
    have hz' : 0 < ∫ x : ℝ, weight x ^ (1 : ℕ) := by simpa [Z, w] using hZ
    simpa [μ, w] using gibbs_int_transfer 1 f hz'
  have henergy : (∫ z, ‖fderiv ℝ q z‖^2 ∂OMA.S_mo_421637.gibbs potential 1) = E/Z := by
    rw [htransfer]
    rw [← show (fun x => deriv g x ^ 2) = (fun x => ‖fderiv ℝ q (coordinate.symm x)‖^2) from
      funext (deriv_eq_fderiv_norm q (hq.differentiable (by simp)))]
    exact law_integral hw weight_nonneg hZ _
  dsimp only
  rw [htransfer (fun z => (q z)^2 * Real.log ((q z)^2)),
    htransfer (fun z => (q z)^2), henergy]
  change (∫ x, (g x)^2 * Real.log ((g x)^2) ∂μ) -
      (∫ x, (g x)^2 ∂μ) * Real.log (∫ x, (g x)^2 ∂μ) ≤ (2 / (2 / C)) * (E / Z)
  have heq : (2 / (2 / C)) * (E / Z) = 100 * (A+M) * E := by
    dsimp only [C]
    field_simp
  rw [heq]
  exact hent

lemma power_no_lsi (rate : ℝ) :
    ¬ OMA.S_mo_421637.logSobolev (OMA.S_mo_421637.gibbs potential 4) rate := by
  intro hlsi
  let μ := law (fun x => weight x ^ 4)
  let Z := ∫ x : ℝ, weight x ^ 4
  have hZ : 0 < Z := weight_power_pos_integral weight_four_integrable
  have henergy : Tendsto (fun k => ∫ x, (deriv (cutoff k) x)^2 ∂μ) atTop (𝓝 0) := by
    have heq : (fun k => ∫ x, (deriv (cutoff k) x)^2 ∂μ) =
        fun k => (∫ x, (deriv (cutoff k) x)^2 * weight x^4) / Z := by
      funext k
      exact law_integral (w := fun x : ℝ => weight x^4) (weight_continuous.pow 4).measurable
        (fun x => pow_nonneg (weight_nonneg x) _) hZ _
    rw [heq]
    simpa only [zero_div] using cutoff_energy_tendsto.div_const Z
  have hle (k : ℕ) :
      (∫ x, (cutoff k x)^2 * Real.log ((cutoff k x)^2) ∂μ) -
        (∫ x, (cutoff k x)^2 ∂μ) * Real.log (∫ x, (cutoff k x)^2 ∂μ) ≤
        (2/rate) * ∫ x, (deriv (cutoff k) x)^2 ∂μ := by
    let g := cutoff k ∘ coordinate
    have hg : ContDiff ℝ ∞ g :=
      (cutoff_smooth k).comp coordinate.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hgc : HasCompactSupport g := (cutoff_compact k).comp_homeomorph coordinate.toHomeomorph
    have h := hlsi g hg hgc
    dsimp only at h
    have ht (f : SpaceOne → ℝ) :
        (∫ z, f z ∂OMA.S_mo_421637.gibbs potential 4) =
          ∫ x, f (coordinate.symm x) ∂μ := by
      simpa [μ] using gibbs_int_transfer 4 f hZ
    rw [ht (fun z => (g z)^2 * Real.log ((g z)^2)), ht (fun z => (g z)^2),
      ht (fun z => ‖fderiv ℝ g z‖^2)] at h
    have hg' : g ∘ coordinate.symm = cutoff k := by ext x; simp [g]
    simp only [← deriv_eq_fderiv_norm g (hg.differentiable (by simp)), hg', g,
      Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at h
    exact h
  have hlim := (tendsto_const_nhds (x := 2/rate)).mul henergy
  rw [mul_zero] at hlim
  have hbad := le_of_tendsto_of_tendsto' cutoff_entropy_tendsto hlim hle
  have hlog := Real.log_neg (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
  nlinarith

end OMA.Mo421637

open OMA.Mo421637

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421637.main) := by
  intro h
  obtain ⟨rate, hr, hl⟩ := base_lsi
  have hi1 : Integrable (fun z => Real.exp (-potential z)) := by
    simpa using pot_integrable 1 (by simpa using weight_integrable)
  have hi4 : Integrable (fun z => Real.exp (-(4 : ℝ) * potential z)) := by
    simpa using pot_integrable 4 weight_four_integrable
  obtain ⟨r, _, hnew⟩ := h 1 (by decide) potential 4 rate potential_measurable
    (by norm_num) hr hi1 hi4 hl
  exact power_no_lsi r hnew
