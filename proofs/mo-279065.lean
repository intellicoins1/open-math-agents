import OMAStatements.S_mo_279065

-- Problem: Perform an integration over the unit interval of a two-parameter expression involving a Gauss hypergeometric function
-- Upstream: formal-conjectures statements/mo-279065.lean:0 (declaration OMA.S_mo_279065.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Nat
open MeasureTheory

noncomputable def bco (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (-a) / (n ! : ℝ)

lemma choose_neg (a : ℝ) (n : ℕ) : Ring.choose a n * (-1) ^ n = bco a n := by
  unfold bco
  rw [Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_ascPochhammer]
  ring

lemma hasSum_binom (a x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n => bco a n * x ^ n) ((1 - x) ^ a) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum
    (y := -x) (Metric.mem_eball.mpr (by
      rw [edist_dist, ENNReal.ofReal_lt_one]; simpa [abs_of_nonneg hx0] using hx1))
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    zero_add] at h
  have e : (fun n => bco a n * x ^ n) = fun n => Ring.choose a n * (-x) ^ n := by
    ext n; rw [← choose_neg, neg_pow]; ring
  rw [e, sub_eq_add_neg]; exact h

lemma bco_succ (a : ℝ) (n : ℕ) : bco a (n + 1) = bco a n * ((n - a) / (n + 1)) := by
  unfold bco
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma summable_abs_bco (a : ℝ) (ha : 0 < a) : Summable fun n => |bco a n| := by
  obtain ⟨N, hN⟩ := exists_nat_gt a
  have hrec : ∀ n, N ≤ n → |bco a (n + 1)| * ((n:ℝ) + 1) = |bco a n| * ((n:ℝ) - a) := by
    intro n hn
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (0:ℝ) < n + 1 := by positivity
    rw [bco_succ, abs_mul, abs_div, abs_of_pos (by linarith : (0:ℝ) < n - a),
      abs_of_pos h2, mul_assoc, div_mul_cancel₀ _ h2.ne']
  have tele : ∀ K : ℕ, ∑ k ∈ Finset.range K, a * abs (bco a (k + N)) =
      (N:ℝ) * abs (bco a N) - ((K:ℝ) + N) * abs (bco a (K + N)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have := hrec (K + N) (by omega)
      rw [show K + 1 + N = K + N + 1 by omega]
      push_cast at this ⊢
      linear_combination this
  rw [← summable_nat_add_iff N]
  refine summable_of_sum_range_le (c := (N:ℝ) * |bco a N| / a) (fun _ => abs_nonneg _) ?_
  intro K
  have h := tele K
  rw [← Finset.mul_sum] at h
  rw [le_div_iff₀ ha, mul_comm]
  have : 0 ≤ ((K:ℝ) + N) * |bco a (K + N)| := by positivity
  linarith

lemma hasSum_integral_pow_mul {w : ℕ → ℝ} (hw : Summable fun n => |w n|) {p g : ℝ → ℝ}
    (hp : Continuous p) (hpb : ∀ u ∈ Set.Icc (0:ℝ) 1, |p u| ≤ 1)
    (hg : IntervalIntegrable g volume 0 1) :
    HasSum (fun n => w n * ∫ u in (0:ℝ)..1, p u ^ n * g u)
      (∫ u in (0:ℝ)..1, (∑' n, w n * p u ^ n) * g u) := by
  have hI : Set.uIoc (0:ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  have hg' := (intervalIntegrable_iff.mp hg)
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
    (F := fun n u => w n * (p u ^ n * g u)) (f := fun u => (∑' n, w n * p u ^ n) * g u)
    (fun n u => |w n| * |g u|) ?_ ?_ ?_ ?_ ?_
  · simpa only [intervalIntegral.integral_const_mul] using key
  · intro n
    exact (((hp.pow n).aestronglyMeasurable).mul hg'.aestronglyMeasurable).const_mul _
  · intro n
    refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [hI] at hu
    have h1 := hpb u ⟨hu.1.le, hu.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have : |p u| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
    have h2 : |p u| ^ n * |g u| ≤ |g u| := by
      nlinarith [abs_nonneg (g u), pow_nonneg (abs_nonneg (p u)) n]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · exact Filter.Eventually.of_forall (fun u _ => hw.mul_right _)
  · simp_rw [tsum_mul_right]
    exact hg.norm.const_mul _
  · refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [hI] at hu
    have h1 := hpb u ⟨hu.1.le, hu.2⟩
    have hs : Summable fun n => w n * p u ^ n := by
      refine Summable.of_norm_bounded hw (fun n => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have : |p u| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
      nlinarith [abs_nonneg (w n), pow_nonneg (abs_nonneg (p u)) n]
    simpa only [mul_assoc] using hs.hasSum.mul_right (g u)

lemma beta_real (s a : ℝ) (hs : 0 < s) (ha : -1 < a) :
    ∫ x in (0:ℝ)..1, x ^ (s - 1) * (1 - x) ^ a =
      Real.Gamma s * Real.Gamma (a + 1) / Real.Gamma (s + a + 1) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (s:ℂ) ((a + 1 : ℝ) : ℂ)
    (by simpa using hs) (by simp; linarith)
  unfold Complex.betaIntegral at h
  have e : (∫ x in (0:ℝ)..1, (x:ℂ) ^ ((s:ℂ) - 1) * (1 - (x:ℂ)) ^ (((a + 1 : ℝ) : ℂ) - 1)) =
      ((∫ x in (0:ℝ)..1, x ^ (s - 1) * (1 - x) ^ a : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h1 : (0:ℝ) ≤ 1 - x := by linarith [hx.2]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow h1]
    push_cast
    ring_nf
  rw [e, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  rw [show s + a + 1 = s + (a + 1) by ring]
  exact_mod_cast h

lemma integral_Ioo_congr {f g : ℝ → ℝ} (h : ∀ x ∈ Set.Ioo (0:ℝ) 1, f x = g x) :
    ∫ x in (0:ℝ)..1, f x = ∫ x in (0:ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma integral_rpow_01 (r : ℝ) (hr : 0 < r) : ∫ x in (0:ℝ)..1, x ^ (r - 1) = 1 / r := by
  rw [integral_rpow (Or.inl (by linarith))]
  simp [Real.zero_rpow hr.ne']

noncomputable def Bt (a s : ℝ) : ℝ := Real.Gamma s * Real.Gamma (a + 1) / Real.Gamma (s + a + 1)

lemma hasSum_bco_div (a s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    HasSum (fun n => bco a n / (n + s)) (Bt a s) := by
  have h := hasSum_integral_pow_mul (summable_abs_bco a ha) (p := id) (g := fun t => t ^ (s - 1))
    continuous_id (fun u hu => by rw [id, abs_of_nonneg hu.1]; exact hu.2)
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have e1 : ∀ n : ℕ, (∫ u in (0:ℝ)..1, id u ^ n * u ^ (s - 1)) = 1 / (n + s) := by
    intro n
    rw [← integral_rpow_01 (n + s) (by positivity)]
    refine integral_Ioo_congr (fun x hx => ?_)
    rw [id, ← Real.rpow_natCast, ← Real.rpow_add hx.1]
    ring_nf
  have e2 : (∫ u in (0:ℝ)..1, (∑' n, bco a n * id u ^ n) * u ^ (s - 1)) = Bt a s := by
    rw [Bt, ← beta_real s a hs (by linarith)]
    refine integral_Ioo_congr (fun x hx => ?_)
    simp only [id]
    rw [(hasSum_binom a x hx.1.le hx.2).tsum_eq]
    ring
  simp only [e1, e2] at h
  simpa only [mul_one_div] using h

noncomputable def cco (a : ℝ) (n : ℕ) : ℝ :=
  (n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval (-a) * (ascPochhammer ℝ n).eval a *
    ((ascPochhammer ℝ n).eval (a + 1))⁻¹

lemma asc_shift (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a * (a + n) = a * (ascPochhammer ℝ n).eval (a + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    linear_combination (a + n + 1) * ih

lemma cco_eq (a : ℝ) (ha : 0 < a) (n : ℕ) : cco a n = bco a n * (a / (a + n)) := by
  have hC := ascPochhammer_pos n (a + 1) (by linarith)
  have h := asc_shift a n
  have hB : (ascPochhammer ℝ n).eval a = a * (ascPochhammer ℝ n).eval (a + 1) / (a + n) := by
    rw [eq_div_iff (by positivity)]; exact h
  unfold cco bco
  rw [hB]
  field_simp

lemma abs_cco_le (a : ℝ) (ha : 0 < a) (n : ℕ) : |cco a n| ≤ |bco a n| := by
  rw [cco_eq a ha, abs_mul, abs_of_pos (by positivity : 0 < a / (a + n))]
  have : a / (a + n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  nlinarith [abs_nonneg (bco a n)]

lemma gamma_asc (x : ℝ) (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + m) = Real.Gamma x * (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    push_cast
    rw [show x + (m + 1) = (x + m) + 1 by ring, Real.Gamma_add_one (by positivity), ih]
    ring

lemma hF_tsum (a x : ℝ) : ₂F₁ (-a) a (a + 1) x = ∑' n, cco a n * x ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  rfl

lemma coef_id (a e2 : ℝ) (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + 1) ^ 2 * Real.Gamma (2 * a) *
      ((ascPochhammer ℝ m).eval (-a) * (ascPochhammer ℝ m).eval a *
        (ascPochhammer ℝ m).eval (2 * a) /
        ((m ! : ℝ) * Real.Gamma (a + 1 + m) * Real.Gamma (3 * a + 1 + m)) * e2 ^ m) =
      cco a m * e2 ^ m * Bt a (2 * a + m) := by
  have h1 := gamma_asc (a + 1) (by linarith) m
  have h2 := gamma_asc (2 * a) (by linarith) m
  have hC := ascPochhammer_pos m (a + 1) (by linarith)
  have g1 := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1)
  have g3 := Real.Gamma_pos_of_pos (by positivity : 0 < 3 * a + 1 + m)
  unfold Bt cco
  rw [h1, show 2 * a + m + a + 1 = 3 * a + 1 + m by ring, h2]
  have : (m ! : ℝ) ≠ 0 := by positivity
  field_simp

lemma bt_half (a : ℝ) (ha : 0 < a) :
    Bt a a / 2 = Real.Gamma (a + 1) ^ 2 * Real.Gamma (2 * a) / Real.Gamma (2 * a + 1) ^ 2 := by
  unfold Bt
  rw [show a + a + 1 = 2 * a + 1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (by positivity : 2 * a ≠ 0)]
  have g1 := Real.Gamma_pos_of_pos ha
  have g2 := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * a)
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_279065.main := by
  intro d ε hd hε0 hε1
  obtain ⟨a, rfl⟩ : ∃ a, d = 2 * a := ⟨d / 2, by ring⟩
  dsimp only
  rw [show 2 * a / 2 = a by ring, show (2 * a + 2) / 2 = a + 1 by ring,
    show 3 * (2 * a) / 2 + 1 = 3 * a + 1 by ring]
  have ha : 0 < a := by linarith
  set e2 := ε ^ (2:ℕ) with he2
  have he20 : 0 < e2 := by positivity
  have he21 : e2 < 1 := by rw [he2]; nlinarith
  have hc : Summable fun n => |cco a n| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_cco_le a ha) (summable_abs_bco a ha)
  have hpow : ∀ m : ℕ, |e2 ^ m| ≤ 1 := fun m => by
    rw [abs_of_pos (by positivity)]; exact pow_le_one₀ he20.le he21.le
  have hw : Summable fun m => |bco a m * e2 ^ m| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) (summable_abs_bco a ha)
    rw [abs_mul]; nlinarith [abs_nonneg (bco a m), hpow m, abs_nonneg (e2 ^ m)]
  have hce : Summable fun m => cco a m * e2 ^ m := by
    refine Summable.of_norm_bounded hc (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (cco a m), hpow m, abs_nonneg (e2 ^ m)]
  set g : ℝ → ℝ := fun r => r ^ (2 * (2 * a) - 1) * (1 - e2 * r ^ (2:ℕ)) ^ a with hg_def
  have hg : Continuous g :=
    (continuous_id.rpow_const (fun _ => Or.inr (by linarith))).mul
      ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).rpow_const
        (fun _ => Or.inr ha.le))
  have hsq : ∀ u ∈ Set.Icc (0:ℝ) 1, |u ^ 2| ≤ 1 := fun u hu => by
    rw [abs_of_nonneg (sq_nonneg u)]; nlinarith [hu.1, hu.2]
  have S1 := hasSum_integral_pow_mul hc (p := fun r => r ^ 2) (g := g) (continuous_pow 2) hsq
    (hg.intervalIntegrable 0 1)
  rw [show (∫ r in (0:ℝ)..1, r ^ (2 * (2 * a) - 1) * ₂F₁ (-a) a (a + 1) (r ^ (2:ℕ)) *
      (1 - e2 * r ^ (2:ℕ)) ^ a) = ∫ r in (0:ℝ)..1, (∑' n, cco a n * (r ^ 2) ^ n) * g r from by
    congr 1; ext r; rw [hF_tsum]; simp only [hg_def]; ring]
  rw [← S1.tsum_eq]
  -- Step 2
  have S2 : ∀ n : ℕ, HasSum (fun m => bco a m * e2 ^ m * (1 / (2 * (m + n + 2 * a))))
      (∫ r in (0:ℝ)..1, (r ^ 2) ^ n * g r) := by
    intro n
    have h := hasSum_integral_pow_mul hw (p := fun r => r ^ 2)
      (g := fun r => (r ^ 2) ^ n * r ^ (2 * (2 * a) - 1)) (continuous_pow 2) hsq
      (Continuous.intervalIntegrable (show Continuous (fun r : ℝ => (r ^ 2) ^ n * r ^ (2 * (2 * a) - 1)) from
        ((continuous_pow 2).pow n).mul
        (continuous_id.rpow_const (fun _ => Or.inr (by linarith)))) 0 1)
    have e1 : ∀ m : ℕ, (∫ r in (0:ℝ)..1, (r ^ 2) ^ m * ((r ^ 2) ^ n * r ^ (2 * (2 * a) - 1))) =
        1 / (2 * (m + n + 2 * a)) := by
      intro m
      rw [← integral_rpow_01 (2 * (m + n + 2 * a)) (by positivity)]
      refine integral_Ioo_congr (fun x hx => ?_)
      rw [← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
      congr 1; push_cast; ring
    have e2' : (∫ r in (0:ℝ)..1, (∑' m, bco a m * e2 ^ m * (r ^ 2) ^ m) *
        ((r ^ 2) ^ n * r ^ (2 * (2 * a) - 1))) = ∫ r in (0:ℝ)..1, (r ^ 2) ^ n * g r := by
      refine integral_Ioo_congr (fun x hx => ?_)
      have hx2 : e2 * x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      have hb := hasSum_binom a (e2 * x ^ 2) (by positivity) hx2
      rw [show (fun m => bco a m * e2 ^ m * (x ^ 2) ^ m) = fun m => bco a m * (e2 * x ^ 2) ^ m by
        ext m; rw [mul_pow]; ring, hb.tsum_eq]
      simp only [hg_def]; ring
    simp only [e1, e2'] at h
    exact h
  -- Step 3: double sum
  set f : ℕ × ℕ → ℝ := fun p => cco a p.1 * (bco a p.2 * e2 ^ p.2 * (1 / (2 * (p.2 + p.1 + 2 * a))))
    with hf_def
  have hfs : Summable f := by
    have hprod := (summable_mul_of_summable_norm (f := fun n => |cco a n|)
      (g := fun m => |bco a m * e2 ^ m|) (by simpa using hc) (by simpa using hw)).mul_right
      (1 / (2 * (2 * a)))
    refine Summable.of_norm_bounded hprod (fun p => ?_)
    simp only [hf_def, Real.norm_eq_abs]
    have hpos : 0 < 2 * ((p.2:ℝ) + p.1 + 2 * a) := by positivity
    have hle : 1 / (2 * ((p.2:ℝ) + p.1 + 2 * a)) ≤ 1 / (2 * (2 * a)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [(p.1.cast_nonneg : (0:ℝ) ≤ p.1),
        (p.2.cast_nonneg : (0:ℝ) ≤ p.2)])
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * ((p.2:ℝ) + p.1 + 2 * a)))]
    have := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (abs_nonneg (cco a p.1)) (abs_nonneg (bco a p.2 * e2 ^ p.2)))
    linarith [this]
  have hJ : ∀ n, cco a n * (∫ r in (0:ℝ)..1, (r ^ 2) ^ n * g r) = ∑' m, f (n, m) := by
    intro n
    rw [← (S2 n).tsum_eq, ← tsum_mul_left]
  simp_rw [hJ]
  rw [← hfs.tsum_comm]
  have hinner : ∀ m : ℕ, ∑' n, f (n, m) =
      cco a m * e2 ^ m * (Bt a a / 2) - cco a m * e2 ^ m * Bt a (2 * a + m) / 2 := by
    intro m
    have h := ((hasSum_bco_div a a ha ha).sub
      (hasSum_bco_div a (2 * a + m) ha (by positivity))).mul_left
        (bco a m * e2 ^ m / 2 * (a / (a + m)))
    rw [show cco a m * e2 ^ m * (Bt a a / 2) - cco a m * e2 ^ m * Bt a (2 * a + m) / 2 =
      bco a m * e2 ^ m / 2 * (a / (a + m)) * (Bt a a - Bt a (2 * a + m)) by
        rw [cco_eq a ha]; ring]
    rw [← h.tsum_eq]
    congr 1; ext n
    simp only [hf_def]
    rw [cco_eq a ha]
    have : (0:ℝ) < a + m := by positivity
    have : (0:ℝ) < n + a := by positivity
    have : (0:ℝ) < n + (2 * a + m) := by positivity
    have : (0:ℝ) < a + n := by positivity
    have : (0:ℝ) < m + n + 2 * a := by positivity
    field_simp
    ring
  have hPQ : Summable fun m => ∑' n, f (n, m) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hfs).prod
  simp_rw [hinner] at hPQ ⊢
  have hP : Summable fun m : ℕ => cco a m * e2 ^ m * (Bt a a / 2) := hce.mul_right _
  have hQ : Summable fun m : ℕ => cco a m * e2 ^ m * Bt a (2 * a + m) / 2 := by
    exact (hP.sub hPQ).congr (fun m => by ring)
  rw [hP.tsum_sub hQ, tsum_mul_right]
  have hR : Real.Gamma (a + 1) ^ 2 * Real.Gamma (2 * a) *
      OMA.S_mo_279065.regThree (-a) a (2 * a) (a + 1) (3 * a + 1) e2 =
      ∑' m : ℕ, cco a m * e2 ^ m * Bt a (2 * a + m) := by
    rw [OMA.S_mo_279065.regThree, ← tsum_mul_left]
    congr 1; ext m
    exact coef_id a e2 ha m
  have hSQ : ∑' m : ℕ, cco a m * e2 ^ m * Bt a (2 * a + m) / 2 =
      (∑' m : ℕ, cco a m * e2 ^ m * Bt a (2 * a + m)) / 2 := by
    simp_rw [div_eq_mul_inv]; rw [tsum_mul_right]
  rw [hSQ, ← hR, hF_tsum a e2, bt_half a ha]
  have g := (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * a + 1)).ne'
  field_simp
  ring
