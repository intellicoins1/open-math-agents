import OMAStatements.S_mo_244746

open Polynomial Set MeasureTheory SignType
open scoped Polynomial

namespace OMA.MO244746

theorem node_le {n : ℕ} {x : ℕ → ℝ} (hx : ∀ i < n, x i < x (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hx j (by omega)).le

theorem sign_step {s u : SignType} (hs : s ≠ 0) (hu : u ≠ 0) :
    s * (if s = u then 1 else -1) = u := by
  cases s <;> cases u <;> simp_all

-- Add a root at each new node. Its parity determines whether the sign changes.
theorem sign_polynomial (n : ℕ) (x : ℕ → ℝ) (s : ℕ → SignType)
    (hx : ∀ i < n, x i < x (i + 1)) (hs : ∀ i, s i ≠ 0) :
    ∃ w : ℝ[X],
      (∀ t, w.eval t = 0 ↔ ∃ j ≤ n, t = x j) ∧
      (∀ i < n, ∀ t ∈ Ioo (x i) (x (i + 1)), sign (w.eval t) = s i) ∧
      (∀ t > x n, sign (w.eval t) = s n) := by
  classical
  induction n with
  | zero =>
    have hs' : sign (s 0 : ℝ) = s 0 := by
      generalize s 0 = z
      cases z <;> norm_num [SignType.cast, SignType.zero_eq_zero, SignType.pos_eq_one,
        SignType.neg_eq_neg_one, sign_apply]
    have hne : (s 0 : ℝ) ≠ 0 := by
      intro h
      rw [h, sign_zero] at hs'
      exact hs 0 hs'.symm
    refine ⟨C (s 0 : ℝ) * (X - C (x 0)), ?_, ?_, ?_⟩
    · intro t
      simp only [eval_mul, eval_C, eval_sub, eval_X, mul_eq_zero, sub_eq_zero,
        Nat.le_zero, exists_eq_left]
      simp [hne]
    · omega
    · intro t ht
      simp [sign_mul, hs', sign_eq_one_iff.mpr (sub_pos.mpr ht)]
  | succ n ih =>
    obtain ⟨w, hw, hwI, hwR⟩ := ih (fun i hi => hx i (by omega))
    let q : ℝ[X] := C (x (n + 1)) - X
    let k : ℕ := if s n = s (n + 1) then 2 else 1
    have hk : k ≠ 0 := by dsimp [k]; split <;> decide
    refine ⟨w * q ^ k, ?_, ?_, ?_⟩
    · intro t
      have hpow (z : ℝ) : z ^ k = 0 ↔ z = 0 :=
        pow_eq_zero_iff'.trans (and_iff_left hk)
      simp only [eval_mul, eval_pow, mul_eq_zero, hpow,
        q, eval_sub, eval_C, eval_X, sub_eq_zero, hw]
      constructor
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, by omega, h⟩
        · exact ⟨n + 1, le_rfl, h.symm⟩
      · rintro ⟨j, hj, h⟩
        by_cases hj' : j ≤ n
        · exact Or.inl ⟨j, hj', h⟩
        · have he : j = n + 1 := by omega
          exact Or.inr (he ▸ h.symm)
    · intro i hi t ht
      have ht' : t < x (n + 1) :=
        ht.2.trans_le (node_le hx (by omega) le_rfl)
      have hq : 0 < q.eval t := by simpa [q] using sub_pos.mpr ht'
      have hq' := sign_eq_one_iff.mpr (pow_pos hq k)
      simp only [eval_mul, eval_pow, sign_mul, hq', mul_one]
      by_cases hi' : i < n
      · exact hwI i hi' t ht
      · have he : i = n := by omega
        subst i
        exact hwR t ht.1
    · intro t ht
      have hq : q.eval t < 0 := by simpa [q] using sub_neg.mpr ht
      have hq' : sign ((q.eval t) ^ k) = if s n = s (n + 1) then 1 else -1 := by
        by_cases h : s n = s (n + 1)
        · simpa [k, h] using sign_eq_one_iff.mpr (sq_pos_of_neg hq)
        · simpa [k, h] using sign_eq_neg_one_iff.mpr hq
      simp only [eval_mul, eval_pow, sign_mul, hq',
        hwR t ((hx n (by omega)).trans ht)]
      exact sign_step (hs n) (hs (n + 1))

theorem positive_in_convex_of_dense {n : ℕ} {S : Set (Fin n → ℝ)} (hS : Convex ℝ S)
    (hcl : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → c ∈ closure S)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) : c ∈ S := by
  let U : Set (Fin n → ℝ) := {d | ∀ i, 0 < d i}
  have hU : IsOpen U := by
    rw [show U = ⋂ i : Fin n, {d : Fin n → ℝ | 0 < d i} from by
      ext d
      simp [U]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hUS : U ⊆ closure S := fun d hd => hcl d hd
  have hSpan : affineSpan ℝ S = ⊤ := by
    have hCS : closure S ⊆ (affineSpan ℝ S : Set (Fin n → ℝ)) :=
      closure_minimal (subset_affineSpan ℝ S) (affineSpan ℝ S).closed_of_finiteDimensional
    apply top_unique
    rw [← hU.affineSpan_eq_top ⟨c, hc⟩]
    exact affineSpan_le_of_subset_coe (hUS.trans hCS)
  have hInt := (hS.interior_nonempty_iff_affineSpan_eq_top).mpr hSpan
  have hcU : c ∈ interior U := by
    rw [hU.interior_eq]
    exact hc
  have h := interior_mono hUS hcU
  rw [hS.interior_closure_eq_interior_of_nonempty_interior hInt] at h
  exact interior_subset h

-- A normalized bump on each interval sets its integral independently.
theorem continuous_moments {n : ℕ} (x : ℕ → ℝ) (w : ℝ → ℝ)
    (hx : ∀ i < n, x i < x (i + 1))
    (hw : ∀ i < n, ∀ t ∈ Ioo (x i) (x (i + 1)), 0 < w t)
    (hwc : Continuous w) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, 0 ≤ g t) ∧
      ∀ i : Fin n, (∫ t in x i..x (i + 1), w t * g t) = c i := by
  classical
  let b (i : Fin n) (t : ℝ) := max 0 ((t - x i) * (x (i + 1) - t))
  have hb (i : Fin n) : Continuous (b i) := by dsimp [b]; fun_prop
  have hb0 (i : Fin n) (t : ℝ) : 0 ≤ b i t := le_max_left _ _
  let m (i : Fin n) := ∫ t in x i..x (i + 1), w t * b i t
  have hm (i : Fin n) : 0 < m i := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hwc.mul (hb i)).intervalIntegrable _ _) _ (hx i i.isLt)
    intro t ht
    exact mul_pos (hw i i.isLt t ht)
      ((mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).trans_le (le_max_right _ _))
  let g (t : ℝ) := ∑ j : Fin n, (c j / m j) * b j t
  refine ⟨g, continuous_finsetSum _ (fun j _ => continuous_const.mul (hb j)), ?_, ?_⟩
  · intro t
    exact Finset.sum_nonneg (fun j _ =>
      mul_nonneg (div_nonneg (hc j).le (hm j).le) (hb0 j t))
  · intro i
    have hi := (hx i i.isLt).le
    have heq : EqOn (fun t => w t * g t) (fun t => (c i / m i) * (w t * b i t))
        (uIcc (x i) (x (i + 1))) := by
      rw [uIcc_of_le hi]
      intro t ht
      have hsingle : g t = (c i / m i) * b i t := by
        dsimp [g]
        apply Finset.sum_eq_single i
        · intro j _ hji
          suffices b j t = 0 by rw [this, mul_zero]
          rcases lt_or_gt_of_ne hji with hij | hij
          · have hleft : x (j + 1) ≤ t :=
              (node_le hx (show (j : ℕ) + 1 ≤ (i : ℕ) from by omega)
                (Nat.le_of_lt i.isLt)).trans ht.1
            have hleft' : x j ≤ t := (hx j j.isLt).le.trans hleft
            exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos
              (sub_nonneg.mpr hleft') (sub_nonpos.mpr hleft))
          · have hright : t ≤ x j :=
              ht.2.trans (node_le hx (show (i : ℕ) + 1 ≤ (j : ℕ) from by omega)
                (Nat.le_of_lt j.isLt))
            have hright' : t ≤ x (j + 1) := hright.trans (hx j j.isLt).le
            exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr hright) (sub_nonneg.mpr hright'))
        · simp
      simp only [hsingle]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
    exact div_mul_cancel₀ _ (hm i).ne'

-- Positive polynomial moments form a convex set dense in the positive orthant.
theorem polynomial_moments {n : ℕ} (x : ℕ → ℝ) (w : ℝ → ℝ)
    (hx : ∀ i < n, x i < x (i + 1)) (hwc : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hw : ∀ i < n, ∀ t ∈ Ioo (x i) (x (i + 1)), 0 < w t)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ r : ℝ[X], (∀ t ∈ Icc (x 0) (x n), 0 < r.eval t) ∧
      ∀ i : Fin n, (∫ t in x i..x (i + 1), w t * r.eval t) = c i := by
  classical
  let M (f : ℝ → ℝ) (i : Fin n) := ∫ t in x i..x (i + 1), w t * f t
  let S : Set (Fin n → ℝ) :=
    {d | ∃ r : ℝ[X], (∀ t ∈ Icc (x 0) (x n), 0 < r.eval t) ∧ M r.eval = d}
  have hS : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    obtain ⟨p, hp, rfl⟩ := hu
    obtain ⟨q, hq, rfl⟩ := hv
    refine ⟨C a * p + C b * q, ?_, ?_⟩
    · intro t ht
      simp only [eval_add, eval_mul, eval_C]
      rcases ha.eq_or_lt with h | h
      · have hb' : b = 1 := by linarith
        simp [← h, hb', hq t ht]
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hp t ht)) (mul_nonneg hb (hq t ht).le)
    · ext i
      have e : (fun t => w t * (C a * p + C b * q).eval t) =
          fun t => a * (w t * p.eval t) + b * (w t * q.eval t) := by
        funext t
        simp only [eval_add, eval_mul, eval_C]
        ring
      change (∫ t in x i..x (i + 1), w t * (C a * p + C b * q).eval t) =
        a * M p.eval i + b * M q.eval i
      have hpi : IntervalIntegrable (fun t => a * (w t * p.eval t)) volume
          (x i) (x (i + 1)) :=
        (continuous_const.mul (hwc.mul p.continuous)).intervalIntegrable _ _
      have hqi : IntervalIntegrable (fun t => b * (w t * q.eval t)) volume
          (x i) (x (i + 1)) :=
        (continuous_const.mul (hwc.mul q.continuous)).intervalIntegrable _ _
      rw [e, intervalIntegral.integral_add hpi hqi,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcl (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) : d ∈ closure S := by
    obtain ⟨g, hgc, hg0, hg⟩ := continuous_moments x w hx hw hwc d hd
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let v (i : Fin n) := ∫ t in x i..x (i + 1), w t
    have hv (i : Fin n) : 0 ≤ v i :=
      intervalIntegral.integral_nonneg_of_forall (hx i i.isLt).le hw0
    let B : ℝ := 1 + ∑ i : Fin n, v i
    have hB : 0 < B := by
      dsimp [B]
      exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hv i)
    have hvB (i : Fin n) : v i ≤ B := by
      have h := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
      dsimp [B]
      linarith
    let δ := (ε / 2) / (2 * B)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn
      (x 0) (x n) g hgc.continuousOn δ hδ
    let r : ℝ[X] := p + C δ
    have hr (t : ℝ) : r.eval t = p.eval t + δ := by simp [r]
    refine ⟨M r.eval, ⟨r, ?_, rfl⟩, ?_⟩
    · intro t ht
      have hl := (abs_lt.mp (hp t ht)).1
      rw [hr]
      linarith [hg0 t]
    · rw [dist_eq_norm]
      apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 ≤ ε / 2 by positivity)).mpr ?_)
        (by linarith)
      intro i
      have hi := (hx i i.isLt).le
      have hK : Icc (x i) (x (i + 1)) ⊆ Icc (x 0) (x n) :=
        Icc_subset_Icc (node_le hx (Nat.zero_le _) (Nat.le_of_lt i.isLt))
          (node_le hx (Nat.succ_le_of_lt i.isLt) le_rfl)
      have hgi : IntervalIntegrable (fun t => w t * g t) volume (x i) (x (i + 1)) :=
        (hwc.mul hgc).intervalIntegrable _ _
      have hri : IntervalIntegrable (fun t => w t * r.eval t) volume (x i) (x (i + 1)) :=
        (hwc.mul r.continuous).intervalIntegrable _ _
      have hδi : IntervalIntegrable (fun t => (2 * δ) * w t) volume (x i) (x (i + 1)) :=
        (continuous_const.mul hwc).intervalIntegrable _ _
      have hlow : d i ≤ M r.eval i := by
        rw [← hg i]
        exact intervalIntegral.integral_mono_on hi hgi hri (fun t ht => by
          apply mul_le_mul_of_nonneg_left _ (hw0 t)
          have hl := (abs_lt.mp (hp t (hK ht))).1
          change g t ≤ r.eval t
          rw [hr]
          linarith)
      have hup : M r.eval i ≤ d i + (2 * δ) * v i := by
        rw [← hg i, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hgi hδi]
        apply intervalIntegral.integral_mono_on hi hri (hgi.add hδi)
        intro t ht
        have h := (abs_lt.mp (hp t (hK ht))).2
        have h' : r.eval t ≤ g t + 2 * δ := by rw [hr]; linarith
        calc
          w t * r.eval t ≤ w t * (g t + 2 * δ) := mul_le_mul_of_nonneg_left h' (hw0 t)
          _ = w t * g t + (2 * δ) * w t := by ring
      have hBδ : (2 * δ) * B = ε / 2 := by
        calc
          (2 * δ) * B = δ * (2 * B) := by ring
          _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
      have he : M r.eval i - d i ≤ ε / 2 := by
        calc
          M r.eval i - d i ≤ (2 * δ) * v i := by linarith
          _ ≤ (2 * δ) * B := mul_le_mul_of_nonneg_left (hvB i) (by positivity)
          _ = ε / 2 := hBδ
      change ‖d i - M r.eval i‖ ≤ ε / 2
      rwa [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlow), neg_sub]
  obtain ⟨r, hr, hm⟩ := positive_in_convex_of_dense hS hcl c hc
  exact ⟨r, hr, congrFun hm⟩

theorem exists_antiderivative (q : ℝ[X]) : ∃ p : ℝ[X], p.derivative = q := by
  refine ⟨∑ j ∈ q.support, monomial (j + 1) (q.coeff j / ((j : ℝ) + 1)), ?_⟩
  rw [derivative_sum]
  calc
    _ = ∑ j ∈ q.support, monomial j (q.coeff j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]
    _ = q := q.sum_monomial_eq

end OMA.MO244746

open OMA.MO244746

theorem OMA.solution : type_of% @OMA.S_mo_244746.main := by
  intro n x y hx hy
  classical
  let Δ (i : ℕ) := y (i + 1) - y i
  have hΔ (i : ℕ) (hi : i < n) : Δ i ≠ 0 := by
    intro h
    have he := hy (i + 1) i (by omega) (by omega) (sub_eq_zero.mp h)
    omega
  let s (i : ℕ) : SignType := if Δ i = 0 then 1 else sign (Δ i)
  have hs (i : ℕ) : s i ≠ 0 := by
    by_cases h : Δ i = 0 <;> simp [s, h]
  obtain ⟨w, hw, hwI, _⟩ := sign_polynomial n x s hx hs
  have hwp (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ∈ Ioo (x i) (x (i + 1))) :
      0 < |w.eval t| := by
    apply abs_pos.mpr
    intro h
    have he := hwI i hi t ht
    exact hs i (by simpa [h] using he.symm)
  let c (i : Fin n) := |Δ i|
  obtain ⟨r, hr, hM⟩ := polynomial_moments x (fun t => |w.eval t|) hx w.continuous.abs
    (fun _ => abs_nonneg _) hwp c (fun i => abs_pos.mpr (hΔ i i.isLt))
  let q := w * r
  obtain ⟨p₀, hp₀⟩ := exists_antiderivative q
  let p := p₀ + C (y 0 - p₀.eval (x 0))
  have hp : p.derivative = q := by simp [p, hp₀]
  have hdiff (i : ℕ) (hi : i < n) : p.eval (x (i + 1)) - p.eval (x i) = Δ i := by
    calc
      p.eval (x (i + 1)) - p.eval (x i) = ∫ t in x i..x (i + 1), q.eval t := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => by simpa only [hp] using p.hasDerivAt t)
          (q.continuous.intervalIntegrable _ _)
      _ = ∫ t in x i..x (i + 1), (s i : ℝ) * (|w.eval t| * r.eval t) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (hx i hi).le
        intro t ht
        have h : (s i : ℝ) * |w.eval t| = w.eval t := by
          rw [← hwI i hi t ht]
          exact sign_mul_abs _
        simp only [q, eval_mul, ← mul_assoc, h]
      _ = Δ i := by
        rw [intervalIntegral.integral_const_mul, hM ⟨i, hi⟩]
        simp [s, c, hΔ i hi]
  have hvalues (i : ℕ) (hi : i ≤ n) : p.eval (x i) = y i := by
    induction i with
    | zero => simp [p]
    | succ i ih =>
      have h := hdiff i (by omega)
      rw [ih (by omega)] at h
      dsimp [Δ] at h
      linarith
  have hzeros (t : ℝ) (ht : t ∈ Icc (x 0) (x n)) :
      p.derivative.eval t = 0 ↔ ∃ i ≤ n, t = x i := by
    simpa [hp, q, (hr t ht).ne'] using hw t
  refine ⟨p, ?_, fun t hl hu => hzeros t ⟨hl.le, hu.le⟩⟩
  intro i hi
  exact ⟨hvalues i hi,
    (hzeros (x i) ⟨node_le hx (Nat.zero_le i) hi, node_le hx hi le_rfl⟩).mpr
      ⟨i, hi, rfl⟩⟩
