import OMAStatements.S_mo_302001

namespace OMA.MO302001

open Filter Polynomial
open OMA.S_mo_302001 (rho)
open scoped ENNReal Matrix.Norms.Operator NNReal Topology

lemma rho_le_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ≥0) :
    rho A ≤ (r : ENNReal) ↔
      ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖z‖₊ ≤ r := by
  simp [rho, spectralRadius, iSup_le_iff]

lemma rho_mem_lt_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : rho A < 1)
    {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : ‖z‖ < 1 := by
  have hb : (‖z‖₊ : ENNReal) ≤ rho A := by
    unfold rho spectralRadius
    exact le_iSup₂ (f := fun k _ => (‖k‖₊ : ENNReal)) z hz
  exact ENNReal.coe_lt_one_iff.mp (hb.trans_lt h)

lemma rho_lt_one_of_norm {n : ℕ} [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖z‖ < 1) : rho A < 1 :=
  spectrum.spectralRadius_lt_of_forall_lt_of_nonempty
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (A.map (algebraMap ℝ ℂ))) h

lemma complexify_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X]) :
    (aeval A p).map (algebraMap ℝ ℂ) =
      aeval (A.map (algebraMap ℝ ℂ)) (p.map (algebraMap ℝ ℂ)) := by
  change (algebraMap ℝ ℂ).mapMatrix (aeval A p) =
    aeval ((algebraMap ℝ ℂ).mapMatrix A) (p.map (algebraMap ℝ ℂ))
  apply Polynomial.map_aeval_eq_aeval_map
  ext r i j
  simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

-- Strip the zero roots of the characteristic polynomial of p(A). The remaining
-- polynomial gives an inverse of p on the eigenvalues where p does not vanish.
lemma exists_stable_polynomial_path {n : ℕ} [Nonempty (Fin n)]
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : rho A ≤ 1) (hB : rho B < 1) :
    ∃ q : ℝ[X], ∀ t : ℝ, 0 < t → t < 1 →
      rho (A - (t • aeval A q) * aeval A B.charpoly) < 1 := by
  let p := B.charpoly
  let c := (aeval A p).charpoly
  obtain ⟨g, hcg, hgn⟩ := c.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    ((Matrix.charpoly_monic _).ne_zero) 0
  have hg0 : g.coeff 0 ≠ 0 := by
    simpa only [map_zero, sub_zero, X_dvd_iff] using hgn
  let h : ℝ[X] := 1 - C (g.coeff 0)⁻¹ * g
  have hh0 : h.coeff 0 = 0 := by
    simp [h, mul_coeff_zero, hg0]
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr hh0
  refine ⟨X * q.comp p, ?_⟩
  intro t ht0 ht1
  let f : ℝ[X] := X - C t * (X * q.comp p) * p
  have hf : aeval A f = A - (t • aeval A (X * q.comp p)) * aeval A p := by
    simp [f, Algebra.smul_def]
  change rho (A - (t • aeval A (X * q.comp p)) * aeval A p) < 1
  rw [← hf]
  apply rho_lt_one_of_norm
  intro w hw
  rw [complexify_aeval, spectrum.map_polynomial_aeval_of_nonempty _ _
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  change ‖(f.map (algebraMap ℝ ℂ)).eval z‖ < 1
  rw [eval_map_algebraMap]
  have hzn : ‖z‖ ≤ 1 := (rho_le_iff A 1).mp (by simpa using hA) z hz
  have hfz : aeval z f = z - (t : ℂ) * (z * aeval (aeval z p : ℂ) q) * aeval z p := by
    simp [f, aeval_comp]
  rw [hfz]
  by_cases hz0 : aeval z p = 0
  · simp only [hz0, mul_zero, sub_zero]
    apply rho_mem_lt_one B hB
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot.def, Matrix.charpoly_map,
      eval_map_algebraMap]
    exact hz0
  · have hzC : (aeval z p : ℂ) ∈ spectrum ℂ ((aeval A p).map (algebraMap ℝ ℂ)) := by
      rw [complexify_aeval]
      exact spectrum.subset_polynomial_aeval _ _ ⟨z, hz, (eval_map_algebraMap p z)⟩
    have hzcp : aeval (aeval z p : ℂ) c = 0 := by
      simpa only [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot.def,
        Matrix.charpoly_map, eval_map_algebraMap, c] using hzC
    have hgz : aeval (aeval z p : ℂ) g = 0 := by
      rw [hcg] at hzcp
      have he : (aeval z p : ℂ) ^ c.rootMultiplicity 0 * aeval (aeval z p : ℂ) g = 0 := by
        simpa using hzcp
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hz0)
    have hqz : aeval z p * aeval (aeval z p : ℂ) q = 1 := by
      have he := congrArg (fun s : ℝ[X] => aeval (aeval z p : ℂ) s) hq
      simpa [h, hgz] using he.symm
    have he : z - (t : ℂ) * (z * aeval (aeval z p : ℂ) q) * aeval z p = (1 - (t : ℂ)) * z := by
      calc
        _ = z - (t : ℂ) * z * (aeval z p * aeval (aeval z p : ℂ) q) := by ring
        _ = _ := by rw [hqz]; ring
    rw [he, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht1)]
    calc
      _ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hzn (by linarith)
      _ < 1 := by linarith

-- A telescoping polynomial identity for left and right matrix multiplication.
lemma exists_sylvester {n : ℕ} (p : ℝ[X])
    (B D W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hB : Continuous B) (hD : Continuous D) (hW : Continuous W) :
    ∃ V : ℝ → Matrix (Fin n) (Fin n) ℝ, Continuous V ∧
      (∀ t, B t * V t - V t * D t = aeval (B t) p * W t - W t * aeval (D t) p) ∧
      (∀ t, W t = 0 → V t = 0) ∧
      (∀ t Z, Commute Z (B t) → Commute Z (D t) → Commute Z (W t) → Commute Z (V t)) := by
  have hpow (k : ℕ) :
      ∃ V : ℝ → Matrix (Fin n) (Fin n) ℝ, Continuous V ∧
        (∀ t, B t * V t - V t * D t = (B t)^k * W t - W t * (D t)^k) ∧
        (∀ t, W t = 0 → V t = 0) ∧
        (∀ t Z, Commute Z (B t) → Commute Z (D t) → Commute Z (W t) → Commute Z (V t)) := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0, continuous_const, ?_, fun _ _ => rfl, fun _ _ _ _ _ => Commute.zero_right _⟩
      simp
    | succ k ih =>
      obtain ⟨V, hV, he, hz, hc⟩ := ih
      refine ⟨fun t => B t * V t + W t * D t ^ k, (hB.mul hV).add (hW.mul (hD.pow k)), ?_, ?_, ?_⟩
      · intro t
        calc
          _ = B t * (B t * V t - V t * D t) +
              B t * W t * D t ^ k - W t * (D t ^ k * D t) := by noncomm_ring
          _ = _ := by
            rw [he, pow_succ', pow_succ]
            noncomm_ring
      · intro t ht
        simp [ht, hz t ht]
      · intro t Z hZB hZD hZW
        exact (hZB.mul_right (hc t Z hZB hZD hZW)).add_right (hZW.mul_right (hZD.pow_right k))
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨V, hV, heV, hzV, hcV⟩ := hp
    obtain ⟨U, hU, heU, hzU, hcU⟩ := hq
    refine ⟨fun t => V t + U t, hV.add hU, ?_, ?_, ?_⟩
    · intro t
      calc
        _ = (B t * V t - V t * D t) + (B t * U t - U t * D t) := by noncomm_ring
        _ = _ := by rw [heV, heU, map_add, map_add]; noncomm_ring
    · intro t ht
      simp [hzV t ht, hzU t ht]
    · intro t Z hZB hZD hZW
      exact (hcV t Z hZB hZD hZW).add_right (hcU t Z hZB hZD hZW)
  | monomial k a =>
    obtain ⟨V, hV, he, hz, hc⟩ := hpow k
    refine ⟨fun t => a • V t, hV.const_smul a, ?_, ?_, ?_⟩
    · intro t
      simpa only [aeval_monomial, ← Algebra.smul_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub] using
        congrArg (fun x : Matrix (Fin n) (Fin n) ℝ => a • x) (he t)
    · intro t ht
      simp [hz t ht]
    · intro t Z hZB hZD hZW
      change Z * (a • V t) = (a • V t) * Z
      rw [Matrix.mul_smul, Matrix.smul_mul, (hc t Z hZB hZD hZW).eq]

-- Factor p(D) as p(A)Q and use the telescoping identity to construct a
-- conjugating matrix equal to the identity at t = 0.
lemma exists_feedback_path {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (q : ℝ[X]) :
    ∃ U : ℝ → Matrix (Fin m) (Fin n) ℝ, ContinuousAt U 0 ∧ U 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, (A - N * U t).charpoly =
        (A - (t • aeval A q) * aeval A (A - N * K).charpoly).charpoly := by
  let B := A - N * K
  let p := B.charpoly
  let P := aeval A p
  let E := aeval A q
  let W : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => t • E
  let D : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => A - W t * P
  have hW : Continuous W := continuous_id.smul continuous_const
  have hD : Continuous D := continuous_const.sub (hW.mul continuous_const)
  have hAP : Commute A P := by
    simpa only [aeval_X] using (Commute.all (X : ℝ[X]) p).map (aeval A)
  have hAE : Commute A E := by
    simpa only [aeval_X] using (Commute.all (X : ℝ[X]) q).map (aeval A)
  have hPE : Commute P E := (Commute.all p q).map (aeval A)
  have hAW (t : ℝ) : Commute A (W t) := by
    change A * (t • E) = (t • E) * A
    rw [Matrix.mul_smul, Matrix.smul_mul, hAE.eq]
  have hPW (t : ℝ) : Commute P (W t) := by
    change P * (t • E) = (t • E) * P
    rw [Matrix.mul_smul, Matrix.smul_mul, hPE.eq]
  have hAD (t : ℝ) : Commute A (D t) :=
    (Commute.refl A).sub_right ((hAW t).mul_right hAP)
  have hW0 : W 0 = 0 := zero_smul _ _
  obtain ⟨S, hS, hSe, _, hSc⟩ := exists_sylvester p (fun _ => A) D (fun _ => 1)
    continuous_const hD continuous_const
  have hSp (t : ℝ) : A * S t - S t * D t = P - aeval (D t) p := by simpa using hSe t
  have hDS (t : ℝ) : Commute (D t) (S t) :=
    hSc t (D t) (hAD t).symm (Commute.refl _) (Commute.one_right _)
  let Q : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => 1 - W t * S t
  have hQ : Continuous Q := continuous_const.sub (hW.mul hS)
  have hQ0 : Q 0 = 1 := by simp [Q, hW0]
  have hWD (t : ℝ) : Commute (W t) (D t) :=
    (hAW t).symm.sub_right ((Commute.refl _).mul_right (hPW t).symm)
  have hDQ (t : ℝ) : Commute (D t) (Q t) :=
    (Commute.one_right _).sub_right ((hWD t).symm.mul_right (hDS t))
  have hfactor (t : ℝ) : aeval (D t) p = P * Q t := by
    calc
      _ = P - (A * S t - S t * D t) := by rw [hSp]; abel
      _ = P - W t * P * S t := by
        rw [← (hDS t).eq]
        dsimp [D]
        noncomm_ring
      _ = _ := by
        change P - W t * P * S t = P * (1 - W t * S t)
        rw [mul_sub, mul_one, ← mul_assoc, (hPW t).eq]
  obtain ⟨V, hV, hVe, hVz, _⟩ := exists_sylvester p (fun _ => B) D W
    continuous_const hD hW
  have hVp (t : ℝ) : B * V t - V t * D t = -(W t * (P * Q t)) := by
    rw [hVe t, show aeval B p = 0 from B.aeval_self_charpoly, hfactor]
    simp
  let T : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => Q t + V t
  have hT : Continuous T := hQ.add hV
  have hT0 : T 0 = 1 := by simp [T, hQ0, hVz 0 hW0]
  have hTe (t : ℝ) : B * T t - T t * D t = (B - A) * Q t := by
    change B * (Q t + V t) - (Q t + V t) * D t = _
    calc
      _ = (B - A) * Q t + (A * Q t - Q t * D t) + (B * V t - V t * D t) := by
        noncomm_ring
      _ = _ := by
        rw [hVp, ← (hDQ t).eq]
        dsimp [D]
        noncomm_ring
  let U : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t => K - K * (Q t * (T t)⁻¹)
  have hInv : ContinuousAt (Inv.inv : Matrix (Fin n) (Fin n) ℝ → _) (1 : Matrix (Fin n) (Fin n) ℝ) :=
    continuousAt_matrix_inv _ (by
      rw [Matrix.det_one]
      simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)))
  have hTi : ContinuousAt (fun t => (T t)⁻¹) 0 :=
    (hT0.symm ▸ hInv).comp hT.continuousAt
  have hk : Continuous (fun F : Matrix (Fin n) (Fin n) ℝ => K * F) :=
    continuous_const.matrix_mul continuous_id
  have hU : ContinuousAt U 0 :=
    continuousAt_const.sub (hk.continuousAt.comp (hQ.continuousAt.mul hTi))
  refine ⟨U, hU, by simp [U, hT0, hQ0], ?_⟩
  have hdet : ∀ᶠ t in 𝓝 0, (T t).det ≠ 0 :=
    hT.matrix_det.continuousAt.eventually_ne (by simp [hT0])
  filter_upwards [hdet] with t ht
  have hu : IsUnit (T t).det := isUnit_iff_ne_zero.mpr ht
  have hTu : (A - N * U t) * T t = T t * D t := by
    have he : A - N * U t = B + ((N * K) * Q t) * (T t)⁻¹ := by
      dsimp [U, B]
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc]
      abel
    rw [he, add_mul, mul_assoc ((N * K) * Q t), Matrix.nonsing_inv_mul _ hu, mul_one]
    have hBA : B - A = -(N * K) := by dsimp [B]; abel
    have he' := hTe t
    rw [hBA, neg_mul] at he'
    calc
      _ = (B * T t - T t * D t + (N * K) * Q t) + T t * D t := by abel
      _ = _ := by rw [he']; simp
  have hconj : A - N * U t = (T t * D t) * (T t)⁻¹ := by
    rw [← hTu, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  change (A - N * U t).charpoly = (D t).charpoly
  rw [hconj, Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]


lemma rho_eq_of_charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : A.charpoly = B.charpoly) : rho A = rho B := by
  have he : spectrum ℂ (A.map (algebraMap ℝ ℂ)) =
      spectrum ℂ (B.map (algebraMap ℝ ℂ)) := by
    ext z
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, h]
  simp only [rho, spectralRadius, he]

-- The factors of the characteristic polynomial give a uniform lower bound outside the disk.
lemma pow_sub_one_le_norm_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : 1 < ‖z‖) (hA : ∀ w ∈ spectrum ℂ A, ‖w‖ ≤ 1) :
    (‖z‖ - 1) ^ n ≤ ‖A.charpoly.eval z‖ := by
  have hmult (s : Multiset ℂ) (hs : ∀ w ∈ s, ‖w‖ ≤ 1) :
      (‖z‖ - 1) ^ s.card ≤ ‖(s.map (z - ·)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul
        ((sub_le_sub_left (hs w (Multiset.mem_cons_self _ _)) _).trans (norm_sub_norm_le z w))
        (ih (fun v hv => hs v (Multiset.mem_cons_of_mem hv)))
        (pow_nonneg (sub_nonneg.mpr hz.le) _)
        (norm_nonneg _)
  have hsplit := IsAlgClosed.splits A.charpoly
  rw [hsplit.eval_eq_prod_roots_of_monic (Matrix.charpoly_monic _) z]
  have hcard : A.charpoly.roots.card = n :=
    hsplit.natDegree_eq_card_roots.symm.trans (by simp)
  have hb := hmult A.charpoly.roots fun w hw => hA w
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (isRoot_of_mem_roots hw))
  simpa only [hcard] using hb

lemma closure_stable_subset {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) :
    closure {Y : Matrix (Fin m) (Fin n) ℝ | rho (M - N * Y) < 1} ⊆
      {Y : Matrix (Fin m) (Fin n) ℝ | rho (M - N * Y) ≤ 1} := by
  intro X hX
  change rho (M - N * X) ≤ (↑(1 : ℝ≥0) : ENNReal)
  apply (rho_le_iff _ 1).mpr
  intro z hz
  by_contra! hz'
  have hz'' : 1 < ‖z‖ := hz'
  let A : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun Y => (M - N * Y).map (algebraMap ℝ ℂ)
  have hraw : Continuous (fun Y : Matrix (Fin m) (Fin n) ℝ => M - N * Y) :=
    continuous_const.sub (continuous_const.matrix_mul continuous_id)
  have hA : Continuous A := hraw.matrix_map Complex.continuous_ofReal
  have hc : Continuous fun Y => ‖(Matrix.scalar (Fin n) z - A Y).det‖ :=
    (continuous_const.sub hA).matrix_det.norm
  have hsub : {Y : Matrix (Fin m) (Fin n) ℝ | rho (M - N * Y) < 1} ⊆
      {Y | (‖z‖ - 1) ^ n ≤ ‖(Matrix.scalar (Fin n) z - A Y).det‖} := by
    intro Y hY
    change (‖z‖ - 1) ^ n ≤ ‖(Matrix.scalar (Fin n) z - A Y).det‖
    rw [← Matrix.eval_charpoly]
    exact pow_sub_one_le_norm_eval _ z hz'' fun w hw =>
      (rho_mem_lt_one (M - N * Y) hY hw).le
  have hbound := closure_minimal hsub (isClosed_le continuous_const hc) hX
  change (‖z‖ - 1) ^ n ≤ ‖(Matrix.scalar (Fin n) z - A X).det‖ at hbound
  rw [← Matrix.eval_charpoly,
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz : IsRoot (A X).charpoly z).eq_zero,
    norm_zero] at hbound
  exact (not_le_of_gt (pow_pos (sub_pos.mpr hz'') n)) hbound

end OMA.MO302001

open Filter Set OMA.MO302001
open OMA.S_mo_302001 (rho)
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_302001.main := by
  intro n m M N hN hE
  by_cases hn : n = 0
  · subst n
    exfalso
    apply hN
    ext i j
    exact Fin.elim0 i
  let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  refine Set.Subset.antisymm (closure_stable_subset M N) ?_
  intro X hX
  obtain ⟨Y, hY⟩ := hE
  let A := M - N * X
  let K := Y - X
  have hB : A - N * K = M - N * Y := by
    dsimp [A, K]
    rw [Matrix.mul_sub]
    abel
  have hBstable : rho (A - N * K) < 1 := by
    rw [hB]
    exact hY
  obtain ⟨q, hq⟩ := exists_stable_polynomial_path A (A - N * K) hX hBstable
  obtain ⟨U, hU, hU0, he⟩ := exists_feedback_path A N K q
  have hlim : Tendsto (fun t => X + U t) (𝓝[>] (0 : ℝ)) (𝓝 X) := by
    have hc : ContinuousAt (fun t : ℝ => X + U t) 0 := continuousAt_const.add hU
    have hw := hc.continuousWithinAt (s := Ioi (0 : ℝ))
    simpa [ContinuousWithinAt, hU0] using hw
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    with t hchar ht
  have hA : M - N * (X + U t) = A - N * U t := by
    dsimp [A]
    rw [Matrix.mul_add]
    abel
  change rho (M - N * (X + U t)) < 1
  rw [hA, rho_eq_of_charpoly_eq hchar]
  exact hq t ht.1 ht.2
