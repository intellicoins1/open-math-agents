import OMAStatements.S_mo_110304

open OMA.S_mo_110304

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) := by
  intro claimed
  let angle (s : ℝ) : ℝ := s + s ^ 2
  let T (s : ℝ) : V := ![Real.cos (angle s), Real.sin (angle s), 0]
  let N (s : ℝ) : V := ![-Real.sin (angle s), Real.cos (angle s), 0]
  let B (_ : ℝ) : V := ![0, 0, 1]
  let κ (s : ℝ) : ℝ := 1 + 2 * s
  let τ (_ : ℝ) : ℝ := 0
  have hangle (s : ℝ) : HasDerivAt angle (κ s) s := by
    simpa [angle, κ] using (hasDerivAt_id s).fun_add ((hasDerivAt_id s).fun_pow 2)
  have hframe : Frenet (1 / 2) T N B κ τ := by
    intro s hs
    have hs0 := hs.1
    have hunit := Real.sin_sq_add_cos_sq (angle s)
    refine ⟨by dsimp [κ]; linarith, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dot, T, Fin.sum_univ_three]
      nlinarith only [hunit]
    · simp [dot, N, Fin.sum_univ_three]
      nlinarith only [hunit]
    · simp [dot, T, N, Fin.sum_univ_three]
      ring
    · funext i
      fin_cases i <;> simp [B, cross, T, N]
      nlinarith only [hunit]
    · intro i
      fin_cases i
      · refine ⟨?_, ?_, ?_⟩
        · simp [T, N]
          convert (hangle s).cos using 1 <;> ring
        · simpa [T, N, B, τ, neg_mul, mul_comm] using (hangle s).sin.fun_neg
        · simpa [B, τ, N] using (hasDerivAt_const s (0 : ℝ))
      · refine ⟨?_, ?_, ?_⟩
        · simp [T, N]
          convert (hangle s).sin using 1 <;> ring
        · simp [T, N, B, τ]
          convert (hangle s).cos using 1 <;> ring
        · simpa [B, τ, N] using (hasDerivAt_const s (0 : ℝ))
      · refine ⟨?_, ?_, ?_⟩
        · simpa [T, N] using (hasDerivAt_const s (0 : ℝ))
        · simpa [T, N, B, τ] using (hasDerivAt_const s (0 : ℝ))
        · simpa [B, τ, N] using (hasDerivAt_const s (1 : ℝ))
  have hκ : MonotoneOn κ (Set.Icc 0 (1 / 2)) := by
    intro a _ b _ hab
    dsimp [κ]
    linarith
  have hτ : MonotoneOn τ (Set.Icc 0 (1 / 2)) := by
    intro a _ b _ _
    exact le_rfl
  have hcos (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      0 < Real.cos (angle s) := by
    obtain ⟨hs0, hs1⟩ := hs
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · unfold angle
      nlinarith [Real.two_le_pi, sq_nonneg s]
    · unfold angle
      nlinarith [Real.two_le_pi, mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hchord : chord (1 / 2) T ≠ 0 := by
    have hpos : 0 < chord (1 / 2) T 0 := by
      simp only [chord, T, Matrix.cons_val_zero]
      apply intervalIntegral.integral_pos (by norm_num)
      · exact (continuous_iff_continuousAt.mpr fun s => (hangle s).cos.continuousAt).continuousOn
      · intro s hs
        exact (hcos s ⟨hs.1.le, hs.2⟩).le
      · exact ⟨0, by norm_num, hcos 0 (by norm_num)⟩
    intro hz
    exact hpos.ne' (congrFun hz 0)
  have heq := (claimed (1 / 2) T N B κ τ (by norm_num) hframe hκ hτ hchord).2
  have hconstant := (heq rfl (1 / 2) (by norm_num)).1
  norm_num [κ] at hconstant
