import OMAStatements.S_mo_289930

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  classical
  intro claim
  letI : MeasurableSpace Bool := ⊤
  letI : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
  let a := ENNReal.ofReal (1/4)
  let b := ENNReal.ofReal (3/4)
  let P : Measure Bool := a • Measure.dirac false + b • Measure.dirac true
  have hP (s : Set Bool) :
      P s = (if false ∈ s then a else 0) + (if true ∈ s then b else 0) := by
    simp [P, Measure.add_apply, Measure.smul_apply, Set.indicator_apply,
      smul_eq_mul, mul_ite]
  have hpos : 0 < a := ENNReal.ofReal_pos.mpr (by norm_num)
  have hlt : a < b := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hsum : a + b = 1 := by
    change ENNReal.ofReal (1/4) + ENNReal.ofReal (3/4) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1/4 + 3/4 : ℝ) = 1 by norm_num, ENNReal.ofReal_one]
  letI : IsProbabilityMeasure P := ⟨by simpa [hP] using hsum⟩
  let X : Bool → ℝ := fun b => if b then 1 else 2
  let Y : Bool → ℝ := fun b => if b then 2 else 1
  have hm (f : Bool → ℝ) : Measurable f := measurable_of_countable f
  have hX (b : Bool) : 0 < X b := by cases b <;> norm_num [X]
  have hY (b : Bool) : 0 < Y b := by cases b <;> norm_num [Y]
  have hdom (x : ℝ) : P {ω | x < X ω} ≤ P {ω | x < Y ω} := by
    by_cases h₁ : x < 1
    · have h₂ : x < 2 := h₁.trans (by norm_num)
      simp [hP, X, Y, h₁, h₂, hsum]
    · by_cases h₂ : x < 2
      · simpa [hP, X, Y, h₁, h₂] using hlt.le
      · simp [hP, X, Y, h₁, h₂]
  obtain ⟨N, hN, X', Y', Z, hX', hY', _, hXL, hYL, horder⟩ :=
    claim Bool P X Y (hm X) (hm Y) hX hY hdom
  have force (f g : Bool → ℝ) (r : ℝ) (hlaw : P.map f = P.map g)
      (hg₀ : g false = r) (hg₁ : g true ≠ r) : f false = r := by
    have h := congrArg (fun μ : Measure ℝ => μ {r}) hlaw
    change P.map f {r} = P.map g {r} at h
    rw [Measure.map_apply (hm f) (measurableSet_singleton r),
      Measure.map_apply (hm g) (measurableSet_singleton r)] at h
    by_contra hf₀
    by_cases hf₁ : f true = r
    · exact hlt.ne (by simpa [hP, hf₀, hf₁, hg₀, hg₁] using h.symm)
    · exact hpos.ne (by simpa [hP, hf₀, hf₁, hg₀, hg₁] using h)
  have hxf : X' false = 2 := force X' X 2 hXL (by norm_num [X]) (by norm_num [X])
  have hyf : Y' false = 1 := force Y' Y 1 hYL (by norm_num [Y]) (by norm_num [Y])
  have hnot : false ∉ N := by
    intro hmem
    have hle := measure_mono (μ := P) (Set.singleton_subset_iff.mpr hmem)
    rw [hN] at hle
    exact (not_le_of_gt hpos) (by simpa [hP] using hle)
  obtain ⟨hz, heq⟩ := horder false hnot
  have hle : X' false ≤ Y' false := by
    rw [heq]
    exact le_add_of_nonneg_right hz
  rw [hxf, hyf] at hle
  norm_num at hle
