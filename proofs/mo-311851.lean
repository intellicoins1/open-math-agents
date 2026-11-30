import OMAStatements.S_mo_311851

-- uses note #694943

open scoped ZeroAtInfty
open MeasureTheory

namespace OMA.MO311851

private lemma regular_of_le {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {ρ m : Measure Y} [IsFiniteMeasure m]
    [m.InnerRegularCompactLTTop] (h : ρ ≤ m) : ρ.Regular := by
  let : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ h
  let : ρ.InnerRegularCompactLTTop := by
    constructor
    intro E hE r hr
    obtain ⟨K, hKE, hK, hdiff⟩ :=
      hE.1.exists_isCompact_sdiff_lt (μ := m) (measure_ne_top m E) (tsub_pos_of_lt hr).ne'
    have hsmall : ρ E - ρ K < ρ E - r :=
      le_measure_sdiff.trans_lt ((h (E \ K)).trans_lt hdiff)
    exact ⟨K, hKE, hK, lt_of_tsub_lt_tsub_left hsmall⟩
  infer_instance

section
variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]
variable (A : Submodule 𝕜 C₀(X, 𝕜))

private lemma norm_eval_le (a : A) (x : X) : ‖a.val x‖ ≤ ‖a‖ :=
  a.val.toBCF.norm_coe_le_norm x

private noncomputable def pointEval (x : X) : WeakDual 𝕜 A :=
  StrongDual.toWeakDual <|
    LinearMap.mkContinuous
      { toFun := fun a : A => a.val x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun a => by
        change ‖a.val x‖ ≤ 1 * ‖a‖
        simpa only [one_mul] using norm_eval_le A a x)

private noncomputable def evaluationEmbedding : A →ₗ[𝕜] C(WeakDual 𝕜 A, 𝕜) where
  toFun a := ⟨fun ℓ => ℓ a, WeakDual.eval_continuous a⟩
  map_add' a b := ContinuousMap.ext fun ℓ => map_add ℓ a b
  map_smul' c a := ContinuousMap.ext fun ℓ => map_smul ℓ c a

private lemma evaluationEmbedding_injective : Function.Injective (evaluationEmbedding A) := by
  intro a b hab
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro x
  exact DFunLike.congr_fun hab (pointEval A x)

private def closedDualBall : Set (WeakDual 𝕜 A) :=
  WeakDual.polar 𝕜 {a : A | ‖a‖ ≤ 1}

private noncomputable def evaluationToBall : C(X, closedDualBall A) := by
  have hMem (x : X) : pointEval A x ∈ closedDualBall A := by
    change ∀ a : A, ‖a‖ ≤ 1 → ‖a.val x‖ ≤ 1
    exact fun a ha => (norm_eval_le A a x).trans ha
  have hContinuous : Continuous (pointEval A) :=
    WeakDual.continuous_of_continuous_eval fun a => a.val.continuous
  exact ⟨fun x => ⟨pointEval A x, hMem x⟩, hContinuous.subtype_mk hMem⟩

end
end OMA.MO311851

open OMA.MO311851

theorem OMA.solution : type_of% @OMA.S_mo_311851.main := by
  intro X 𝕜 _ _ _ _ _ _ A _
  refine ⟨evaluationEmbedding A, evaluationEmbedding_injective A, fun _ _ => rfl,
    closedDualBall A, WeakDual.isClosed_polar 𝕜 _, evaluationToBall A, fun _ _ => rfl, ?_⟩
  dsimp only
  let : MeasurableSpace (closedDualBall A) := borel _
  let : BorelSpace (closedDualBall A) := ⟨rfl⟩
  intro F μ hFinite hRegular _ hF
  let : IsFiniteMeasure μ.variation := hFinite
  let : μ.variation.Regular := hRegular
  let δ := evaluationToBall A
  have hδ : Measurable δ := δ.continuous.measurable
  let : (μ.variation.map δ).InnerRegularCompactLTTop :=
    Measure.InnerRegularCompactLTTop.map_of_continuous δ.continuous
  refine ⟨μ.map δ, regular_of_le VectorMeasure.variation_map_le,
    fun _ hE => VectorMeasure.map_apply μ hδ hE, ?_⟩
  intro a
  have ha : Continuous (fun s : closedDualBall A => evaluationEmbedding A a s.val) :=
    (evaluationEmbedding A a).continuous.comp continuous_subtype_val
  have hInt : μ.Integrable ((fun s : closedDualBall A => evaluationEmbedding A a s.val) ∘ δ) :=
    a.val.toBCF.integrable μ.variation
  rw [VectorMeasure.integral_map hδ ha.aestronglyMeasurable hInt]
  exact hF a
