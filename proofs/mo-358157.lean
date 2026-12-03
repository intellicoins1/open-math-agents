import OMAStatements.S_mo_358157

-- Problem: Borel measurability
-- Upstream: formal-conjectures statements/mo-358157.lean:0 (declaration OMA.S_mo_358157.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)

open Set

namespace OMA.S_mo_358157

universe u v

lemma measurableSet_image_inter_compact {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {i : X → Y} (hi : Continuous i) (hinj : Function.Injective i)
    {s K : Set X} (hs : MeasurableSet s) (hK : IsCompact K) :
    MeasurableSet (i '' (s ∩ K)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hf : Continuous (i ∘ (Subtype.val : K → X)) := hi.comp continuous_subtype_val
  have hf' : Function.Injective (i ∘ (Subtype.val : K → X)) := hinj.comp Subtype.val_injective
  have he := (hf.isClosedEmbedding hf').measurableEmbedding
  simpa only [image_comp, image_preimage_eq_inter_range, Subtype.range_val] using
    he.measurableSet_image' (hs.preimage measurable_subtype_coe)

end OMA.S_mo_358157

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hi hinj
  have he : MeasurableEmbedding i := by
    refine ⟨hinj, hi.measurable, ?_⟩
    intro s hs
    rw [← inter_univ s, ← iUnion_compactCovering X, inter_iUnion, image_iUnion]
    exact MeasurableSet.iUnion fun n =>
      OMA.S_mo_358157.measurableSet_image_inter_compact hi hinj hs (isCompact_compactCovering X n)
  exact ⟨he, he.equivRange, fun x => congrArg Subtype.val (he.equivRange_apply x)⟩

