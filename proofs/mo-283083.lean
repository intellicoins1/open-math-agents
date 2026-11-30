import OMAStatements.S_mo_283083

-- Problem: Extinction of a Markov process with strong drift towards (a neighbourhood of) the absorbing state
-- Upstream: formal-conjectures statements/mo-283083.lean:0 (declaration OMA.S_mo_283083.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set
open scoped NNReal ENNReal

namespace OMAProof283083
open OMA.S_mo_283083

lemma atTime_shift {S : Type*} (t s : ℝ≥0) (w : Path S) :
    atTime s (shift t w) = atTime (t + s) w := rfl

lemma measurable_atTime {S : Type*} [MeasurableSpace S] (t : ℝ≥0) :
    Measurable (atTime (S := S) t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma dyadic_approx (t e : ℝ≥0) (he : 0 < e) :
    ∃ M i : ℕ, i ≤ M * 2 ^ M ∧ t ≤ (i : ℝ≥0) / 2 ^ M ∧ (i : ℝ≥0) / 2 ^ M < t + e := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max (t + 1) (1 / e))
  have h1 : t + 1 < M := lt_of_le_of_lt (le_max_left _ _) hM
  have h2 : 1 / e < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hM2 : (M : ℝ≥0) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
  have hpos : (0 : ℝ≥0) < 2 ^ M := by positivity
  refine ⟨M, ⌈t * 2 ^ M⌉₊, ?_, ?_, ?_⟩
  · rw [Nat.ceil_le]
    push_cast
    have : t ≤ M := by
      have : t ≤ t + 1 := le_self_add
      exact le_of_lt (lt_of_le_of_lt this h1)
    exact mul_le_mul_of_nonneg_right this (le_of_lt hpos)
  · rw [le_div_iff₀ hpos]
    exact Nat.le_ceil _
  · rw [div_lt_iff₀ hpos]
    have hc : (⌈t * 2 ^ M⌉₊ : ℝ≥0) < t * 2 ^ M + 1 := Nat.ceil_lt_add_one (zero_le)
    have he2 : 1 < e * 2 ^ M := by
      have : 1 / e < 2 ^ M := lt_trans h2 hM2
      rw [div_lt_iff₀ he] at this
      rwa [mul_comm]
    calc (⌈t * 2 ^ M⌉₊ : ℝ≥0) < t * 2 ^ M + 1 := hc
      _ < t * 2 ^ M + e * 2 ^ M := (add_lt_add_iff_left _).2 he2
      _ = (t + e) * 2 ^ M := by ring

lemma hit_dyadic {S : Type*} (D : Set S) (w : Path S) (t : ℝ≥0) (ht : atTime t w ∈ D) :
    ∃ M i : ℕ, i ≤ M * 2 ^ M ∧ atTime ((i : ℝ≥0) / 2 ^ M) w ∈ D := by
  obtain ⟨e, he, hw⟩ := w.2 t
  obtain ⟨M, i, hi, h1, h2⟩ := dyadic_approx t e he
  refine ⟨M, i, hi, ?_⟩
  have h3 : (i : ℝ≥0) / 2 ^ M = t + ((i : ℝ≥0) / 2 ^ M - t) := (add_tsub_cancel_of_le h1).symm
  have hd : (i : ℝ≥0) / 2 ^ M - t < e := (tsub_lt_iff_left h1).mpr h2
  show w.1 _ ∈ D
  rw [h3, hw _ hd]
  exact ht

/-- grid visits -/
def Gr {S : Type*} (D : Set S) (N n : ℕ) : Set (Path S) :=
  {w | ∃ i ≤ n, atTime ((i : ℝ≥0) / 2 ^ N) w ∈ D}

lemma measurableSet_Gr {S : Type*} [MeasurableSpace S] (D : Set S) (hD : MeasurableSet D)
    (N n : ℕ) : MeasurableSet (Gr D N n) := by
  have : Gr D N n = ⋃ i : ℕ, ⋃ (_ : i ≤ n), {w : Path S | atTime ((i : ℝ≥0) / 2 ^ N) w ∈ D} := by
    ext w; simp [Gr]
  rw [this]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    measurable_atTime _ hD

lemma hits_eq {S : Type*} (D : Set S) : Hits D = ⋃ M : ℕ, Gr D M (M * 2 ^ M) := by
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨M, i, hi, h⟩ := hit_dyadic D w t ht
    exact ⟨M, i, hi, h⟩
  · rintro ⟨M, i, _, h⟩
    exact ⟨_, h⟩

lemma measurableSet_hits {S : Type*} [MeasurableSpace S] (D : Set S) (hD : MeasurableSet D) :
    MeasurableSet (Hits D : Set (Path S)) := by
  rw [hits_eq]
  exact MeasurableSet.iUnion fun M => measurableSet_Gr D hD M _

lemma Gr_mono {S : Type*} (D : Set S) : Monotone fun M : ℕ => Gr D M (M * 2 ^ M) := by
  apply monotone_nat_of_le_succ
  intro M w hw
  obtain ⟨i, hi, h⟩ := hw
  refine ⟨2 * i, ?_, ?_⟩
  · rw [pow_succ]
    nlinarith [Nat.zero_le (2 ^ M)]
  · have : ((2 * i : ℕ) : ℝ≥0) / 2 ^ (M + 1) = (i : ℝ≥0) / 2 ^ M := by
      have h2 : (2 : ℝ≥0) ^ M ≠ 0 := by positivity
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, div_eq_div_iff (by positivity) h2]
      ring
    rw [this]; exact h


section Main
variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

lemma mset (D : Set S) : MeasurableSet D := (Set.to_countable D).measurableSet

lemma markov_univ {Q : S → ProbabilityMeasure (Path S)} (hQ : IsJumpMarkov Q) (x : S)
    (t : ℝ≥0) (B : Set (Path S)) (hB : MeasurableSet B) :
    (Q x : Measure (Path S)) (shift t ⁻¹' B) =
      ∑' y, (Q x : Measure (Path S)) {w | atTime t w = y} * (Q y : Measure (Path S)) B := by
  have := hQ.2.2 x t univ B MeasurableSet.univ hB
  simpa using this

lemma init_null {Q : S → ProbabilityMeasure (Path S)} (hQ : IsJumpMarkov Q) (C : Set S)
    (x : S) (hx : x ∉ C) :
    (Q x : Measure (Path S)) {w | atTime 0 w ∈ C} = 0 := by
  have h1 : (Q x : Measure (Path S)) {w | atTime 0 w = x}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurable_atTime 0 (mset {x}))).2 (hQ.1 x)
  refine measure_mono_null ?_ h1
  intro w hw h
  exact hx (h ▸ hw)

lemma shift_hits (D : Set S) (t : ℝ≥0) : shift t ⁻¹' Hits D ⊆ Hits D := by
  rintro w ⟨s, hs⟩
  exact ⟨t + s, hs⟩

lemma Gr_succ (D : Set S) (N n : ℕ) :
    Gr D N (n + 1) ⊆ {w | atTime 0 w ∈ D} ∪ shift (1 / 2 ^ N) ⁻¹' Gr D N n := by
  rintro w ⟨i, hi, h⟩
  rcases i with _ | j
  · left; simpa using h
  · right
    refine ⟨j, by omega, ?_⟩
    show atTime _ (shift _ w) ∈ D
    rw [atTime_shift]
    have : (1 : ℝ≥0) / 2 ^ N + (j : ℝ≥0) / 2 ^ N = ((j + 1 : ℕ) : ℝ≥0) / 2 ^ N := by
      push_cast; ring
    rw [this]; exact h

lemma grid {Q : S → ProbabilityMeasure (Path S)} (hQ : IsJumpMarkov Q) (C zs : Set S)
    (m : ℝ≥0∞) (hmC : ∀ y ∈ C, m ≤ (Q y : Measure (Path S)) (Hits zs)) (N : ℕ) :
    ∀ n x, m * (Q x : Measure (Path S)) (Gr C N n) ≤ (Q x : Measure (Path S)) (Hits zs) := by
  intro n
  induction n with
  | zero =>
    intro x
    by_cases hx : x ∈ C
    · calc m * (Q x : Measure (Path S)) (Gr C N 0) ≤ m * 1 := by gcongr; exact prob_le_one
        _ = m := mul_one m
        _ ≤ _ := hmC x hx
    · have : Gr C N 0 ⊆ {w | atTime 0 w ∈ C} := by
        rintro w ⟨i, hi, h⟩
        have : i = 0 := by omega
        subst this; simpa using h
      rw [measure_mono_null this (init_null hQ C x hx), mul_zero]
      exact zero_le
  | succ n ih =>
    intro x
    by_cases hx : x ∈ C
    · calc m * (Q x : Measure (Path S)) (Gr C N (n + 1)) ≤ m * 1 := by gcongr; exact prob_le_one
        _ = m := mul_one m
        _ ≤ _ := hmC x hx
    · have h1 : (Q x : Measure (Path S)) (Gr C N (n + 1)) ≤
          (Q x : Measure (Path S)) (shift (1 / 2 ^ N) ⁻¹' Gr C N n) := by
        calc _ ≤ (Q x : Measure (Path S)) ({w | atTime 0 w ∈ C} ∪ shift (1 / 2 ^ N) ⁻¹' Gr C N n) :=
              measure_mono (Gr_succ C N n)
          _ ≤ (Q x : Measure (Path S)) {w | atTime 0 w ∈ C} +
              (Q x : Measure (Path S)) (shift (1 / 2 ^ N) ⁻¹' Gr C N n) := measure_union_le _ _
          _ = _ := by rw [init_null hQ C x hx, zero_add]
      calc m * (Q x : Measure (Path S)) (Gr C N (n + 1))
          ≤ m * (Q x : Measure (Path S)) (shift (1 / 2 ^ N) ⁻¹' Gr C N n) := by gcongr
        _ = ∑' y, (Q x : Measure (Path S)) {w | atTime (1 / 2 ^ N) w = y} *
              (m * (Q y : Measure (Path S)) (Gr C N n)) := by
            rw [markov_univ hQ x _ _ (measurableSet_Gr C (mset C) N n), ← ENNReal.tsum_mul_left]
            congr 1; ext y; ring
        _ ≤ ∑' y, (Q x : Measure (Path S)) {w | atTime (1 / 2 ^ N) w = y} *
              (Q y : Measure (Path S)) (Hits zs) := by
            exact ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_left (ih y) zero_le
        _ = (Q x : Measure (Path S)) (shift (1 / 2 ^ N) ⁻¹' Hits zs) :=
            (markov_univ hQ x _ _ (measurableSet_hits zs (mset zs))).symm
        _ ≤ _ := measure_mono (shift_hits zs _)

end Main

section Main2
variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

lemma past_meas (s t : ℝ≥0) (hst : s ≤ t) (D : Set S) :
    MeasurableSet[Past t] {w : Path S | atTime s w ∈ D} := by
  have h1 : MeasurableSpace.comap (atTime (S := S) s) inferInstance ≤ Past (S := S) t :=
    le_iSup (fun s : Iic t => MeasurableSpace.comap (atTime (S := S) (s : ℝ≥0)) inferInstance) ⟨s, hst⟩
  exact h1 _ ⟨D, mset D, rfl⟩

lemma past_le (t : ℝ≥0) : Past (S := S) t ≤ (inferInstance : MeasurableSpace (Path S)) :=
  iSup_le fun s => (measurable_atTime (S := S) (s : ℝ≥0)).comap_le

/-- no sampled visit to zs up to time j -/
def Nj (zs : Set S) (j : ℕ) : Set (Path S) :=
  {w | ∀ M i : ℕ, (i : ℝ≥0) / 2 ^ M ≤ (j : ℝ≥0) → atTime ((i : ℝ≥0) / 2 ^ M) w ∉ zs}

lemma Nj_eq (zs : Set S) (j : ℕ) : Nj zs j =
    ⋂ M : ℕ, ⋂ i : ℕ, ⋂ (_ : (i : ℝ≥0) / 2 ^ M ≤ (j : ℝ≥0)),
      {w : Path S | atTime ((i : ℝ≥0) / 2 ^ M) w ∈ zsᶜ} := by
  ext w; simp [Nj]

lemma Nj_past (zs : Set S) (j : ℕ) : MeasurableSet[Past (j : ℝ≥0)] (Nj zs j) := by
  rw [Nj_eq]
  exact MeasurableSet.iInter fun M => MeasurableSet.iInter fun i => MeasurableSet.iInter fun h =>
    past_meas _ _ h _

lemma compl_sub_Nj (zs : Set S) (j : ℕ) : (Hits zs)ᶜ ⊆ Nj zs j := by
  intro w hw M i _ h
  exact hw ⟨_, h⟩

lemma iInter_Nj (zs : Set S) : ⋂ j, Nj zs j ⊆ (Hits zs)ᶜ := by
  rintro w hw ⟨t, ht⟩
  obtain ⟨M, i, _, h⟩ := hit_dyadic zs w t ht
  have hw' : w ∈ Nj zs i := mem_iInter.1 hw i
  exact hw' M i (div_le_self (zero_le) (one_le_pow₀ (by norm_num))) h

lemma Nj_anti (zs : Set S) : Antitone (Nj zs) := by
  intro a b hab w hw M i h
  exact hw M i (le_trans h (by exact_mod_cast hab))

lemma tsum_split (μ : Measure (Path S)) (A : Set (Path S)) (hA : MeasurableSet A) (t : ℝ≥0) :
    ∑' y, μ (A ∩ {w | atTime t w = y}) = μ A := by
  rw [← measure_iUnion]
  · congr 1; ext w; simp
  · intro a b hab
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro w ⟨_, h1⟩ ⟨_, h2⟩
    have e1 : atTime t w = a := h1
    have e2 : atTime t w = b := h2
    exact hab (e1.symm.trans e2)
  · intro y
    exact hA.inter (measurable_atTime t (mset {y}))

lemma step {Q : S → ProbabilityMeasure (Path S)} (hQ : IsJumpMarkov Q) (zs : Set S)
    (c : ℝ≥0∞) (hc : ∀ y, (Q y : Measure (Path S)) (Hits zs)ᶜ ≤ c) (x : S) (j : ℕ) :
    (Q x : Measure (Path S)) (Hits zs)ᶜ ≤ c * (Q x : Measure (Path S)) (Nj zs j) := by
  have hsub : (Hits zs)ᶜ ⊆ Nj zs j ∩ shift (j : ℝ≥0) ⁻¹' (Hits zs)ᶜ := by
    intro w hw
    refine ⟨compl_sub_Nj zs j hw, ?_⟩
    intro h
    exact hw (shift_hits zs _ h)
  calc (Q x : Measure (Path S)) (Hits zs)ᶜ
      ≤ (Q x : Measure (Path S)) (Nj zs j ∩ shift (j : ℝ≥0) ⁻¹' (Hits zs)ᶜ) := measure_mono hsub
    _ = ∑' y, (Q x : Measure (Path S)) (Nj zs j ∩ {w | atTime (j : ℝ≥0) w = y}) *
          (Q y : Measure (Path S)) (Hits zs)ᶜ :=
        hQ.2.2 x _ _ _ (Nj_past zs j) (measurableSet_hits zs (mset zs)).compl
    _ ≤ ∑' y, (Q x : Measure (Path S)) (Nj zs j ∩ {w | atTime (j : ℝ≥0) w = y}) * c := by
        exact ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_left (hc y) zero_le
    _ = c * (Q x : Measure (Path S)) (Nj zs j) := by
        rw [ENNReal.tsum_mul_right, tsum_split _ _ (past_le _ _ (Nj_past zs j)), mul_comm]

end Main2

section Final
variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

lemma lower_all {Q : S → ProbabilityMeasure (Path S)} (hQ : IsJumpMarkov Q) (C : Set S) (zs : Set S)
    (m : ℝ≥0∞) (hmC : ∀ y ∈ C, m ≤ (Q y : Measure (Path S)) (Hits zs))
    (hhit : ∀ x ∉ C, (Q x : Measure (Path S)) (Hits C) = 1) (x : S) :
    m ≤ (Q x : Measure (Path S)) (Hits zs) := by
  by_cases hx : x ∈ C
  · exact hmC x hx
  · calc m = m * (Q x : Measure (Path S)) (Hits C) := by rw [hhit x hx, mul_one]
      _ = m * ⨆ M : ℕ, (Q x : Measure (Path S)) (Gr C M (M * 2 ^ M)) := by
          rw [hits_eq, (Gr_mono C).measure_iUnion]
      _ = ⨆ M : ℕ, m * (Q x : Measure (Path S)) (Gr C M (M * 2 ^ M)) := ENNReal.mul_iSup _ _
      _ ≤ _ := iSup_le fun M => grid hQ C zs m hmC M _ x

lemma final {Q : S → ProbabilityMeasure (Path S)} (hQ : IsJumpMarkov Q) (zs : Set S)
    (m : ℝ≥0∞) (hm0 : 0 < m) (hm : ∀ y, m ≤ (Q y : Measure (Path S)) (Hits zs)) (x : S) :
    (Q x : Measure (Path S)) (Hits zs) = 1 := by
  have hmeas := measurableSet_hits zs (mset zs)
  set c := 1 - m with hcdef
  have hc : ∀ y, (Q y : Measure (Path S)) (Hits zs)ᶜ ≤ c := by
    intro y
    rw [prob_compl_eq_one_sub hmeas]
    exact tsub_le_tsub_left (hm y) 1
  have hc1 : c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hm0.ne'
  have key : (Q x : Measure (Path S)) (Hits zs)ᶜ ≤ c * (Q x : Measure (Path S)) (Hits zs)ᶜ := by
    have hinf : ⨅ j, (Q x : Measure (Path S)) (Nj zs j) = (Q x : Measure (Path S)) (⋂ j, Nj zs j) := by
      rw [(Nj_anti zs).measure_iInter]
      · intro j; exact (past_le _ _ (Nj_past zs j)).nullMeasurableSet
      · exact ⟨0, measure_ne_top _ _⟩
    by_cases hc0 : c = 0
    · have := step hQ zs c hc x 0
      rw [hc0, zero_mul] at this ⊢
      exact this
    · calc (Q x : Measure (Path S)) (Hits zs)ᶜ ≤ ⨅ j, c * (Q x : Measure (Path S)) (Nj zs j) :=
            le_iInf fun j => step hQ zs c hc x j
        _ = c * ⨅ j, (Q x : Measure (Path S)) (Nj zs j) :=
            (ENNReal.mul_iInf_of_ne hc0 (ne_top_of_lt hc1)).symm
        _ ≤ c * (Q x : Measure (Path S)) (Hits zs)ᶜ := by
            rw [hinf]; exact mul_le_mul_of_nonneg_left (measure_mono (iInter_Nj zs)) zero_le
  have h0 : (Q x : Measure (Path S)) (Hits zs)ᶜ = 0 := by
    by_contra hne
    have hlt : c * (Q x : Measure (Path S)) (Hits zs)ᶜ < 1 * (Q x : Measure (Path S)) (Hits zs)ᶜ :=
      ENNReal.mul_lt_mul_left hne (measure_ne_top _ _) hc1
    rw [one_mul] at hlt
    exact absurd key (not_le.2 hlt)
  exact (prob_compl_eq_zero_iff hmeas).1 h0

end Final

end OMAProof283083

open OMA.S_mo_283083 in
theorem OMA.solution : type_of% @OMA.S_mo_283083.main := by
  intro S _ _ _ zero Q C hz hQ _ hhit hpos x
  classical
  have hne : C.Nonempty := ⟨zero, hz⟩
  have hm0 : 0 < C.inf' hne (fun y => (Q y : Measure (Path S)) (Hits {zero})) := (Finset.lt_inf'_iff hne).2 fun y hy => hpos y hy
  have hmC : ∀ y ∈ (↑C : Set S), C.inf' hne (fun y => (Q y : Measure (Path S)) (Hits {zero})) ≤ (Q y : Measure (Path S)) (Hits {zero}) :=
    fun y hy => Finset.inf'_le (fun y => (Q y : Measure (Path S)) (Hits {zero})) hy
  exact OMAProof283083.final hQ {zero} _ hm0
    (OMAProof283083.lower_all hQ (↑C) {zero} _ hmC hhit) x
