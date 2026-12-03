import OMAStatements.S_mo_214547

namespace OMA.Mo214547

open OMA.S_mo_214547
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff Pointwise


def disk : Set (E 2) := ball 0 2

lemma disk_frontier : frontier disk = sphere 0 2 := by
  exact frontier_ball 0 (by norm_num)

lemma disk_smooth : SmoothBoundary disk := by
  intro x hx
  have hnorm : ‖x‖ = 2 := by
    simpa [disk_frontier, mem_sphere] using hx
  refine ⟨{y : E 2 | y ≠ 0}, isClosed_singleton.isOpen_compl, ?_,
    fun y => inner ℝ y y - 4, ?_, ?_, ?_⟩
  · exact fun hx0 => by simp [hx0] at hnorm
  · exact (ContDiff.inner ℝ contDiff_id contDiff_id).sub contDiff_const
  · intro y hy hd
    have hder := ((HasFDerivAt.inner ℝ (hasFDerivAt_id y) (hasFDerivAt_id y)).sub
      (hasFDerivAt_const (4 : ℝ) y)).fderiv
    have h := congrArg (fun f : E 2 →L[ℝ] ℝ => f y) (hder.symm.trans hd)
    simp at h
    exact hy h
  · ext y
    simp only [mem_inter_iff, mem_ofPred_eq, disk, mem_ball, dist_zero_right,
      real_inner_self_eq_norm_sq]
    constructor
    · rintro ⟨h, hy⟩
      exact ⟨hy, by nlinarith [norm_nonneg y]⟩
    · rintro ⟨hy, h⟩
      exact ⟨by nlinarith, hy⟩

lemma disk_boundary_finite : (μH[1] : Measure (E 2)) (frontier disk) < ⊤ := by
  let e := Complex.orthonormalBasisOneI.repr
  let f : ℝ → E 2 := e ∘ circleMap 0 2
  have f_coord (a : ℝ) : f a 0 = 2 * Real.cos a ∧ f a 1 = 2 * Real.sin a := by
    simp [f, e, Complex.orthonormalBasisOneI_repr_apply, circleMap_zero_re, circleMap_zero_im]
  have hL : LipschitzWith 4 f := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have hc := Real.abs_cos_sub_cos_le a b
    have hs := Real.abs_sin_sub_sin_le a b
    rw [Real.dist_eq, ← sq_le_sq₀ dist_nonneg (by positivity), EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, (f_coord a).1, (f_coord a).2,
      (f_coord b).1, (f_coord b).2]
    have hc' := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hc
    have hs' := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hs
    rw [sq_abs, sq_abs] at hc' hs'
    push_cast
    simp only [mul_pow, sq_abs]
    nlinarith [sq_nonneg (a-b)]
  have hsub : frontier disk ⊆ f '' Icc (-Real.pi) Real.pi := by
    intro x hx
    rw [disk_frontier, mem_sphere, dist_zero_right] at hx
    let z := e.symm x
    have hz : ‖z‖ = 2 := by simpa [z] using hx
    refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at h
    have hc : circleMap 0 2 z.arg = z := by simpa [circleMap] using h
    simp [f, hc, z]
  refine lt_of_le_of_lt (measure_mono hsub) <|
    (hL.hausdorffMeasure_image_le (by norm_num) _).trans_lt ?_
  rw [hausdorffMeasure_real, Real.volume_Icc]
  finiteness


lemma small_r {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0),
    0 < r ∧ r < δ := Ioo_mem_nhdsGT hδ

lemma zero_limit {F : ℝ → ℝ} (h : ∀ᶠ r in nhdsWithin 0 (Ioi 0), F r = 0) :
    Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  by
  have he : F =ᶠ[nhdsWithin 0 (Ioi 0)] (fun _ => 0) := h
  exact tendsto_const_nhds.congr' he.symm

def cap (x ν : E 2) (r : ℝ) : Set (E 2) :=
  {y | y ∈ ball x r ∧ 0 < inner ℝ (y - x) ν}

lemma cap_open (x ν : E 2) (r : ℝ) : IsOpen (cap x ν r) := by
  have hc : Continuous (fun y : E 2 => inner ℝ (y - x) ν) :=
    (continuous_id.sub continuous_const).inner continuous_const
  exact isOpen_ball.inter (isOpen_lt continuous_const hc)

lemma cap_subset (x ν : E 2) (r : ℝ) : cap x ν r ⊆ ball x r := fun _ h => h.1

lemma cap_scale {x ν : E 2} {r : ℝ} (hr : 0 < r) :
    cap x ν r = (fun w : E 2 => x + r • w) '' cap 0 ν 1 := by
  ext y
  constructor
  · rintro ⟨hy, hi⟩
    refine ⟨r⁻¹ • (y - x), ⟨?_, ?_⟩, ?_⟩
    · simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
      simpa [mem_ball, dist_eq_norm] using hy
    · simpa [inner_smul_left, inv_pos.mpr hr] using hi
    · simp [smul_smul, hr.ne', add_sub_cancel]
  · rintro ⟨w, ⟨hw, hi⟩, rfl⟩
    have hw' : ‖w‖ < 1 := by simpa using hw
    have hi' : 0 < inner ℝ w ν := by simpa using hi
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
      simpa using (mul_lt_mul_of_pos_left hw' hr)
    · simpa [add_sub_cancel_left, inner_smul_left, hr] using hi'

lemma cap_measure {x ν : E 2} {r : ℝ} (hr : 0 < r) :
    volume (cap x ν r) = ENNReal.ofReal (r ^ 2) * volume (cap 0 ν 1) := by
  have htrans (S : Set (E 2)) : volume ((fun w => x + w) '' S) = volume S := by
    have hset : (fun w => x + w) '' S = (fun w => -x + w) ⁻¹' S := by
      ext w
      constructor
      · rintro ⟨v,hv,rfl⟩
        simpa [← add_assoc] using hv
      · intro hw
        exact ⟨-x+w, hw, by simp [← add_assoc]⟩
    rw [hset, measure_preimage_add]
  rw [cap_scale hr, ← Set.image_image, htrans]
  change volume (r • cap 0 ν 1) = _
  rw [Measure.addHaar_smul_of_nonneg volume hr.le]
  simp [finrank_euclideanSpace]

lemma cap_mass_pos {ν : E 2} (hν : ‖ν‖ = 1) : 0 < (volume : Measure (E 2)).real (cap 0 ν 1) := by
  have hne : (cap 0 ν 1).Nonempty := by
    refine ⟨(1 / 2 : ℝ) • ν, ⟨?_, ?_⟩⟩
    · simp [mem_ball, norm_smul, hν]
      norm_num
    · simp [inner_smul_left, hν]
  exact ENNReal.toReal_pos (ne_of_gt ((cap_open 0 ν 1).measure_pos volume hne))
    (ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono (cap_subset 0 ν 1)))

lemma cap_limit_constant {u : E 2 → ℝ} {x ν : E 2} {a c δ : ℝ}
    (hδ : 0 < δ) (hc : ∀ y ∈ ball x δ, u y = c)
    (hlim : Tendsto (fun r : ℝ => (r ^ 2)⁻¹ *
      ∫ y in cap x ν r, |u y - a| ∂volume) (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hν : ‖ν‖ = 1) : a = c := by
  have heq : ∀ᶠ r in nhdsWithin 0 (Ioi 0),
      (r ^ 2)⁻¹ * (∫ y in cap x ν r, |u y - a| ∂volume) =
        (volume : Measure (E 2)).real (cap 0 ν 1) * |c - a| := by
    filter_upwards [small_r hδ] with r hr
    have hi : (∫ y in cap x ν r, |u y - a| ∂volume) =
        ∫ y in cap x ν r, |c - a| ∂volume := by
      refine setIntegral_congr_fun (cap_open _ _ _).measurableSet fun y hy => ?_
      rw [hc y (ball_subset_ball hr.2.le hy.1)]
    rw [hi, setIntegral_const, measureReal_def, cap_measure hr.1, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, measureReal_def]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.1.ne'), one_mul]
  have hzero := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
  have habs : |c - a| = 0 := by
    have hpos := cap_mass_pos hν
    rcases mul_eq_zero.mp hzero.symm with h | h
    · exact (hpos.ne' h).elim
    · exact h
  exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm

lemma no_jump_of_constant {u : E 2 → ℝ} {x ν : E 2} {a b c δ : ℝ}
    (hδ : 0 < δ) (hc : ∀ y ∈ ball x δ, u y = c) :
    ¬ IsApproxJump u x ν a b := by
  rintro ⟨hν, hab, ha, hb⟩
  have ha' := cap_limit_constant hδ hc ha hν
  have hb' : b = c := by
    apply cap_limit_constant hδ hc _ (by simpa using hν : ‖-ν‖ = 1)
    simpa [cap, inner_neg_right] using hb
  exact hab (ha'.trans hb'.symm)

def square (r : ℝ) : Set (E 2) := {x | ∀ i : Fin 2, x i ∈ Ioo (-r) r}

def closedSquare (r : ℝ) : Set (E 2) := {x | ∀ i : Fin 2, x i ∈ Icc (-r) r}

lemma square_subset_closed (r : ℝ) : square r ⊆ closedSquare r :=
  fun _ hx i => Ioo_subset_Icc_self (hx i)

lemma square_open (r : ℝ) : IsOpen (square r) := by
  have h : square r = ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Ioo (-r) r := by
    ext x
    simp [square]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

lemma closedSquare_closed (r : ℝ) : IsClosed (closedSquare r) := by
  have h : closedSquare r = ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Icc (-r) r := by
    ext x
    simp [closedSquare]
  rw [h]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

noncomputable def spike (r A : ℝ) : E 2 → ℝ := (square r).indicator fun _ => A

def faceSign (s : Bool) : ℝ := if s then 1 else -1

lemma faceSign_abs (s : Bool) : |faceSign s| = 1 := by cases s <;> norm_num [faceSign]

def face (r : ℝ) (p : Fin 2 × Bool) : Set (E 2) :=
  {x | x p.1 = faceSign p.2 * r ∧ x p.1.rev ∈ Ioo (-r) r}

noncomputable def outward (p : Fin 2 × Bool) : E 2 :=
  faceSign p.2 • EuclideanSpace.single p.1 1

lemma coord_dist (x y : E 2) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  simpa [Real.dist_eq] using (PiLp.dist_apply_le x y i)

lemma closedSquare_disk (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    closedSquare r ⊆ disk := by
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  have h0' : |x 0| ≤ r := abs_le.mpr h0
  have h1' : |x 1| ≤ r := abs_le.mpr h1
  have h0'' := (sq_le_sq₀ (abs_nonneg _) hr.le).2 h0'
  have h1'' := (sq_le_sq₀ (abs_nonneg _) hr.le).2 h1'
  rw [sq_abs] at h0'' h1''
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at h
  change dist x 0 < 2
  rw [dist_zero_right]
  nlinarith [sq_nonneg (r-1), mul_nonneg hr.le (sub_nonneg.mpr hr1.le)]

lemma other_coord {i j : Fin 2} (h : j ≠ i) : j = i.rev := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

lemma face_closedSquare {r : ℝ} (hr : 0 < r) {p : Fin 2 × Bool} :
    face r p ⊆ closedSquare r := by
  rintro x ⟨hx, hy⟩
  intro i
  by_cases hi : i = p.1
  · subst i
    rw [hx]
    exact abs_le.mp (by rw [abs_mul, faceSign_abs, one_mul, abs_of_pos hr])
  · rw [other_coord hi]
    exact Ioo_subset_Icc_self hy

lemma face_measurable (r : ℝ) (p : Fin 2 × Bool) : MeasurableSet (face r p) := by
  exact ((EuclideanSpace.proj p.1).continuous.measurable
    (measurableSet_singleton (faceSign p.2 * r))).inter
    ((EuclideanSpace.proj p.1.rev).continuous.measurable measurableSet_Ioo)

lemma pairwise_faces {r : ℝ} (hr : 0 < r) :
    Pairwise (Disjoint on face r) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ hne
  change Disjoint (face r (i,s)) (face r (j,t))
  rw [Set.disjoint_left]
  rintro x ⟨hxi, hxir⟩ ⟨hxj, hxjr⟩
  by_cases hij : i = j
  · subst j
    cases s <;> cases t <;> simp [faceSign] at hne hxi hxj <;> linarith
  · have h : j = i.rev := other_coord (Ne.symm hij)
    change x j = faceSign t * r at hxj
    rw [h] at hxj
    change -r < x i.rev ∧ x i.rev < r at hxir
    rw [hxj] at hxir
    cases t <;> simp [faceSign] at hxir

lemma cap_limit_eq {u : E 2 → ℝ} {x ν : E 2} {a δ : ℝ}
    (hδ : 0 < δ) (he : ∀ y ∈ cap x ν δ, u y = a) :
    Tendsto (fun r : ℝ => (r ^ 2)⁻¹ *
      ∫ y in cap x ν r, |u y - a| ∂volume) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  apply zero_limit
  filter_upwards [small_r hδ] with r hr
  have h : (∫ y in cap x ν r, |u y - a| ∂volume) =
      ∫ y in cap x ν r, (0 : ℝ) ∂volume := by
    refine setIntegral_congr_fun (cap_open _ _ _).measurableSet fun y hy => ?_
    rw [he y ⟨ball_subset_ball hr.2.le hy.1, hy.2⟩, sub_self, abs_zero]
  simp [h]

lemma face_jump {r A : ℝ} (hr : 0 < r) (hA : 0 < A)
    {p : Fin 2 × Bool} {x : E 2} (hx : x ∈ face r p) :
    IsApproxJump (spike r A) x (outward p) 0 A := by
  obtain ⟨i,s⟩ := p
  have hcoord : x i = faceSign s * r := hx.1
  have hother : -r < x i.rev ∧ x i.rev < r := hx.2
  let δ := min r (min (x i.rev + r) (r - x i.rev))
  have hδ : 0 < δ := by
    exact lt_min hr (lt_min (by linarith [hother.1]) (by linarith [hother.2]))
  have hδr : δ ≤ r := min_le_left _ _
  have hδ1 : δ ≤ x i.rev + r := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ r - x i.rev := (min_le_right _ _).trans (min_le_right _ _)
  have inner_coord (y : E 2) : inner ℝ (y - x) (outward (i,s)) =
      faceSign s * (y i - x i) := by simp [outward, inner_smul_right, EuclideanSpace.inner_single_right]
  have hin (y : E 2) (hy : y ∈ ball x δ) :
      y ∈ square r ↔ inner ℝ (y - x) (outward (i,s)) < 0 := by
    have hdi := (coord_dist y x i).trans_lt hy
    have hdj := (coord_dist y x i.rev).trans_lt hy
    have hyi := abs_lt.mp hdi
    have hyj := abs_lt.mp hdj
    have hyj' : y i.rev ∈ Ioo (-r) r := ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
    have hsquare : y ∈ square r ↔ y i ∈ Ioo (-r) r := by
      refine ⟨fun h => h i, fun h j => ?_⟩
      by_cases hj : j = i
      · simpa [hj] using h
      · have hji : j = i.rev := by
          revert hj
          fin_cases j <;> fin_cases i <;> decide
        simpa [hji] using hyj'
    rw [hsquare, inner_coord, hcoord]
    cases s <;> simp only [faceSign, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul,
      mem_Ioo] at hcoord ⊢ <;> constructor <;> intro h
    · linarith [h.1]
    · exact ⟨by linarith, by linarith [hyi.2]⟩
    · linarith [h.2]
    · exact ⟨by linarith [hyi.1], by linarith⟩
  refine ⟨by simp [outward, norm_smul, Real.norm_eq_abs, faceSign_abs], hA.ne,
    cap_limit_eq hδ ?_, ?_⟩
  · intro y hy
    apply indicator_of_notMem
    exact fun h => (not_lt_of_ge hy.2.le) ((hin y hy.1).1 h)
  · have h := cap_limit_eq (u := spike r A) (x := x) (ν := -outward (i,s)) (a := A) hδ
      (fun y hy => indicator_of_mem ((hin y hy.1).2 (by simpa [inner_neg_right] using hy.2)) _)
    simpa [cap, inner_neg_right] using h

lemma jump_subset_shell {r A : ℝ} :
    JumpSet disk (spike r A) ⊆ closedSquare r \ square r := by
  rintro x ⟨_, ν, a, b, hj⟩
  constructor
  · by_contra h
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (closedSquare_closed r).isOpen_compl x h
    exact no_jump_of_constant hδ (c := 0) (fun y hy =>
      indicator_of_notMem (fun hs => hb hy (square_subset_closed r hs)) _) hj
  · intro h
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (square_open r) x h
    exact no_jump_of_constant hδ (c := A) (fun y hy => indicator_of_mem (hb hy) _) hj

def faces (r : ℝ) : Set (E 2) := ⋃ p : Fin 2 × Bool, face r p

lemma faces_measurable (r : ℝ) : MeasurableSet (faces r) :=
  MeasurableSet.iUnion (face_measurable r)

lemma at_endpoint {r z : ℝ} (hz : z ∈ Icc (-r) r) (h : z ∉ Ioo (-r) r) :
    ∃ s : Bool, z = faceSign s * r := by
  rcases hz.1.lt_or_eq with hl | hl
  · exact ⟨true, by simpa [faceSign] using hz.2.antisymm (le_of_not_gt fun hh => h ⟨hl,hh⟩)⟩
  · exact ⟨false, by simpa [faceSign] using hl.symm⟩

noncomputable def corner (r : ℝ) (p : Bool × Bool) : E 2 :=
  WithLp.toLp 2 ![faceSign p.1 * r, faceSign p.2 * r]

lemma shell_sdiff_faces_subset {r : ℝ} :
    (closedSquare r \ square r) \ faces r ⊆ range (corner r) := by
  rintro x ⟨⟨hx,hnot⟩,hno⟩
  have hn (i : Fin 2) : x i ∉ Ioo (-r) r := by
    intro hi
    have hj : x i.rev ∉ Ioo (-r) r := by
      intro hj
      apply hnot
      intro j
      by_cases hji : j = i
      · simpa [hji] using hi
      · simpa [other_coord hji] using hj
    obtain ⟨s, hs⟩ := at_endpoint (hx i.rev) hj
    apply hno
    exact mem_iUnion.2 ⟨(i.rev,s), hs, by simpa using hi⟩
  obtain ⟨s, hs⟩ := at_endpoint (hx 0) (hn 0)
  obtain ⟨t, ht⟩ := at_endpoint (hx 1) (hn 1)
  refine ⟨(s,t), ?_⟩
  ext i
  fin_cases i
  · simpa [corner] using hs.symm
  · simpa [corner] using ht.symm

lemma jump_ae_faces {r A : ℝ} (hr : 0 < r) (hr1 : r < 1) (hA : 0 < A) :
    JumpSet disk (spike r A) =ᵐ[μH[1]] faces r := by
  have hf : faces r ⊆ JumpSet disk (spike r A) := by
    intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.1 hx
    exact ⟨closedSquare_disk r hr hr1 (face_closedSquare hr hp), outward p, 0, A, face_jump hr hA hp⟩
  have : NullSingletonClass (μH[1] : Measure (E 2)) := Measure.nullSingletonClass_hausdorff (E 2) (by norm_num)
  have hz : (μH[1] : Measure (E 2)) (range (corner r)) = 0 :=
    (Set.finite_range _).measure_zero _
  have hav : ∀ᵐ x ∂(μH[1] : Measure (E 2)), x ∉ range (corner r) := by
    have hset : {x : E 2 | ¬ x ∉ range (corner r)} = range (corner r) := by
      ext x
      simp only [mem_ofPred_eq, not_not]
    rw [ae_iff, hset]
    exact hz
  filter_upwards [hav] with x hx
  apply propext
  refine ⟨fun hj => ?_, fun h => hf h⟩
  by_contra hh
  exact hx (shell_sdiff_faces_subset ⟨jump_subset_shell hj, hh⟩)

noncomputable def chart (r : ℝ) (p : Fin 2 × Bool) (t : ℝ) : E 2 :=
  (faceSign p.2 * r) • EuclideanSpace.single p.1 1 + t • EuclideanSpace.single p.1.rev 1

lemma coord_rev_ne (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide

lemma chart_coords (r : ℝ) (p : Fin 2 × Bool) (t : ℝ) :
    chart r p t p.1 = faceSign p.2 * r ∧ chart r p t p.1.rev = t := by
  simp [chart, coord_rev_ne, Ne.symm (coord_rev_ne _)]

lemma chart_isometry (r : ℝ) (p : Fin 2 × Bool) : Isometry (chart r p) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, Real.dist_eq]
  have h : chart r p a - chart r p b = (a - b) • EuclideanSpace.single p.1.rev (1 : ℝ) := by
    simp only [chart, sub_smul]
    abel
  rw [h]
  simp [norm_smul, Real.norm_eq_abs]

lemma chart_image (r : ℝ) (p : Fin 2 × Bool) :
    chart r p '' Ioo (-r) r = face r p := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(chart_coords r p t).1, by simpa only [(chart_coords r p t).2] using ht⟩
  · rintro ⟨hx, ht⟩
    refine ⟨x p.1.rev, ht, ?_⟩
    ext i
    by_cases h : i = p.1
    · subst i
      exact (chart_coords r p _).1.trans hx.symm
    · rw [other_coord h]
      exact (chart_coords r p _).2

lemma chart_map (r : ℝ) (p : Fin 2 × Bool) :
    Measure.map (chart r p) volume = (μH[1] : Measure (E 2)).restrict (range (chart r p)) := by
  rw [← hausdorffMeasure_real]
  exact (chart_isometry r p).map_hausdorffMeasure (Or.inl (by norm_num))

lemma face_integral (r : ℝ) (p : Fin 2 × Bool) (f : E 2 → ℝ) :
    (∫ x in face r p, f x ∂μH[1]) = ∫ t in Ioo (-r) r, f (chart r p t) := by
  have h := (chart_isometry r p).isClosedEmbedding.measurableEmbedding
  rw [← Set.inter_eq_left.mpr (show face r p ⊆ range (chart r p) by rw [← chart_image]; exact image_subset_range _ _),
    ← Measure.restrict_restrict (face_measurable r p), ← chart_map r p, h.setIntegral_map]
  congr 1
  rw [← chart_image, preimage_image_eq _ (chart_isometry r p).injective]

lemma face_size (r : ℝ) (p : Fin 2 × Bool) :
    (μH[1] : Measure (E 2)) (face r p) = ENNReal.ofReal (r - -r) := by
  rw [← chart_image, (chart_isometry r p).hausdorffMeasure_image (Or.inl (by norm_num)),
    hausdorffMeasure_real, Real.volume_Ioo]

lemma faces_finite (r : ℝ) : (μH[1] : Measure (E 2)) (faces r) < ⊤ := by
  refine lt_of_le_of_lt (measure_iUnion_le _) ?_
  simp only [face_size, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

lemma choose_jump {r A : ℝ} (hr : 0 < r) (hA : 0 < A) :
    ∃ (ν : E 2 → E 2) (up um : E 2 → ℝ),
       (∀ x ∈ JumpSet disk (spike r A), IsApproxJump (spike r A) x (ν x) (up x) (um x)) ∧
       ∀ p x, x ∈ face r p → ν x = outward p ∧ up x = 0 ∧ um x = A := by
  classical
  have hx (x : E 2) : ∃ ν up um, (x ∈ JumpSet disk (spike r A) →
      IsApproxJump (spike r A) x ν up um) ∧
      ∀ p, x ∈ face r p → ν = outward p ∧ up = 0 ∧ um = A := by
    by_cases hface : ∃ p, x ∈ face r p
    · obtain ⟨p,hp⟩ := hface
      refine ⟨outward p, 0, A, fun _ => face_jump hr hA hp, fun q hq => ?_⟩
      have h : p = q := by
        by_contra h
        exact (Set.disjoint_left.1 (pairwise_faces hr h)) hp hq
      simp [h]
    · by_cases hj : x ∈ JumpSet disk (spike r A)
      · obtain ⟨_,ν,up,um,hh⟩ := hj
        exact ⟨ν,up,um,fun _ => hh,fun p hp => (hface ⟨p,hp⟩).elim⟩
      · exact ⟨0,0,0,fun h => (hj h).elim, fun p hp => (hface ⟨p,hp⟩).elim⟩
  choose ν up um h using hx
  exact ⟨ν,up,um,fun x => (h x).1, fun p x => (h x).2 p⟩

lemma inner_outward (p : Fin 2 × Bool) (v : E 2) :
    inner ℝ (outward p) v = faceSign p.2 * v p.1 := by
  simp [outward, inner_smul_left, EuclideanSpace.inner_single_left]

lemma square_flux {r : ℝ} (hr : 0 < r) {φ : E 2 → E 2} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x in square r, div φ x ∂volume) =
      ∑ p : Fin 2 × Bool, ∫ x in face r p, inner ℝ (outward p) (φ x) ∂μH[1] := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => e (φ (e.symm y))
  let F' : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    fun y => e.toContinuousLinearMap ∘L fderiv ℝ φ (e.symm y) ∘L e.symm.toContinuousLinearMap
  let a : Fin 2 → ℝ := fun _ => -r
  let b : Fin 2 → ℝ := fun _ => r
  have hF (y : Fin 2 → ℝ) : HasFDerivAt F (F' y) y := by
    have h := (hφ.differentiable (by simp) (e.symm y)).hasFDerivAt
    exact e.hasFDerivAt.comp y (h.comp y e.symm.hasFDerivAt)
  have hDF (y : Fin 2 → ℝ) :
      (∑ i : Fin 2, F' y (Pi.single i 1) i) = div φ (e.symm y) := by
    rfl
  have hcd : Continuous (div φ) := by
    unfold div
    exact continuous_finsetSum _ fun i _ =>
      (EuclideanSpace.proj i).continuous.comp
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hsq : square r = e ⁻¹' Set.pi univ (fun i => Ioo (a i) (b i)) := by
    ext x
    simp [square, e, a, b]
  have hemb := e.toHomeomorph.measurableEmbedding
  have hpi : Set.pi univ (fun i => Ioo (a i) (b i)) =ᵐ[volume] Icc a b :=
    Measure.univ_pi_Ioo_ae_eq_Icc
  have hlhs : (∫ x in square r, div φ x ∂volume) =
      ∫ y in Icc a b, ∑ i : Fin 2, F' y (Pi.single i 1) i := by
    rw [hsq, ← setIntegral_congr_set hpi, ← hp.setIntegral_preimage_emb hemb]
    simp [hDF]
  have ha : a ≤ b := fun i => by dsimp [a,b]; linarith
  have hci : Continuous (fun y => ∑ i : Fin 2, F' y (Pi.single i 1) i) := by
    simp_rw [hDF]
    exact hcd.comp e.symm.continuous
  have hgauss := integral_divergence_of_hasFDerivAt_off_countable a b ha F F'
    (∅ : Set (Fin 2 → ℝ)) Set.countable_empty
    (e.continuous.comp (hφ.continuous.comp e.symm.continuous)).continuousOn
    (fun y _ => hF y) (hci.continuousOn.integrableOn_Icc)
  rw [hlhs,hgauss]
  have hparam (i : Fin 2) (s : Bool) :
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        F (i.insertNth (faceSign s * r) y) i) =
        ∫ t in Icc (-r) r, φ (chart r (i,s) t) i := by
    let q := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hq : MeasurePreserving q volume volume := volume_preserving_funUnique (Fin 1) ℝ
    have hi : q ⁻¹' Icc (-r) r = Icc (a ∘ i.succAbove) (b ∘ i.succAbove) := by
      ext y
      simp only [mem_preimage, mem_Icc, Pi.le_def, a, b, Function.comp_apply]
      constructor
      · rintro ⟨h₁,h₂⟩
        refine ⟨fun j => ?_, fun j => ?_⟩ <;> rw [Subsingleton.elim j (0 : Fin 1)] <;> assumption
      · rintro ⟨h₁,h₂⟩
        exact ⟨h₁ 0,h₂ 0⟩
    rw [← hq.setIntegral_preimage_emb q.measurableEmbedding, hi]
    congr 1
    funext y
    have H : e.symm (i.insertNth (faceSign s * r) y) = chart r (i,s) (q y) := by
      ext j
      by_cases h : j = i
      · subst j
        change (i.insertNth (faceSign s * r) y : Fin 2 → ℝ) i = _
        rw [Fin.insertNth_apply_same, (chart_coords r (i,s) (q y)).1]
      · rw [other_coord h, (chart_coords r (i,s) (q y)).2]
        have hj : i.succAbove (0 : Fin 1) = i.rev := by fin_cases i <;> decide
        rw [← hj]
        change (i.insertNth (faceSign s * r) y : Fin 2 → ℝ) (i.succAbove 0) = y 0
        exact Fin.insertNth_apply_succAbove _ _ _ _
    change φ (e.symm (i.insertNth (faceSign s * r) y)) i = _
    rw [H]
  have hface (i : Fin 2) (s : Bool) :
      (∫ x in face r (i,s), inner ℝ (outward (i,s)) (φ x) ∂μH[1]) =
        faceSign s * ∫ t in Icc (-r) r, φ (chart r (i,s) t) i := by
    rw [face_integral, setIntegral_congr_set Ioo_ae_eq_Icc]
    simp_rw [inner_outward, integral_const_mul]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ := hparam i true
  have h₂ := hparam i false
  simp only [faceSign, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul] at h₁ h₂
  rw [show b i = r from rfl, show a i = -r from rfl, h₁, h₂]
  simp [hface, faceSign, sub_eq_add_neg, add_comm]

lemma spike_trace {r A : ℝ} (hr : 0 < r) (hr1 : r < 1) {x : E 2} (hx : x ∈ frontier disk) :
    Tendsto (fun s : ℝ => (s ^ 2)⁻¹ *
      ∫ y in disk ∩ ball x s, |spike r A y - 0| ∂volume) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hnot : x ∉ closedSquare r := by
    rw [disk_frontier] at hx
    exact fun hc => (sphere_disjoint_ball (x := (0 : E 2)) (ε := 2)).le_bot ⟨hx, closedSquare_disk r hr hr1 hc⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (closedSquare_closed r).isOpen_compl x hnot
  apply zero_limit
  filter_upwards [small_r hδ] with s hs
  have h : (∫ y in disk ∩ ball x s, |spike r A y - 0| ∂volume) =
      ∫ y in disk ∩ ball x s, (0 : ℝ) ∂volume := by
    refine setIntegral_congr_fun (isOpen_ball.inter isOpen_ball).measurableSet fun y hy => ?_
    have hy' : y ∉ square r := fun hc => hb (ball_subset_ball hs.2.le hy.2) (square_subset_closed r hc)
    simp [spike, hy']
  rw [h]
  simp

lemma spike_ex {r A : ℝ} (hr : 0 < r) (hr1 : r < 1) (hA : 0 < A) :
    ∃ (ν : E 2 → E 2) (up um : E 2 → ℝ),
      SBVDecomp disk (spike r A) (fun _ => 0) ν up um ∧
      (∫ x in JumpSet disk (spike r A), |up x - um x| ∂μH[1]) ≤ 8 * r * A := by
  classical
  obtain ⟨ν,up,um,hj,hf⟩ := choose_jump hr hA
  have hμ := Measure.restrict_congr_set (jump_ae_faces hr hr1 hA)
  have hae : ∀ᵐ x ∂(μH[1] : Measure (E 2)).restrict (faces r), x ∈ faces r :=
    ae_restrict_mem (faces_measurable r)
  have hconst : (fun x => up x - um x) =ᵐ[(μH[1] : Measure (E 2)).restrict (faces r)]
      fun _ => -A := by
    filter_upwards [hae] with x hx
    obtain ⟨p,hp⟩ := mem_iUnion.1 hx
    obtain ⟨_,ha,hb⟩ := hf p x hp
    simp [ha,hb]
  have hnorm : AEStronglyMeasurable ν ((μH[1] : Measure (E 2)).restrict (faces r)) := by
    let v : E 2 → E 2 := fun x => ∑ p : Fin 2 × Bool, (face r p).indicator (fun _ => outward p) x
    have hm : Measurable v := Finset.measurable_sum _ fun p _ =>
      measurable_const.indicator (face_measurable r p)
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with x hx
    obtain ⟨p,hp⟩ := mem_iUnion.1 hx
    rw [(hf p x hp).1]
    change (∑ q : Fin 2 × Bool, (face r q).indicator (fun _ => outward q) x) = _
    rw [Finset.sum_eq_single p, indicator_of_mem hp]
    · intro q _ hqp
      exact indicator_of_notMem (fun hq =>
        (disjoint_left.mp (pairwise_faces hr hqp)) hq hp) _
    · simp
  have hInt : Integrable (fun x => up x - um x) ((μH[1] : Measure (E 2)).restrict (faces r)) :=
    (integrableOn_const (faces_finite r).ne : IntegrableOn (fun _ : E 2 => -A) (faces r) μH[1]).congr hconst.symm
  have hsp : IntegrableOn (spike r A) disk volume := by
    have hi : IntegrableOn (fun _ : E 2 => A) (square r) volume :=
      integrableOn_const (ne_top_of_le_ne_top (measure_ball_lt_top.ne)
        (measure_mono ((square_subset_closed r).trans (closedSquare_disk r hr hr1))))
    exact (hi.integrable_indicator (square_open r).measurableSet).integrableOn
  refine ⟨ν,up,um,?_,?_⟩
  · simp only [SBVDecomp, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, hμ]
    refine ⟨hsp, integrable_zero _ _ _, hj, hnorm, hInt, ?_⟩
    intro φ hφ _ _
    have hleft : (fun x => spike r A x * div φ x) =
        (square r).indicator (fun x => A * div φ x) := by
      funext x
      by_cases hx : x ∈ square r <;> simp [spike, hx]
    rw [hleft, setIntegral_indicator (square_open r).measurableSet,
      inter_eq_right.mpr ((square_subset_closed r).trans (closedSquare_disk r hr hr1)),
      integral_const_mul, square_flux hr hφ]
    simp only [inner_zero_left, integral_zero, neg_zero, zero_sub]
    unfold faces
    rw [integral_iUnion_fintype (face_measurable r) (pairwise_faces hr)]
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p _
      have heq : (∫ x in face r p, (up x - um x) * inner ℝ (ν x) (φ x) ∂μH[1]) =
          ∫ x in face r p, -A * inner ℝ (outward p) (φ x) ∂μH[1] := by
        refine setIntegral_congr_fun (face_measurable r p) fun x hx => ?_
        obtain ⟨hn,ha,hb⟩ := hf p x hx
        simp [hn,ha,hb]
      rw [heq,integral_const_mul]
      ring
    · intro p
      have hchart := chart_isometry r p
      have hcompact : IsCompact (chart r p '' Icc (-r) r) := isCompact_Icc.image hchart.continuous
      have hc : Continuous (fun x => -A * inner ℝ (outward p) (φ x)) :=
        continuous_const.mul (continuous_const.inner hφ.continuous)
      have hi : IntegrableOn (fun x => -A * inner ℝ (outward p) (φ x)) (face r p) μH[1] :=
        hc.continuousOn.integrableOn_of_subset_isCompact hcompact (face_measurable r p)
          (by
            rw [← chart_image]
            exact Set.image_mono Ioo_subset_Icc_self)
          (by rw [face_size]; exact ENNReal.ofReal_ne_top)
      refine hi.congr ?_
      filter_upwards [ae_restrict_mem (face_measurable r p)] with x hx
      obtain ⟨hn,ha,hb⟩ := hf p x hx
      simp [hn,ha,hb]
  · rw [hμ]
    have heq : (∫ x in faces r, |up x - um x| ∂μH[1]) =
        (μH[1] : Measure (E 2)).real (faces r) * A := by
      calc
        _ = ∫ x in faces r, A ∂μH[1] := by
          refine integral_congr_ae ?_
          filter_upwards [hconst] with x hx
          rw [hx, abs_neg, abs_of_pos hA]
        _ = _ := by simp
    rw [heq]
    have hm : (μH[1] : Measure (E 2)) (faces r) ≤ ENNReal.ofReal (8*r) := by
      apply (measure_iUnion_le _).trans
      rw [tsum_fintype]
      simp only [face_size, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Nat.reduceMul, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast 4, ← ENNReal.ofReal_mul (by norm_num)]
      push_cast
      ring_nf
      rfl
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by positivity)] at hm'
    exact mul_le_mul_of_nonneg_right hm' hA.le

end OMA.Mo214547

open OMA.S_mo_214547 OMA.Mo214547 Set Metric MeasureTheory Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214547.main) := by
  intro h
  obtain ⟨M,hM⟩ := h 2 (by norm_num) disk isOpen_ball isBounded_ball disk_smooth
    (by norm_num; exact disk_boundary_finite) 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  let A := max M 0 + 1
  let r := (16 * A)⁻¹
  have hA0 : 0 ≤ max M 0 := le_max_right _ _
  have hA : 0 < A := by dsimp [A]; linarith
  have hAM : M < A := by dsimp [A]; linarith [le_max_left M 0]
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [inv_lt_one₀ (by positivity)]
    dsimp [A]
    linarith
  obtain ⟨ν,up,um,hs,hjump⟩ := spike_ex hr hr1 hA
  have hsmall : 8 * r * A < 1 := by
    dsimp [r]
    have h : 8 * (16 * A)⁻¹ * A = 1 / 2 := by field_simp; norm_num
    linarith
  have ht : ∀ᵐ x ∂(μH[1] : Measure (E 2)).restrict (frontier disk), x ∈ frontier disk :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hb := hM (spike r A) (fun _ => 0) ν up um (fun _ => 0) hs
    (by
      norm_num
      filter_upwards [ht] with x hx
      simpa using (spike_trace (A := A) hr hr1 hx))
    ⟨0, by norm_num, Eventually.of_forall (by simp)⟩
    ⟨0, by norm_num, Eventually.of_forall (by simp)⟩
    (by norm_num; exact hjump.trans_lt hsmall)
  have hball : ball (0 : E 2) r ⊆ square r := by
    intro x hx i
    have hd := (coord_dist x 0 i).trans_lt hx
    simpa using (abs_lt.mp (show |x i| < r by simpa using hd))
  have hsub : square r ⊆ disk := (square_subset_closed r).trans (closedSquare_disk r hr hr1)
  have hp : (volume : Measure (E 2)) (square r) ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le (measure_ball_pos volume 0 hr) (measure_mono hball))
  have hq : ∀ᵐ x ∂(volume : Measure (E 2)).restrict (square r), |spike r A x| ≤ M :=
    ae_mono (Measure.restrict_mono_set _ hsub) hb
  have hzero : ∀ᵐ x ∂(volume : Measure (E 2)).restrict (square r), False := by
    filter_upwards [hq, ae_restrict_mem (square_open r).measurableSet] with x hx hsx
    exact (not_le_of_gt hAM) (by simpa [spike, indicator_of_mem hsx, abs_of_pos hA] using hx)
  exact hp (by simpa using hzero)
