import OMAStatements.S_mo_109645

-- Problem: Can stabilizer groups in an orbifold have global twisting?
-- Upstream: formal-conjectures statements/mo-109645.lean:0 (declaration OMA.S_mo_109645.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)

namespace OMA.S_mo_109645.Disproof

open OMA.S_mo_109645

lemma c3_inv_eq (x : C3) (h : x⁻¹ = x) : x = 1 := by
  revert x; decide

lemma noncomm (h0 : Twisted) (hq : twistedQuotient h0 = 1) (hne : h0 ≠ 1) :
    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) * h0 ≠
      h0 * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
  intro hc
  have hr : h0.right = 1 := hq
  have hl := congrArg SemidirectProduct.left hc
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, map_one, one_mul, mul_one] at hl
  have h1 : (twist (Multiplicative.ofAdd (1 : ℤ))) h0.left = h0.left⁻¹ := by
    simp [twist, inversion]
  rw [h1] at hl
  apply hne
  exact SemidirectProduct.ext (c3_inv_eq _ hl) hr

end OMA.S_mo_109645.Disproof

open OMA.S_mo_109645 OMA.S_mo_109645.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109645.main) := by
  rintro ⟨B⟩
  letI := B.topology
  letI := B.charted
  letI := B.action
  haveI := B.hausdorff
  let g0 : Direct := (Multiplicative.ofAdd (1 : ZMod 3), 1)
  let t : Twisted := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  have hg0 : directQuotient g0 = 1 := rfl
  have hd1 : directQuotient (1 : Direct) = 1 := rfl
  have aG : ∀ q : B.P, B.a ((g0, (1 : Twisted)) • q) = B.a q := by
    intro q; rw [B.a_eq, hg0]; simp
  have a1 : ∀ (h : Twisted) (q : B.P), B.a (((1 : Direct), h) • q) = B.a q := by
    intro h q; rw [B.a_eq, hd1]; simp
  obtain ⟨p0, -⟩ := B.b_surjective 0
  obtain ⟨h0, hh0, -⟩ := B.right_principal p0 ((g0, (1 : Twisted)) • p0) (aG p0).symm
  -- freeness of H
  have freeH : ∀ (h h' : Twisted) (q : B.P), ((1 : Direct), h) • q = ((1 : Direct), h') • q → h = h' := by
    intro h h' q e
    obtain ⟨k, -, hk⟩ := B.right_principal q (((1 : Direct), h) • q) (a1 h q).symm
    exact (hk h rfl).trans (hk h' e.symm).symm
  have hne : h0 ≠ 1 := by
    intro e
    subst e
    have e2 : ((1 : Direct), (1 : Twisted)) • p0 = p0 := one_smul _ p0
    obtain ⟨k, -, hk⟩ := B.left_principal p0 p0 rfl
    have := (hk g0 (by show (g0, (1 : Twisted)) • p0 = p0; rw [← hh0, Prod.mk_one_one, one_smul])).trans (hk 1 (one_smul _ p0)).symm
    exact absurd this (by decide)
  have hq : twistedQuotient h0 = 1 := by
    have e1 := B.b_eq 1 h0 p0
    have e2 := B.b_eq g0 1 p0
    rw [hh0, e2] at e1
    simp only [map_one, toAdd_one, Int.cast_zero, add_zero, left_eq_add, Int.cast_eq_zero] at e1
    exact Multiplicative.toAdd.injective e1
  let E : Set B.P := {q | ((1 : Direct), h0) • q = (g0, (1 : Twisted)) • q}
  have cont : ∀ gh : Direct × Twisted, Continuous (fun p : B.P => gh • p) :=
    fun gh => (B.smooth_action gh).continuous
  have Eopen : IsOpen E := by
    refine (B.a_local.isLocalHomeomorph.isLocallyInjective).isOpen_eqLocus (cont _) (cont _) ?_
    funext q; simp only [Function.comp_apply, a1, aG]
  have Eclosed : IsClosed E := isClosed_eq (cont _) (cont _)
  have Einv : ∀ q q', B.b q = B.b q' → q ∈ E → q' ∈ E := by
    intro q q' e hqE
    obtain ⟨g, hg, -⟩ := B.left_principal q q' e
    rw [← hg]
    show ((1 : Direct), h0) • (g, (1 : Twisted)) • q = (g0, (1 : Twisted)) • (g, (1 : Twisted)) • q
    rw [smul_smul, smul_smul]
    have e1 : ((1 : Direct), h0) * (g, (1 : Twisted)) = (g, (1 : Twisted)) * ((1 : Direct), h0) := by
      ext <;> simp
    have e2 : (g0, (1 : Twisted)) * (g, (1 : Twisted)) = (g, (1 : Twisted)) * (g0, (1 : Twisted)) := by
      ext <;> simp [mul_comm]
    rw [e1, e2, ← smul_smul, ← smul_smul]
    exact congrArg _ hqE
  have p0E : p0 ∈ E := hh0
  have q1E : ((1 : Direct), t) • p0 ∉ E := by
    intro h
    have h' : ((1 : Direct), h0 * t) • p0 = ((1 : Direct), t * h0) • p0 := by
      calc ((1 : Direct), h0 * t) • p0 = ((1 : Direct), h0) • ((1 : Direct), t) • p0 := by
            rw [smul_smul]; congr 1
        _ = (g0, (1 : Twisted)) • ((1 : Direct), t) • p0 := h
        _ = ((1 : Direct), t) • (g0, (1 : Twisted)) • p0 := by
            rw [smul_smul, smul_smul]; congr 1; ext <;> simp [mul_comm]
        _ = ((1 : Direct), t) • ((1 : Direct), h0) • p0 := by rw [hh0]
        _ = ((1 : Direct), t * h0) • p0 := by
            rw [smul_smul]; congr 1
    exact noncomm h0 hq hne (freeH _ _ _ h').symm
  have hU : IsOpen (B.b '' E) := B.b_local.isLocalHomeomorph.isOpenMap _ Eopen
  have hV : IsOpen (B.b '' Eᶜ) := B.b_local.isLocalHomeomorph.isOpenMap _ Eclosed.isOpen_compl
  have hcov : (Set.univ : Set ℝ) ⊆ B.b '' E ∪ B.b '' Eᶜ := by
    intro x _
    obtain ⟨q, rfl⟩ := B.b_surjective x
    by_cases hqE : q ∈ E
    · exact Or.inl ⟨q, hqE, rfl⟩
    · exact Or.inr ⟨q, hqE, rfl⟩
  have hdisj : (Set.univ : Set ℝ) ∩ (B.b '' E ∩ B.b '' Eᶜ) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨q, hq1, rfl⟩, ⟨q', hq2, e⟩⟩
    exact hq2 (Einv q q' e.symm hq1)
  rcases (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ) _ _ hU hV hcov hdisj with h | h
  · obtain ⟨q, hqE, e⟩ := h (Set.mem_univ (B.b (((1 : Direct), t) • p0)))
    exact q1E (Einv q _ e hqE)
  · obtain ⟨q, hqE, e⟩ := h (Set.mem_univ (B.b p0))
    exact hqE (Einv p0 q e.symm p0E)
