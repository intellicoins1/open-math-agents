import OMAStatements.S_mo_57324

-- Problem: Involution on sextic polynomials?
-- Upstream: formal-conjectures statements/mo-57324.lean:0 (declaration OMA.S_mo_57324.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace K57324
open OMA.S_mo_57324
universe u

lemma value_unique {F : Type u} [Field F] {n d : VarPoly F} (hd : d ≠ 0)
    {x : I → AlgebraicClosure F} {z w : AlgebraicClosure F}
    (hz : hasValue n d x z) (hw : hasValue n d x w) : z = w := by
  obtain ⟨p, q, h1, h2, h3⟩ := hz
  obtain ⟨p', q', h1', h2', h3'⟩ := hw
  have e : p * q' = p' * q := by
    apply mul_right_cancel₀ hd
    linear_combination (-q') * h1 + q * h1'
  have e2 := congrArg (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x) e
  rw [map_mul, map_mul, h3, h3'] at e2
  have h4 := mul_ne_zero h2 h2'
  apply mul_right_cancel₀ h4
  linear_combination e2

lemma value_perm {F : Type u} [Field F] {n d : VarPoly F} (hd : d ≠ 0) {g : G}
    (hg : fixesFraction n d g) (y : I → AlgebraicClosure F) {z : AlgebraicClosure F}
    (hz : hasValue n d (fun j => y (g j)) z) : hasValue n d y z := by
  obtain ⟨p, q, h1, h2, h3⟩ := hz
  have hev : ∀ s : VarPoly F, MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) y
      (MvPolynomial.rename (fun i => g i) s)
      = MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) (fun j => y (g j)) s := by
    intro s
    exact MvPolynomial.eval₂Hom_rename _ _ _ s
  refine ⟨MvPolynomial.rename (fun i => g i) p, MvPolynomial.rename (fun i => g i) q, ?_, ?_, ?_⟩
  · have hd' : MvPolynomial.rename (fun i => g i) d ≠ 0 := by
      intro h
      apply hd
      apply MvPolynomial.rename_injective (fun i => g i) g.injective
      rw [h, map_zero]
    have h4 := congrArg (MvPolynomial.rename (fun i => g i)) h1
    rw [map_mul, map_mul] at h4
    unfold fixesFraction at hg
    apply mul_right_cancel₀ hd'
    linear_combination (-(MvPolynomial.rename (fun i => g i) q)) * hg + d * h4
  · rw [hev]; exact h2
  · rw [hev, hev]; exact h3

lemma eval_rootPoly {K : Type u} [Field K] (a : I → K) (x : K) :
    (rootPoly 1 a).eval x = (x - a 0) * (x - a 1) * (x - a 2) * (x - a 3) * (x - a 4) * (x - a 5) := by
  simp [rootPoly, Fin.prod_univ_six]

theorem key (F : Type u) [Field F] : ¬ hasInvolution F := by
  classical
  rintro ⟨n, d, H, r, T, hd, hH, -, htr, -, -, hT⟩
  let ι := algebraMap F (AlgebraicClosure F)
  let P : Polynomial F := Polynomial.X ^ 5 * (Polynomial.X - Polynomial.C 1)
  have hPm : P.Monic := (Polynomial.monic_X_pow 5).mul (Polynomial.monic_X_sub_C 1)
  have hPd : P.natDegree = 6 := by
    simp only [P]
    rw [Polynomial.natDegree_mul (pow_ne_zero 5 Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero 1),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_X_sub_C]
  let a : I → AlgebraicClosure F := fun i => if i = 5 then 1 else 0
  have hPa : P.map ι = rootPoly (ι P.leadingCoeff) a := by
    rw [hPm.leadingCoeff]
    have a5 : a 5 = 1 := rfl
    have a0 : a 0 = 0 := rfl
    have a1 : a 1 = 0 := rfl
    have a2 : a 2 = 0 := rfl
    have a3 : a 3 = 0 := rfl
    have a4 : a 4 = 0 := rfl
    simp only [rootPoly, P, Fin.prod_univ_six, a0, a1, a2, a3, a4, a5, map_one, map_zero, sub_zero,
      one_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub,
      Polynomial.map_one]
    ring
  obtain ⟨hTd, hTT, h1⟩ := hT P hPd
  obtain ⟨b, hb, hTb⟩ := h1 a hPa
  have hbb : ∀ i j, b i = b j := by
    intro i j
    obtain ⟨⟨h, hh⟩, hij⟩ := htr ((r j)⁻¹ 5) ((r i)⁻¹ 5)
    change h ((r j)⁻¹ 5) = (r i)⁻¹ 5 at hij
    have heq : ∀ k, a (r j k) = a (r i (h k)) := by
      intro k
      have : r j k = 5 ↔ r i (h k) = 5 := by
        constructor
        · intro e
          have : k = (r j)⁻¹ 5 := by rw [← e]; simp
          rw [this, hij]; simp
        · intro e
          have h2 : h k = (r i)⁻¹ 5 := by rw [← e]; simp
          rw [← hij] at h2
          rw [h.injective h2]; simp
      simp only [a]
      by_cases hk : r j k = 5
      · rw [if_pos hk, if_pos (this.mp hk)]
      · rw [if_neg hk, if_neg (fun e => hk (this.mpr e))]
    have hj := hb j
    have hfun : (fun k => a (r j k)) = (fun k => (fun m => a (r i m)) (h k)) := funext heq
    rw [hfun] at hj
    have hj' := value_perm hd ((hH h).mp hh) (fun m => a (r i m)) hj
    exact value_unique hd (hb i) hj'
  obtain ⟨-, -, h2⟩ := hT (T P) hTd
  obtain ⟨c, hc, hTc⟩ := h2 b hTb
  rw [hTT, hPm.leadingCoeff, map_one] at hTc
  have hcc : ∀ i, c i = c 0 := by
    intro i
    have e1 := hc i
    have e0 := hc 0
    have hf : (fun j => b (r i j)) = (fun j => b (r 0 j)) := funext fun j => hbb _ _
    rw [hf] at e1
    exact value_unique hd e1 e0
  have ev : ∀ x, (P.map ι).eval x = (x - c 0) ^ 6 := by
    intro x
    rw [hTc, eval_rootPoly, hcc 1, hcc 2, hcc 3, hcc 4, hcc 5]
    ring
  have e0 := ev 0
  have e1 := ev 1
  simp [P] at e0 e1
  have z0 : c 0 = 0 := by
    have := e0.symm
    simpa using this
  rw [z0] at e1
  simp at e1

end K57324

theorem OMA.solution : type_of% @OMA.S_mo_57324.main := by
  rintro ⟨F, hF, h⟩
  exact K57324.key F h
