import OMAStatements.S_arxiv_2403_02079

-- Problem: The ultimate upper bound on the injectivity radius of the Stiefel manifold
-- Upstream: formal-conjectures statements/arxiv-2403.02079.lean:0 (declaration OMA.S_arxiv_2403_02079.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Counterexample: p = 2, k = 1, beta = 8. Two distinct tangent vectors (A, B) and (A, -B)
-- of speed sqrt 340 * pi / 25 < pi have the same image, since both block matrices are
-- 2 pi times the cross-product matrix of a unit vector, whose exponential is the identity.

open scoped Matrix.Norms.Frobenius

namespace OMAX

abbrev ι := Fin 2 ⊕ Fin 1

abbrev TC := Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ

abbrev Fr := Matrix ι (Fin 2) ℝ

def stdF : Fr := fun i j => if i = Sum.inl j then 1 else 0

def tang (v : TC) : Prop := v.1.transpose = -v.1

noncomputable def spd (β : ℝ) (v : TC) : ℝ :=
  Real.sqrt (β * (∑ i, ∑ j, (v.1 i j) ^ 2) + (∑ i, ∑ j, (v.2 i j) ^ 2))

noncomputable def sexp (β : ℝ) (v : TC) : Fr :=
  NormedSpace.exp (Matrix.fromBlocks ((2 * β) • v.1) (-v.2.transpose) v.2 0) *
    stdF * NormedSpace.exp ((1 - 2 * β) • v.1)

noncomputable def myIR (β : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧
    let ball := {v : TC | tang v ∧ spd β v < r}
    Set.InjOn (sexp β) ball ∧
      ∀ v ∈ ball, ∀ w : TC, tang w →
        HasDerivAt (fun t : ℝ => sexp β (v + t • w)) (0 : Fr) 0 → w = 0}

def c3 : ι → Fin 3 := Sum.elim (fun i => (Fin.castSucc i : Fin 3)) (fun _ => 2)

def hat (a b d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, -d, b; d, 0, -a; -b, a, 0]

def K (a b d : ℝ) : Matrix ι ι ℝ := fun i j => hat a b d (c3 i) (c3 j)

lemma K_cube' (a b d : ℝ) :
    K a b d * K a b d * K a b d = -((a ^ 2 + b ^ 2 + d ^ 2) • K a b d) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [K, hat, c3, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma K_cube (a b d : ℝ) (h : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    K a b d * K a b d * K a b d = -K a b d := by
  rw [K_cube', h, one_smul]

noncomputable def phi (N : Matrix ι ι ℝ) (hN : N * N * N = -N) : ℂ × ℝ →+* Matrix ι ι ℝ where
  toFun x := x.1.re • (-(N * N)) + x.1.im • N + x.2 • (1 + N * N)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im, add_smul]
    abel
  map_mul' x y := by
    have h1 : N * N * N * N = -(N * N) := by rw [hN]; noncomm_ring
    have h2 : N * (N * N) = -N := by rw [← mul_assoc, hN]
    have h3 : N * N * (N * N) = -(N * N) := by rw [← mul_assoc, h1]
    simp only [Prod.fst_mul, Prod.snd_mul, Complex.mul_re, Complex.mul_im, add_mul, mul_add,
      smul_mul_smul_comm, mul_neg, neg_mul, neg_neg, mul_one, one_mul, h2, h3, hN]
    simp only [sub_smul, add_smul]
    module

lemma phi_cont (N : Matrix ι ι ℝ) (hN : N * N * N = -N) : Continuous (phi N hN) := by
  show Continuous (fun x : ℂ × ℝ => x.1.re • (-(N * N)) + x.1.im • N + x.2 • (1 + N * N))
  fun_prop

lemma exp_two_pi (N : Matrix ι ι ℝ) (hN : N * N * N = -N) :
    NormedSpace.exp ((2 * Real.pi) • N) = 1 := by
  have e1 : phi N hN ((2 * Real.pi : ℝ) * Complex.I, 0) = (2 * Real.pi) • N := by
    change (((2 * Real.pi : ℝ) : ℂ) * Complex.I).re • (-(N * N)) +
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I).im • N + (0 : ℝ) • (1 + N * N) = _
    simp
  have e2 : (NormedSpace.exp ((2 * Real.pi : ℝ) * Complex.I, (0 : ℝ)) : ℂ × ℝ) = 1 := by
    ext
    · rw [show (NormedSpace.exp ((2 * Real.pi : ℝ) * Complex.I, (0 : ℝ))).1 =
          RingHom.fst ℂ ℝ (NormedSpace.exp ((2 * Real.pi : ℝ) * Complex.I, (0 : ℝ))) from rfl,
        NormedSpace.map_exp (RingHom.fst ℂ ℝ) continuous_fst]
      change NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1
      rw [← Complex.exp_eq_exp_ℂ]
      push_cast
      exact Complex.exp_two_pi_mul_I
    · rw [show (NormedSpace.exp ((2 * Real.pi : ℝ) * Complex.I, (0 : ℝ))).2 =
          RingHom.snd ℂ ℝ (NormedSpace.exp ((2 * Real.pi : ℝ) * Complex.I, (0 : ℝ))) from rfl,
        NormedSpace.map_exp (RingHom.snd ℂ ℝ) continuous_snd]
      change NormedSpace.exp (0 : ℝ) = 1
      exact NormedSpace.exp_zero
  have h3 := NormedSpace.map_exp (phi N hN) (phi_cont N hN) (((2 * Real.pi : ℝ) : ℂ) * Complex.I, 0)
  rw [e2, map_one, e1] at h3
  exact h3.symm

end OMAX

open OMAX in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_02079.main) := by
  intro h
  have h1 : myIR 8 = min (Real.sqrt (2 * 8) * Real.pi) Real.pi :=
    (h 2 le_rfl 8 (by norm_num)).1
  have hs : Real.sqrt (2 * 8) = 4 := by
    rw [show (2 * 8 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, min_eq_right (by nlinarith [Real.pi_pos])] at h1
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -(3 * Real.pi / 25); 3 * Real.pi / 25, 0] with hA
  set B : Matrix (Fin 1) (Fin 2) ℝ := !![-(14 * Real.pi / 25), 0] with hB
  set v : TC := (A, B)
  set w : TC := (A, -B)
  have hv : sexp 8 v = stdF * NormedSpace.exp ((1 - 2 * 8 : ℝ) • A) := by
    have : Matrix.fromBlocks ((2 * 8 : ℝ) • A) (-B.transpose) B 0 =
        (2 * Real.pi) • K 0 (7 / 25) (24 / 25) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [hA, hB, K, hat, c3] <;> ring
    simp only [sexp, v]
    rw [this, exp_two_pi _ (K_cube _ _ _ (by norm_num)), Matrix.one_mul]
  have hw : sexp 8 w = stdF * NormedSpace.exp ((1 - 2 * 8 : ℝ) • A) := by
    have : Matrix.fromBlocks ((2 * 8 : ℝ) • A) (-(-B).transpose) (-B) 0 =
        (2 * Real.pi) • K 0 (-(7 / 25)) (24 / 25) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [hA, hB, K, hat, c3] <;> ring
    simp only [sexp, w]
    rw [this, exp_two_pi _ (K_cube _ _ _ (by norm_num)), Matrix.one_mul]
  have hsp : ∀ u : TC, u = v ∨ u = w → spd 8 u = Real.sqrt (340 * Real.pi ^ 2 / 625) := by
    rintro u (rfl | rfl) <;> unfold spd <;> congr 1 <;> simp [v, w, hA, hB, Fin.sum_univ_two] <;> ring
  have hlt : Real.sqrt (340 * Real.pi ^ 2 / 625) < Real.pi := by
    rw [Real.sqrt_lt' Real.pi_pos]
    nlinarith [Real.pi_pos]
  have htA : tang v := by
    show A.transpose = -A
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA]
  have hle : myIR 8 ≤ Real.sqrt (340 * Real.pi ^ 2 / 625) := by
    apply Real.sSup_le _ (Real.sqrt_nonneg _)
    rintro r ⟨-, hinj, -⟩
    by_contra hr
    replace hr := not_le.mp hr
    have hvw : v = w := hinj ⟨htA, by rw [hsp v (Or.inl rfl)]; exact hr⟩
      ⟨htA, by rw [hsp w (Or.inr rfl)]; exact hr⟩ (by rw [hv, hw])
    have := congrArg (fun u : TC => u.2 0 0) hvw
    simp [v, w, hB] at this
    linarith [Real.pi_pos]
  linarith
