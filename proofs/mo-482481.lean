import OMAStatements.S_mo_482481
import Mathlib

-- Problem: Relationship between characteristic polynomials of a matrix and its adjoint representation
-- Upstream: formal-conjectures statements/mo-482481.lean:0 (declaration OMA.S_mo_482481.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial Matrix

namespace OMA482481


def adMat {R : Type} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun p q => B p.1 q.1 * (if p.2 = q.2 then 1 else 0)
    - (if p.1 = q.1 then 1 else 0) * B q.2 p.2

lemma adMat_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (φ : R →+* S) :
    (adMat B).map φ = adMat (B.map φ) := by
  ext p q
  simp only [adMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma stdBasis_repr' {F : Type} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (Matrix.stdBasis F (Fin n) (Fin n)).repr M (i, j) = M i j := by
  simp [Matrix.stdBasis]

lemma toMatrix_ad {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n)) (Matrix.stdBasis F (Fin n) (Fin n))
      (LinearMap.mulLeft F A - LinearMap.mulRight F A) = adMat A := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [LinearMap.toMatrix_apply, stdBasis_eq_single, stdBasis_repr']
  show (A * single k l (1 : F) - single k l (1 : F) * A) i j = adMat A (i, j) (k, l)
  have e1 : (A * single k l (1 : F)) i j = A i k * (if j = l then 1 else 0) := by
    rcases eq_or_ne j l with rfl | h
    · simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, Matrix.single_apply, h, Ne.symm h]
  have e2 : (single k l (1 : F) * A) i j = (if i = k then 1 else 0) * A l j := by
    rcases eq_or_ne i k with rfl | h
    · simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, Matrix.single_apply, h, Ne.symm h]
  rw [Matrix.sub_apply, e1, e2]
  rfl

lemma det_shift {K : Type} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (h : N.charpoly = ∏ j, (X - C (ev j))) (e : K) :
    ((X - C e) • (1 : Matrix (Fin n) (Fin n) K[X]) + N.map C).det
      = ∏ j, (X - C (e - ev j)) := by
  let φ : K[X] →+* K[X] := (aeval (C e - X : K[X])).toRingHom
  have h1 : (X - C e) • (1 : Matrix (Fin n) (Fin n) K[X]) + N.map C
      = -(φ.mapMatrix (charmatrix N)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [φ] <;> ring
    · simp [φ, hij]
  rw [h1, det_neg, ← RingHom.map_det, ← Matrix.charpoly, h, map_prod]
  rw [Fintype.card_fin, show ((-1 : K[X]) ^ n) = ∏ _j : Fin n, (-1 : K[X]) by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [φ] <;> ring

lemma core {K : Type} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (h : B.charpoly = ∏ i, (X - C (ev i))) :
    (adMat B).charpoly = ∏ i, ∏ j, (X - C (ev i - ev j)) := by
  let T : Matrix (Fin n) (Fin n) K[X] := (X : K[X]) • 1 + Bᵀ.map C
  let f : K[X][X] →+* Matrix (Fin n) (Fin n) K[X] :=
    eval₂RingHom' (algebraMap K[X] _) T (fun a => Algebra.commutes a T)
  have hfX : f X = T := eval₂_X _ _
  have hfC : ∀ a, f (C a) = algebraMap K[X] _ a := fun a => eval₂_C _ _
  have key : charmatrix (adMat B) = Matrix.comp _ _ _ _ K[X] ((charmatrix (B.map C)).map f) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.comp_apply, Matrix.map_apply, charmatrix_apply, charmatrix_apply, map_sub, hfC]
    simp only [adMat, Matrix.of_apply, Matrix.map_apply]
    rcases eq_or_ne i k with rfl | hik <;> rcases eq_or_ne j l with rfl | hjl
    · simp [hfX, T, Matrix.algebraMap_matrix_apply] <;> ring
    · simp [hfX, T, Matrix.algebraMap_matrix_apply, hjl, hjl.symm] <;> ring
    · simp [hfX, T, Matrix.algebraMap_matrix_apply, hik, hik.symm] <;> ring
    · simp [hfX, T, Matrix.algebraMap_matrix_apply, hik, hik.symm, hjl, hjl.symm] <;> ring
  rw [Matrix.charpoly, key, ← Matrix.det_det, ← Matrix.charpoly, charpoly_map, h]
  have hdet : ∀ p : Fin n → K[X][X], (f (∏ i, p i)).det = ∏ i, (f (p i)).det :=
    fun p => map_prod ((Matrix.detMonoidHom).comp (f : K[X][X] →* Matrix (Fin n) (Fin n) K[X])) p _
  rw [Polynomial.map_prod, hdet]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub, hfX, hfC,
    ← det_shift Bᵀ ev (by rw [charpoly_transpose, h]) (ev i)]
  congr 1
  simp only [T, Algebra.algebraMap_eq_smul_one, sub_smul]
  abel

end OMA482481

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin n) (Fin n)),
    OMA482481.toMatrix_ad, ← Matrix.charpoly_map, OMA482481.adMat_map]
  apply OMA482481.core
  rw [Matrix.charpoly_map, h]
