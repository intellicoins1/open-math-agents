import OMAStatements.S_mo_456324

-- uses note #830293 (counterexample construction by @parton69)
-- Equilateral triangle of inradius 1: greedy radii 1, 1/3, 1/3 (sum 5/3); three disks of radius 3/5 fit (sum 9/5).


open OMA.S_mo_456324

namespace MO456324

private noncomputable def k : ℝ := Real.sqrt 3

private lemma k_sq : k ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private noncomputable def normals : Fin 3 → P :=
  ![(1, 0), (-1 / 2, k / 2), (-1 / 2, -k / 2)]

private noncomputable def vertices : Fin 3 → P :=
  ![(2, 0), (-1, k), (-1, -k)]

private noncomputable def centers : Fin 3 → P :=
  ![(0, 0), (4 / 3, 0), (-2 / 3, 2 * k / 3)]

private noncomputable def radii : Fin 3 → ℝ := ![1, 1 / 3, 1 / 3]

private noncomputable def other : Fin 3 → P :=
  ![(4 / 5, 0), (-2 / 5, 2 * k / 5), (-2 / 5, -2 * k / 5)]

private lemma is_triangle : triangle vertices normals (fun _ => 1) := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [normals, dot] <;> nlinarith [k_sq]
  · fin_cases i <;> norm_num [normals, vertices, dot] <;> nlinarith [k_sq]
  · intro j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [normals, vertices, dot] <;>
      nlinarith [k_sq]

private lemma greedy_fits : packing normals (fun _ => 1) centers radii := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [radii]
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [radii, normals, centers, dot] <;> nlinarith [k_sq]
  · intro j hj
    fin_cases i <;> fin_cases j <;> norm_num at hj <;> norm_num [radii, centers, dsq] <;>
      nlinarith [k_sq]

private lemma other_fits : packing normals (fun _ => 1) other (fun _ => (3 : ℝ) / 5) := by
  intro i
  refine ⟨by norm_num, ?_, ?_⟩
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [normals, other, dot] <;> nlinarith [k_sq]
  · intro j hj
    fin_cases i <;> fin_cases j <;> norm_num at hj <;> norm_num [other, dsq] <;>
      nlinarith [k_sq]

private lemma center_bound (z : P) (s : ℝ) (hw : ∀ j, s ≤ dot (normals j) z + 1) :
    s ≤ 1 ∧ dsq (0, 0) z ≤ 4 * (1 - s)^2 := by
  rcases z with ⟨x, y⟩
  let u := 1 - s + x
  let v := 1 - s - x / 2 + k * y / 2
  let w := 1 - s - x / 2 - k * y / 2
  have hu : 0 ≤ u := by
    have h := hw 0
    norm_num [normals, dot] at h
    dsimp [u]
    linarith
  have hv : 0 ≤ v := by
    have h := hw 1
    norm_num [normals, dot] at h
    dsimp [v]
    linarith
  have hw' : 0 ≤ w := by
    have h := hw 2
    change s ≤ (-1 / 2) * x + (-k / 2) * y + 1 at h
    dsimp [w]
    linarith
  constructor
  · dsimp [u, v, w] at hu hv hw'
    linarith
  · have hsum : 0 ≤ u * v + v * w + w * u := by positivity
    have heq : 4 * (u * v + v * w + w * u) =
        12 * (1 - s)^2 - 3 * x^2 - k^2 * y^2 := by
      dsimp [u, v, w]
      ring
    rw [k_sq] at heq
    norm_num [dsq]
    linarith

private lemma greedy_largest (i : Fin 3) (z : P) (s : ℝ)
    (h : fits normals (fun _ => 1) centers radii i z s) : s ≤ radii i := by
  obtain ⟨hs, hwall, hprior⟩ := h
  obtain ⟨hunit, hnorm⟩ := center_bound z s hwall
  by_cases hi : i = 0
  · simpa [hi, radii] using hunit
  · have hgap := hprior 0 (Fin.pos_iff_ne_zero.mpr hi)
    have hdist : (1 + s)^2 ≤ dsq (0, 0) z := by simpa [radii, centers] using hgap
    have hsmall : s ≤ 1 / 3 := by
      by_contra hn
      have hleft : 0 < (1 + s) - 2 * (1 - s) := by linarith
      have hright : 0 < (1 + s) + 2 * (1 - s) := by linarith
      nlinarith [mul_pos hleft hright]
    fin_cases i <;> simp_all [radii]

end MO456324

open MO456324

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := by
  intro h
  have hsum := h vertices normals (fun _ => 1) is_triangle 3 centers radii greedy_fits
    greedy_largest other (fun _ => 3 / 5) other_fits
  simp only [Fin.sum_univ_three, radii, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsum
  nlinarith [Real.pi_pos]
