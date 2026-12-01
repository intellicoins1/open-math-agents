import OMAStatements.S_mo_403711

/-!
The weighted-walk approach is due to parton69. Here the binary recurrence
acts on functions of a height, using the transpose of the polynomial operator.
This gives the three walk coefficients directly from evaluations at adjacent heights.
-/
-- uses note #821800

namespace Mo403711Sequence

open OMA.S_mo_403711
open scoped BigOperators

private abbrev Heights := ℕ → ℝ
private abbrev Operator := Module.End ℝ Heights

private def shift : Operator where
  toFun f h := f (h+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def diff (p : ℝ) : Operator where
  toFun f h := (1 + p*h) * f h + (h:ℝ) * f (h-1)
  map_add' f g := by funext h; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext h; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

private def scale (p : ℝ) : Operator := 1 + p • shift

private theorem shift_diff (p : ℝ) : shift * diff p = diff p * shift + scale p := by
  apply LinearMap.ext
  intro f
  funext h
  cases h <;>
    simp [Module.End.mul_apply, shift, diff, scale, Nat.cast_succ] <;> ring

private theorem scale_diff (p : ℝ) : scale p * diff p = diff p * scale p + p • scale p := by
  change (1 + p • shift) * diff p = diff p * (1 + p • shift) + p • scale p
  rw [add_mul, smul_mul_assoc, shift_diff, mul_add, mul_smul_comm, smul_add, one_mul, mul_one]
  abel

private def block (p q : ℝ) (k : ℕ) : Operator :=
  diff p ^ k * scale p + q • (diff p ^ (k+1) * shift)

private theorem block_diff (p q : ℝ) (k : ℕ) :
    block p q k * diff p = p • block p q k + q • diff p ^ (k+1) + block p q (k+1) := by
  simp only [block, add_mul, smul_mul_assoc, mul_assoc, scale_diff, shift_diff,
    mul_add, mul_smul_comm, smul_add]
  rw [← mul_assoc (diff p ^ k) (diff p) (scale p),
    ← mul_assoc (diff p ^ (k+1)) (diff p) shift, ← pow_succ, ← pow_succ]
  simp only [scale, mul_add, mul_one, mul_smul_comm, smul_add, smul_smul]
  rw [mul_comm q p]
  abel

private def evolve (p q : ℝ) : Operator := block p q 1

private def origin : Heights := fun h => if h = 0 then 1 else 0

private theorem block_origin (p q : ℝ) (k : ℕ) :
    block p q k origin = (diff p ^ k) origin := by
  have hs : shift origin = 0 := by funext h; simp [shift, origin]
  simp [block, scale, Module.End.mul_apply, hs]

private def index : ℕ → ℕ
  | 0 => 0
  | n+1 => 4 * index n + 1

private theorem index_formula (n : ℕ) : index n = (4^n - 1)/3 := by
  have h : 4^n = 3 * index n + 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ih, index]; ring
  omega

private theorem sequence_representation (a : ℕ → ℝ → ℝ → ℝ)
    (zero : ∀ p q, a 0 p q = 1)
    (odd : ∀ n p q, a (2*n+1) p q = a n p q)
    (even : ∀ i b p q, a (2^(i+1)*(2*b+1)) p q =
      p*a (2^i*(2*b+1)) p q + q*a (2^(i+1)*b) p q + a (2^i*(4*b+1)) p q)
    (p q : ℝ) (n i : ℕ) :
    a (2^i * index n) p q = ((evolve p q ^ n) ((diff p ^ i) origin)) 0 := by
  induction n generalizing i with
  | zero =>
    simp only [index, mul_zero, zero, pow_zero, Module.End.one_apply]
    induction i with
    | zero => simp [origin]
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      simpa [diff] using ih
  | succ n ih =>
    have block_representation (i k : ℕ) :
        a (2^i * (2^(k+1) * index n + 1)) p q =
          ((evolve p q ^ n) (block p q k ((diff p ^ i) origin))) 0 := by
      induction i generalizing k with
      | zero =>
        simp only [pow_zero, one_mul, Module.End.one_apply, block_origin]
        rw [show 2^(k+1) * index n + 1 = 2 * (2^k * index n) + 1 by
          rw [pow_succ]; ring, odd]
        exact ih k
      | succ i hi =>
        rw [pow_succ' (diff p), Module.End.mul_apply, ← Module.End.mul_apply (block p q k),
          block_diff]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← hi k, ← hi (k+1)]
        have hir := ih (k+1+i)
        rw [pow_add (diff p), Module.End.mul_apply] at hir
        rw [← hir]
        have h₁ : 2^(k+1) * index n + 1 = 2*(2^k * index n)+1 := by
          rw [pow_succ]; ring
        have h₂ : 2^(k+1+1) * index n + 1 = 4*(2^k * index n)+1 := by
          rw [pow_succ, pow_succ]; ring
        have h₃ : 2^(k+1+i) * index n = 2^(i+1) * (2^k * index n) := by
          rw [show k+1+i = i+1+k by omega, pow_add]; ring
        rw [h₂, h₃, h₁]
        exact even i (2^k * index n) p q
    rw [pow_succ (evolve p q), Module.End.mul_apply, index]
    exact block_representation i 1

private def upper (p q : ℝ) (h : ℕ) : ℝ :=
  (1+p*h) * (p+q+p*q*h)

private def diagonal (p q : ℝ) (h : ℕ) : ℝ :=
  1 + (2*p+2*q-p*q)*h + 2*p*q*(h:ℝ)^2

private def lower (q : ℝ) (h : ℕ) : ℝ :=
  h * (1 + q*((h:ℝ)-1))

private theorem evolve_at (p q : ℝ) (f : Heights) (h : ℕ) :
    evolve p q f h =
      upper p q h * f (h+1) + diagonal p q h * f h + lower q h * f (h-1) := by
  obtain _ | _ | h := h <;>
    simp [evolve, block, scale, pow_succ, Module.End.mul_apply, shift, diff,
      Nat.cast_succ, upper, diagonal, lower] <;> ring

private def rise (p q : ℝ) (h : ℕ) : ℝ :=
  ((h:ℝ)+1) * (1+p*h) * (1+q*h) * (p+q+p*q*h)

private theorem upper_lower (p q : ℝ) (h : ℕ) :
    upper p q h * lower q (h+1) = rise p q h := by
  simp only [upper, lower, rise, Nat.cast_succ]
  ring

private def descend (f : Heights) : Heights
  | 0 => 0
  | h+1 => f h

private def walk (up flat : Heights) : ℕ → Heights
  | 0 => origin
  | n+1 => fun h =>
    up h * walk up flat n (h+1) + flat h * walk up flat n h + descend (walk up flat n) h

private def factor (q : ℝ) : Heights
  | 0 => 1
  | h+1 => lower q (h+1) * factor q h

private theorem evolve_walk (p q : ℝ) (n h : ℕ) :
    ((evolve p q ^ n) origin) h = factor q h * walk (rise p q) (diagonal p q) n h := by
  induction n generalizing h with
  | zero =>
    cases h <;> simp [walk, origin, factor]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, evolve_at, ih, ih, ih]
    cases h with
    | zero =>
      simp only [walk]
      rw [← upper_lower p q 0]
      norm_num [factor, lower, descend]
    | succ h =>
      simp only [walk, descend, Nat.succ_sub_one]
      rw [← upper_lower]
      simp only [factor]
      ring

private theorem walk_symmetry (p q : ℝ) (n : ℕ) :
    walk (rise p q) (diagonal p q) n = walk (rise q p) (diagonal q p) n := by
  have hu : rise p q = rise q p := by funext h; unfold rise; ring
  have hd : diagonal p q = diagonal q p := by funext h; unfold diagonal; ring
  rw [hu, hd]

private noncomputable def dyckWeight (q : ℝ) (h : ℕ) : ℝ :=
  ((h:ℝ)+1) * (1 + q*h/2)

private noncomputable def dyck (q : ℝ) : ℕ → Heights := walk (dyckWeight q) (fun _ => 0)

private theorem dyck_step (q : ℝ) (t h : ℕ) :
    dyck q (t+1) h = dyckWeight q h * dyck q t (h+1) + descend (dyck q t) h := by
  simp [dyck, walk]

private theorem dyck_length (q : ℝ) (t h : ℕ) (short : t < h) : dyck q t h = 0 := by
  induction t generalizing h with
  | zero => simp [dyck, walk, origin, Nat.ne_of_gt short]
  | succ t ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [dyck_step, descend, ih (h+2) (by omega), ih h (by omega)]
      ring

private theorem dyck_equal (q : ℝ) (h : ℕ) : dyck q h h = 1 := by
  induction h with
  | zero => simp [dyck, walk, origin]
  | succ h ih =>
    rw [dyck_step, descend, dyck_length q h (h+2) (by omega), ih]
    ring

private theorem dyck_pair (q : ℝ) (t h : ℕ) :
    dyck q (t+2) (2*h) =
      rise 2 q h * dyck q t (2*(h+1)) + diagonal 2 q h * dyck q t (2*h) +
        descend (fun j => dyck q t (2*j)) h := by
  cases h with
  | zero =>
    change dyck q (t+1+1) 0 =
      rise 2 q 0 * dyck q t 2 + diagonal 2 q 0 * dyck q t 0 + 0
    rw [dyck_step, dyck_step q t 1]
    simp only [descend, dyckWeight, rise, diagonal, Nat.zero_add, Nat.cast_zero, Nat.cast_one]
    ring
  | succ h =>
    simp only [Nat.mul_succ, Nat.add_assoc, dyck_step, descend]
    push_cast
    unfold dyckWeight rise diagonal
    push_cast
    ring

private theorem dyck_contract (q : ℝ) (n h : ℕ) :
    dyck q (2*n) (2*h) = walk (rise 2 q) (diagonal 2 q) n h := by
  induction n generalizing h with
  | zero => simp [dyck, walk, origin]
  | succ n ih =>
    rw [Nat.mul_succ, dyck_pair, ih, ih, walk]
    congr 1
    cases h with
    | zero => rfl
    | succ h => exact ih h

private theorem weight_specialize (q : ℝ) (h : ℕ) :
    (weight h).eval (q-1) = dyckWeight q h := by
  simp [weight, dyckWeight]
  ring

private theorem row_paths (q : ℝ) (n h : ℕ) :
    (row n h).eval (q-1) = dyck q (2*n+h) h := by
  induction n generalizing h with
  | zero => simp [row, dyck_equal]
  | succ n ihn =>
    induction h with
    | zero =>
      simp only [row, Nat.zero_add, Finset.sum_range_one, Polynomial.eval_mul, weight_specialize, ihn]
      rw [show 2*(n+1) = (2*n+1)+1 by omega, dyck_step q (2*n+1) 0, descend, add_zero]
    | succ h ihh =>
      have split : row (n+1) (h+1) = row (n+1) h + weight (h+1) * row n (h+2) := by
        simpa only [row] using
          (Finset.sum_range_succ (fun j => weight j * row n (j+1)) (h+1))
      rw [split, Polynomial.eval_add, Polynomial.eval_mul, weight_specialize, ihn, ihh,
        show 2*(n+1)+(h+1) = (2*n+(h+2))+1 by omega, dyck_step, descend,
        show 2*n+(h+2) = 2*(n+1)+h by omega, add_comm]

private theorem row_degree_bound (n h : ℕ) : (row n h).natDegree ≤ n := by
  have weight_degree (j : ℕ) : (weight j).natDegree ≤ 1 := by
    unfold weight
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by simp)
    · simp
  induction n generalizing h with
  | zero => simp [row]
  | succ n ih =>
    rw [row]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact Polynomial.natDegree_mul_le.trans (by have := weight_degree j; have := ih (j+1); omega)

private theorem triangle_eval (q : ℝ) (n : ℕ) :
    (row n 0).eval (q-1) = ∑ k ∈ Finset.range (n+1), (q-1)^(n-k) * T n k := by
  have bound : (row n 0).natDegree < n+1 := Nat.lt_succ_of_le (row_degree_bound n 0)
  rw [Polynomial.eval_eq_sum_range' bound, ← Finset.sum_range_reflect]
  simp [T, mul_comm]

theorem exact_solution : type_of% @OMA.S_mo_403711.main := by
  intro a zero odd even n q
  dsimp only
  rw [← index_formula]
  have represent (p r : ℝ) :
      a (index n) p r = walk (rise p r) (diagonal p r) n 0 := by
    simpa only [pow_zero, one_mul, Module.End.one_apply, evolve_walk, factor] using
      sequence_representation a zero odd even p r n 0
  constructor
  · rw [represent, represent, walk_symmetry 2 q]
  · rw [represent, walk_symmetry q 2, ← dyck_contract, ← triangle_eval, row_paths]
    rfl

end Mo403711Sequence

theorem OMA.solution : type_of% @OMA.S_mo_403711.main := Mo403711Sequence.exact_solution
