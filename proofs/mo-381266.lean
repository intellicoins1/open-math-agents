import OMAStatements.S_mo_381266

-- Problem: Bounds on minimum solutions to empirical and theoretical objective functions
-- Upstream: formal-conjectures statements/mo-381266.lean:0 (declaration OMA.S_mo_381266.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.MO381266

open OMA.S_mo_381266

lemma emp_least (n : ℕ) (hn : 0 < n) (c : ℝ) :
    IsLeast (empirical (fun _ : Fin n => c) (fun _ => c)) (c * c) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · refine ⟨fun _ => c * c, fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro i j; simp
    · intro i j; simp
    · intro i j; simp
    · simp
      field_simp
  · rintro v ⟨f, g, df, dg, h1, -, -, rfl⟩
    rw [le_div_iff₀ hnr, ← Finset.sum_add_distrib]
    have : ∑ _i : Fin n, c * c ≤ ∑ i, (f i + g i) :=
      Finset.sum_le_sum (fun i _ => h1 i i)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using this

lemma sq_sc : StrongConvexOn Set.univ 1 (fun x : ℝ => x ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  have : (fun x : ℝ => x ^ 2 / 2 - (1 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ => 0 := by
    funext x; rw [Real.norm_eq_abs, sq_abs]; ring
  rw [this]
  exact convexOn_const 0 convex_univ

lemma pop_least (a : ℝ) : IsLeast (population a) (a ^ 2 / 2) := by
  constructor
  · refine ⟨fun x => x ^ 2 / 2, fun x => x ^ 2 / 2, sq_sc, sq_sc, ?_, ?_⟩
    · intro x y; nlinarith [sq_nonneg (x - y)]
    · ring
  · rintro v ⟨f, g, -, -, h, rfl⟩
    have h0 := h 0 0
    have ha := h a a
    linarith [show a ^ 2 = a * a by ring]

end OMA.MO381266

theorem OMA.solution : type_of% @OMA.S_mo_381266.main := by
  intro n hn B
  set m := max B 0
  have hm0 : 0 ≤ m := le_max_right _ _
  have hmB : B ≤ m := le_max_left _ _
  refine ⟨m + 2, by linarith, (m + 2) ^ 2 / 2, 0 * 0, (m + 2) * (m + 2),
    OMA.MO381266.pop_least _, OMA.MO381266.emp_least n hn 0,
    OMA.MO381266.emp_least n hn _, ?_, ?_⟩
  · nlinarith [sq_nonneg m]
  · nlinarith [sq_nonneg m]
