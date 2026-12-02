import OMAStatements.S_mo_322846

-- Problem: Maximizing an integral w.r.t. a measure on the unit sphere
-- Upstream: formal-conjectures statements/mo-322846.lean:0 (declaration OMA.S_mo_322846.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma sum_fin3_fun (g : (Fin 3 → Fin 3) → ℤ) :
    ∑ f, g f = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, g ![a, b, c] := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => Fin 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 => Fin 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 => Fin 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique]
  congr 1

theorem OMA.solution : type_of% @OMA.S_mo_322846.main := by
  show (∑ f : Fin 3 → Fin 3,
      |Matrix.det (Matrix.of fun i j : Fin 3 => if f i = j then (1 : ℤ) else 0)|) = 6
  rw [sum_fin3_fun]
  simp [Fin.sum_univ_three, Matrix.det_fin_three]
