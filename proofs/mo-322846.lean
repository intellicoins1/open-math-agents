import OMAStatements.S_mo_322846

open scoped BigOperators

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_322846.main := by
  change (∑ f : Fin 3 → Fin 3,
    |Matrix.det (Matrix.of fun i j : Fin 3 => if f i = j then (1 : ℤ) else 0)|) = 6
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  decide
