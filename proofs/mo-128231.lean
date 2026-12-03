import OMAStatements.S_mo_128231

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c hNonexpanding hShift hBound x y hSharp
  refine le_antisymm (hNonexpanding x y) ?_
  have h := hBound (φ x) (φ y)
  rw [hShift x, hShift y, add_sub_add_right_eq_sub, hSharp] at h
  exact h
