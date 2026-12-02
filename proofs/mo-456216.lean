import OMAStatements.S_mo_456216

-- Problem: Has this metric been considered anywhere?
-- Upstream: formal-conjectures statements/mo-456216.lean:0 (declaration OMA.S_mo_456216.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)

open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_456216.iterateDist]
  · unfold OMA.S_mo_456216.iterateDist
    congr 1; funext x; congr 1; funext n; exact edist_comm _ _
  · unfold OMA.S_mo_456216.iterateDist
    refine iSup₂_le fun x n => ?_
    calc edist ((f^[n]) x) ((h^[n]) x)
        ≤ edist ((f^[n]) x) ((g^[n]) x) + edist ((g^[n]) x) ((h^[n]) x) :=
          edist_triangle _ _ _
      _ ≤ (⨆ x, ⨆ n : ℕ, edist ((f^[n]) x) ((g^[n]) x)) +
            (⨆ x, ⨆ n : ℕ, edist ((g^[n]) x) ((h^[n]) x)) :=
          add_le_add (le_iSup₂_of_le x n le_rfl) (le_iSup₂_of_le x n le_rfl)
  · constructor
    · intro hz
      funext x
      have h1 : edist ((f^[1]) x) ((g^[1]) x) ≤ OMA.S_mo_456216.iterateDist f g := by
        unfold OMA.S_mo_456216.iterateDist
        exact le_iSup₂_of_le x 1 le_rfl
      rw [hz] at h1
      have := le_antisymm h1 zero_le
      simpa using this
    · rintro rfl
      simp [OMA.S_mo_456216.iterateDist]
