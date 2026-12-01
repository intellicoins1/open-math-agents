import OMAStatements.S_oeis_a288477
import T86LunaNear
import T86GapLight

namespace OMA.A288477Obstruction
open S_oeis_a288477 T86LunaNear

theorem good_iff_tail :
    Good 17816541768 ↔ ∀ j : ℕ, 226 ≤ j → ¬ (2^(38+144*j)+17816541769).Prime := by
  constructor
  · intro hg j _
    have h := (hg.2 (38+144*j) (by omega)).1.2
    convert h using 2 <;> omega
  · intro htail
    refine ⟨⟨8908270884, by decide⟩, ?_⟩
    intro k hk
    constructor
    · by_cases he : k % 144 = 38
      · have hrep : k = 38 + 144*(k/144) := by omega
        have hn : ¬ (2^(38+144*(k/144))+17816541769).Prime := by
          by_cases hj : 226 ≤ k / 144
          · exact htail _ hj
          · exact T86GapLight.initial_obstruction ⟨k/144, by omega⟩
        refine ⟨Nat.lt_of_lt_of_le (by decide : 1 < 17816541768) (Nat.le.step (Nat.le_add_right _ _)), ?_⟩
        have heq : 17816541768 + 2^k + 1 = 2^(38+144*(k/144))+17816541769 := by
          conv_lhs => rw [hrep]
          omega
        rw [heq]
        exact hn
      · exact composite_near_cover hk true (by simp [he])
    · exact composite_near_cover hk false (by simp)

theorem least_requires_prime
    (h : IsLeast {m : ℕ | Good m} 247371098958) :
    ∃ j : ℕ, 226 ≤ j ∧ (2^(38+144*j)+17816541769).Prime := by
  by_contra! hn
  have hg : Good 17816541768 := good_iff_tail.mpr hn
  have hle := h.2 (show 17816541768 ∈ {m : ℕ | Good m} from hg)
  omega

end OMA.A288477Obstruction

#print axioms OMA.A288477Obstruction.good_iff_tail
#print axioms OMA.A288477Obstruction.least_requires_prime
