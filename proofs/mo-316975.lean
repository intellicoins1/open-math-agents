import OMAStatements.S_mo_316975

-- uses note #1052482
namespace OMA.S_mo_316975

def bounded {K : Type} [NormedField K] {n : ℕ} (c : Fin n → K) : Set (Fin n → K) :=
  {v | ∀ i, ‖v i‖ ≤ ‖c i‖}

lemma box_basisFun {K : Type} [NormedField K] {n : ℕ} (c : Fin n → K)
    (hc : ∀ i, c i ≠ 0) : box (Pi.basisFun K (Fin n)) c = bounded c := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have h := congrFun ((Pi.basisFun K (Fin n)).repr_sum_self (fun j => x j * c j)) i
    simp only [Pi.basisFun_repr] at h
    change ‖(∑ j, (x j * c j) • Pi.basisFun K (Fin n) j) i‖ ≤ ‖c i‖
    rw [h, norm_mul]
    simpa using mul_le_mul_of_nonneg_right (hx i) (norm_nonneg (c i))
  · intro hv
    refine ⟨fun i => v i / c i, ?_, ?_⟩
    · intro i
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hc i)), one_mul]
      exact hv i
    · simpa only [div_mul_cancel₀ _ (hc _), Pi.basisFun_repr] using
        ((Pi.basisFun K (Fin n)).sum_repr v).symm

lemma bounded_subset {K : Type} [NormedField K] {n : ℕ} (c d : Fin n → K) :
    bounded c ⊆ bounded d ↔ ∀ i, ‖c i‖ ≤ ‖d i‖ := by
  constructor
  · intro h
    exact h (show c ∈ bounded c from fun _ => le_rfl)
  · intro h v hv i
    exact (hv i).trans (h i)

lemma image_smul_bounded {K : Type} [NormedField K] {n : ℕ} (a : K) (ha : a ≠ 0)
    (c : Fin n → K) : (fun v => a • v) '' bounded c = bounded (a • c) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩ i
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hw i) (norm_nonneg a)
  · intro hv
    refine ⟨fun i => v i / a, ?_, ?_⟩
    · intro i
      have hi := hv i
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul] at hi
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr ha), mul_comm]
      exact hi
    · funext i
      simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀, ha]

lemma image_mulVec_smul {K : Type} [NormedField K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (a : K) (S : Set (Fin n → K)) :
    M.mulVec '' ((fun v => a • v) '' S) = (fun v => a • v) '' (M.mulVec '' S) := by
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr (fun v _ => Matrix.mulVec_smul M a v)

lemma sameType_powers {K : Type} [NormedField K] {n : ℕ} (a : K) (ha : a ≠ 0)
    (k : Fin n → ℕ) (hk : ∑ i, k i = n) :
    SameType (box (Pi.basisFun K (Fin n)) 1) (box (Pi.basisFun K (Fin n)) (fun i => a ^ k i)) := by
  refine ⟨Pi.basisFun K (Fin n), _, fun i => pow_ne_zero (k i) ha, rfl, rfl, a, ha, ?_⟩
  rw [Finset.prod_pow_eq_pow_sum, hk, norm_pow]

lemma sqDist_powers {K : Type} [NormedField K] (a : K) (ha : a ≠ 0)
    (k : Fin 6 → ℕ) (hk : ∑ i, (k i : ℝ) = 6)
    (hs : ∑ i, ((k i : ℝ) - 1) ^ 2 = 6) :
    SqDist (box (Pi.basisFun K (Fin 6)) 1) (box (Pi.basisFun K (Fin 6)) (fun i => a ^ k i))
      (6 * (Real.log ‖a‖) ^ 2) := by
  refine ⟨Pi.basisFun K (Fin 6), _, fun i => pow_ne_zero (k i) ha, rfl, rfl, ?_⟩
  simp only [norm_pow, Real.log_pow]
  rw [← Finset.sum_mul, hk]
  calc
    _ = ∑ i, ((k i : ℝ) - 1) ^ 2 * (Real.log ‖a‖) ^ 2 := by rw [← Finset.sum_mul, hs]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

end OMA.S_mo_316975

open OMA.S_mo_316975

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316975.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k : Fin 6 → ℕ := ![0, 0, 0, 2, 2, 2]
  let l : Fin 6 → ℕ := ![0, 0, 1, 1, 1, 3]
  let e := Pi.basisFun ℚ_[2] (Fin 6)
  let X := box e 1
  let Y := box e (fun i => (2 : ℚ_[2]) ^ k i)
  let Z := box e (fun i => (2 : ℚ_[2]) ^ l i)
  have hp : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hnorm : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
    simpa [one_div] using (Padic.norm_p (p := 2))
  have hXYType : SameType X Y := sameType_powers 2 hp k (by decide)
  have hXZType : SameType X Z := sameType_powers 2 hp l (by decide)
  have hXXType : SameType X X :=
    ⟨e, 1, by simp, rfl, rfl, 1, one_ne_zero, by simp⟩
  have hXYDist : SqDist X Y (6 * (Real.log ‖(2 : ℚ_[2])‖) ^ 2) :=
    sqDist_powers 2 hp k (by norm_num [k, Fin.sum_univ_succ])
      (by norm_num [k, Fin.sum_univ_succ])
  have hXZDist : SqDist X Z (6 * (Real.log ‖(2 : ℚ_[2])‖) ^ 2) :=
    sqDist_powers 2 hp l (by norm_num [l, Fin.sum_univ_succ])
      (by norm_num [l, Fin.sum_univ_succ])
  obtain ⟨g, a, b, ha, hb, hgX, hgY⟩ :=
    h 2 ℚ_[2] 6 (by decide) X Y X Z hXYType hXXType hXZType ⟨_, hXYDist, hXZDist⟩
  have hX : X = bounded (1 : Fin 6 → ℚ_[2]) := box_basisFun 1 (by simp)
  have hY : Y = bounded (fun i => (2 : ℚ_[2]) ^ k i) :=
    box_basisFun _ (fun i => pow_ne_zero (k i) hp)
  have hZ : Z = bounded (fun i => (2 : ℚ_[2]) ^ l i) :=
    box_basisFun _ (fun i => pow_ne_zero (l i) hp)
  have hkval (i : Fin 6) : k i = 0 ∨ k i = 2 := by
    fin_cases i <;> decide
  have hlo : (fun v => (2 : ℚ_[2]) ^ 2 • v) '' X ⊆ Y := by
    rw [hX, hY, image_smul_bounded _ (pow_ne_zero 2 hp), bounded_subset]
    intro i
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, norm_pow, hnorm]
    rcases hkval i with hi | hi <;> norm_num [hi]
  have hhi : Y ⊆ X := by
    rw [hX, hY, bounded_subset]
    intro i
    simp only [Pi.one_apply, norm_one, norm_pow, hnorm]
    rcases hkval i with hi | hi <;> norm_num [hi]
  have lower := Set.image_mono (f := Matrix.mulVec (g : Matrix (Fin 6) (Fin 6) ℚ_[2])) hlo
  have upper := Set.image_mono (f := Matrix.mulVec (g : Matrix (Fin 6) (Fin 6) ℚ_[2])) hhi
  rw [image_mulVec_smul, hgX, hgY, hX, hZ, image_smul_bounded a ha, image_smul_bounded b hb,
    image_smul_bounded _ (pow_ne_zero 2 hp), bounded_subset] at lower
  rw [hgY, hgX, hX, hZ, image_smul_bounded a ha, image_smul_bounded b hb, bounded_subset] at upper
  have h5 := lower (5 : Fin 6)
  have h0 := upper (0 : Fin 6)
  have hl5 : l (5 : Fin 6) = 3 := by decide
  have hl0 : l (0 : Fin 6) = 0 := by decide
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, norm_mul, norm_pow,
    hnorm, hl5, hl0] at h5 h0
  norm_num at h5 h0
  linarith [norm_pos_iff.mpr ha]
