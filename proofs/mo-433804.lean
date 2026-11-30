import OMAStatements.S_mo_433804

-- uses note #758461
namespace OMA.MO433804

open Matrix
open scoped Matrix

abbrev Vec := Fin 3 → ℝ

lemma frame (R G : Vec) (hR : R ⬝ᵥ R = 1) (hG : G ⬝ᵥ G = 1)
    (hRG : |R ⬝ᵥ G| < 1) :
    ∃ e r g : Vec, e ⬝ᵥ e = 1 ∧ r ⬝ᵥ r = 1 ∧ g ⬝ᵥ g = 1 ∧
      R ⬝ᵥ e = 0 ∧ G ⬝ᵥ e = 0 ∧ R ⬝ᵥ r = 0 ∧ G ⬝ᵥ g = 0 ∧
      e ⬝ᵥ r = 0 ∧ e ⬝ᵥ g = 0 ∧ r ⬝ᵥ g = R ⬝ᵥ G := by
  have hK : 0 < 1 - (R ⬝ᵥ G) ^ 2 := by
    rcases abs_lt.mp hRG with ⟨hl, hu⟩
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1 + R ⬝ᵥ G by linarith)]
  let d : ℝ := Real.sqrt (1 - (R ⬝ᵥ G) ^ 2)
  have hd : d ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  have hd2 : d ^ 2 = 1 - (R ⬝ᵥ G) ^ 2 := Real.sq_sqrt hK.le
  let e : Vec := d⁻¹ • (R ⨯₃ G)
  have hRe : R ⬝ᵥ e = 0 := by simp [e, dotProduct_smul]
  have hGe : G ⬝ᵥ e = 0 := by simp [e, dotProduct_smul]
  have he : e ⬝ᵥ e = 1 := by
    simp only [e, smul_dotProduct, dotProduct_smul, cross_dot_cross, hR, hG,
      dotProduct_comm G R, smul_eq_mul, ← pow_two, one_pow]
    rw [← hd2]
    field_simp
  refine ⟨e, R ⨯₃ e, G ⨯₃ e, he, ?_, ?_, hRe, hGe, dot_self_cross R e,
    dot_self_cross G e, dot_cross_self R e, dot_cross_self G e, ?_⟩
  · simp [cross_dot_cross, hR, he, hRe]
  · simp [cross_dot_cross, hG, he, hGe]
  · simp [cross_dot_cross, he, hRe]

open Set

lemma zero_between {x y u v : ℝ} {f : ℝ → ℝ}
    (hu : u ∈ Icc x y) (hv : v ∈ Icc x y) (hf : ContinuousOn f (Icc x y))
    (h : f u * f v ≤ 0) :
    ∃ t ∈ Icc x y, f t = 0 := by
  rcases mul_nonpos_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact isPreconnected_Icc.intermediate_value hv hu hf ⟨h₂, h₁⟩
  · exact isPreconnected_Icc.intermediate_value hu hv hf ⟨h₁, h₂⟩

lemma zero_on_branches {x y u : ℝ} {f g : ℝ → ℝ} (hu : u ∈ Icc x y)
    (hf : ContinuousOn f (Icc x y)) (hg : ContinuousOn g (Icc x y))
    (hx : f x = g x) (h : (f u + g u) * (f x + f y) ≤ 0) :
    ∃ t ∈ Icc x y, f t = 0 ∨ g t = 0 := by
  by_contra! hn
  have hxy : x ≤ y := hu.1.trans hu.2
  have hs (j : ℝ → ℝ) (hj : ContinuousOn j (Icc x y))
      (hnj : ∀ t ∈ Icc x y, j t ≠ 0) {t : ℝ} (ht : t ∈ Icc x y) :
      0 < j x * j t := by
    by_contra! hbad
    obtain ⟨z, hz, hzero⟩ := zero_between (left_mem_Icc.mpr hxy) ht hj hbad
    exact hnj z hz hzero
  have hfu := hs f hf (fun t ht => (hn t ht).1) hu
  have hgu := hs g hg (fun t ht => (hn t ht).2) hu
  have hfy := hs f hf (fun t ht => (hn t ht).1) (right_mem_Icc.mpr hxy)
  rw [← hx] at hgu
  have hp : 0 < (f x * (f u + g u)) * (f x * (f x + f y)) := by
    apply mul_pos
    · rw [mul_add]
      exact add_pos hfu hgu
    · rw [mul_add]
      linarith [mul_self_nonneg (f x)]
  have heq : (f x * (f u + g u)) * (f x * (f x + f y)) =
      (f x) ^ 2 * ((f u + g u) * (f x + f y)) := by ring
  rw [heq] at hp
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)) hp

def quad (k L M : ℝ) : ℝ := L ^ 2 + (k * M) ^ 2

-- Multiplying the blue-circle equation by quad removes the denominator.
def residual (k c D E A B C L M δ : ℝ) : ℝ :=
  D * (A * (c * L - δ * (k * M)) + C * (c * (k * M) + δ * L)) -
    E * (A * L + B * M) * quad k L M

-- A half-turn negates both ring points when the full path is available.
lemma root_circle (k c D E A B C : ℝ) (hk : k ^ 2 < 1) (hkc : c ^ 2 ≤ k ^ 2) :
    ∃ L M δ : ℝ, L ^ 2 + M ^ 2 = 1 ∧ c ^ 2 ≤ quad k L M ∧
      δ ^ 2 = quad k L M - c ^ 2 ∧ residual k c D E A B C L M δ = 0 := by
  let L := Real.cos
  let M := Real.sin
  have hLM (t : ℝ) : L t ^ 2 + M t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hQ (t : ℝ) : c ^ 2 ≤ quad k (L t) (M t) := by
    have hform : quad k (L t) (M t) = k ^ 2 + (1 - k ^ 2) * L t ^ 2 := by
      unfold quad
      nlinarith [congrArg (fun z : ℝ => k ^ 2 * z) (hLM t)]
    rw [hform]
    exact hkc.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _)))
  let δ (t : ℝ) := Real.sqrt (quad k (L t) (M t) - c ^ 2)
  let f (t : ℝ) := residual k c D E A B C (L t) (M t) (δ t)
  have hf : Continuous f := by
    dsimp [f, residual, δ, quad, L, M]
    fun_prop
  have hends : f Real.pi = -f 0 := by
    norm_num [f, residual, δ, quad, L, M, Real.cos_pi, Real.sin_pi]
    ring
  have hprod : f 0 * f Real.pi ≤ 0 := by
    rw [hends]
    nlinarith [sq_nonneg (f 0)]
  obtain ⟨t, _, ht⟩ := zero_between (left_mem_Icc.mpr Real.pi_pos.le)
    (right_mem_Icc.mpr Real.pi_pos.le) hf.continuousOn hprod
  exact ⟨L t, M t, δ t, hLM t, hQ t, Real.sq_sqrt (sub_nonneg.mpr (hQ t)), ht⟩

-- The two square-root branches meet when quad reaches c squared.
lemma root_clipped (k c D E A B C : ℝ) (hk : k ^ 2 < c ^ 2) (hc : c ^ 2 < 1)
    (hD₀ : D * c - E ≤ 0) (hD₁ : 0 ≤ D * c - E * c ^ 2) :
    ∃ L M δ : ℝ, L ^ 2 + M ^ 2 = 1 ∧ c ^ 2 ≤ quad k L M ∧
      δ ^ 2 = quad k L M - c ^ 2 ∧ residual k c D E A B C L M δ = 0 := by
  have hd : 0 < 1 - k ^ 2 := by linarith
  let T := Real.sqrt ((1 - c ^ 2) / (1 - k ^ 2))
  have hT₀ : 0 ≤ T := Real.sqrt_nonneg _
  have hT₂ : T ^ 2 = (1 - c ^ 2) / (1 - k ^ 2) := Real.sq_sqrt (by positivity)
  have hT₁ : T ≤ 1 := by
    have hratio : (1 - c ^ 2) / (1 - k ^ 2) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    nlinarith
  have hTrel : (1 - k ^ 2) * T ^ 2 = 1 - c ^ 2 := by
    rw [hT₂]
    field_simp
  let L (t : ℝ) := Real.sqrt (1 - t ^ 2)
  have ht₂ {t : ℝ} (ht : t ∈ Icc (-T) T) : t ^ 2 ≤ T ^ 2 := by
    have h₁ : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have h₂ : 0 ≤ T + t := by linarith [ht.1]
    nlinarith [mul_nonneg h₁ h₂]
  have hL₂ {t : ℝ} (ht : t ∈ Icc (-T) T) : L t ^ 2 = 1 - t ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [ht₂ ht, mul_nonneg (sub_nonneg.mpr hT₁) (show 0 ≤ 1 + T by positivity)]
  have hQform {t : ℝ} (ht : t ∈ Icc (-T) T) :
      quad k (L t) t = 1 - (1 - k ^ 2) * t ^ 2 := by
    rw [quad, hL₂ ht]
    ring
  have hQ {t : ℝ} (ht : t ∈ Icc (-T) T) : c ^ 2 ≤ quad k (L t) t := by
    rw [hQform ht, ← sub_sub_self 1 (c ^ 2), ← hTrel]
    linarith [mul_le_mul_of_nonneg_left (ht₂ ht) hd.le]
  have hI : -T ≤ T := by linarith
  have hm : -T ∈ Icc (-T) T := left_mem_Icc.mpr hI
  have hp : T ∈ Icc (-T) T := right_mem_Icc.mpr hI
  have hzero : 0 ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT₀, hT₀⟩
  have hQm : quad k (L (-T)) (-T) = c ^ 2 := by rw [hQform hm, neg_sq, hTrel]; ring
  have hQp : quad k (L T) T = c ^ 2 := by rw [hQform hp, hTrel]; ring
  have hLm : L (-T) = L T := by simp [L]
  have hδm : Real.sqrt (quad k (L (-T)) (-T) - c ^ 2) = 0 := by simp [hQm]
  let δ (t : ℝ) := Real.sqrt (quad k (L t) t - c ^ 2)
  let f (t : ℝ) := residual k c D E A B C (L t) t (δ t)
  let g (t : ℝ) := residual k c D E A B C (L t) t (-δ t)
  have hf : Continuous f := by dsimp [f, residual, δ, quad, L]; fun_prop
  have hg : Continuous g := by dsimp [g, residual, δ, quad, L]; fun_prop
  have hfg : f (-T) = g (-T) := by simp [f, g, δ, hδm]
  have hsum₀ : f 0 + g 0 = 2 * A * (D * c - E) := by
    simp [f, g, residual, L, quad]
    ring
  have hsum₁ : f (-T) + f T = 2 * A * L T * (D * c - E * c ^ 2) := by
    simp only [f, residual, δ, hQm, hQp, sub_self, Real.sqrt_zero]
    rw [hLm]
    ring
  have hprod : (f 0 + g 0) * (f (-T) + f T) ≤ 0 := by
    rw [hsum₀, hsum₁]
    calc
      _ = (4 * A ^ 2 * L T) * ((D * c - E) * (D * c - E * c ^ 2)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        (mul_nonpos_of_nonpos_of_nonneg hD₀ hD₁)
  obtain ⟨t, ht, h⟩ := zero_on_branches hzero hf.continuousOn hg.continuousOn hfg hprod
  have hδ : δ t ^ 2 = quad k (L t) t - c ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (hQ ht))
  have hLM : L t ^ 2 + t ^ 2 = 1 := by rw [hL₂ ht]; ring
  rcases h with h | h
  · exact ⟨L t, t, δ t, hLM, hQ ht, hδ, h⟩
  · exact ⟨L t, t, -δ t, hLM, hQ ht, by simpa only [neg_sq] using hδ, h⟩

lemma lift (R G B e r g : Vec) (c D E L M δ : ℝ)
    (he : e ⬝ᵥ e = 1) (hr : r ⬝ᵥ r = 1) (hg : g ⬝ᵥ g = 1)
    (hRe : R ⬝ᵥ e = 0) (hGe : G ⬝ᵥ e = 0)
    (hRr : R ⬝ᵥ r = 0) (hGg : G ⬝ᵥ g = 0)
    (her : e ⬝ᵥ r = 0) (heg : e ⬝ᵥ g = 0)
    (hc : 0 < c) (hLM : L ^ 2 + M ^ 2 = 1) (hQ : c ^ 2 ≤ quad (r ⬝ᵥ g) L M)
    (hδ : δ ^ 2 = quad (r ⬝ᵥ g) L M - c ^ 2)
    (hzero : residual (r ⬝ᵥ g) c D E (B ⬝ᵥ e) (B ⬝ᵥ r) (B ⬝ᵥ g) L M δ = 0) :
    ∃ X Y : Vec, X ⬝ᵥ X = 1 ∧ Y ⬝ᵥ Y = 1 ∧ X ⬝ᵥ Y = c ∧
      R ⬝ᵥ X = 0 ∧ G ⬝ᵥ Y = 0 ∧ D * (B ⬝ᵥ Y) - E * (B ⬝ᵥ X) = 0 := by
  let p := (r ⬝ᵥ g) * M
  let Q := quad (r ⬝ᵥ g) L M
  have hQform : Q = L ^ 2 + p ^ 2 := rfl
  have hQpos : 0 < Q := (pow_pos hc 2).trans_le hQ
  change δ ^ 2 = Q - c ^ 2 at hδ
  let U := (c * L - δ * p) / Q
  let V := (c * p + δ * L) / Q
  have hUV : U ^ 2 + V ^ 2 = 1 := by
    dsimp [U, V]
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hQpos.ne'), one_mul]
    calc
      _ = (c ^ 2 + δ ^ 2) * Q := by rw [hQform]; ring
      _ = Q ^ 2 := by rw [hδ]; ring
  have hdot : L * U + p * V = c := by
    dsimp [U, V]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hQpos.ne', hQform]
    ring
  let X : Vec := L • e + M • r
  let Y : Vec := U • e + V • g
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [X, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      he, hr, her, dotProduct_comm r e]
    linear_combination hLM
  · simp only [Y, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      he, hg, heg, dotProduct_comm g e]
    linear_combination hUV
  · simp only [X, Y, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      he, her, heg, dotProduct_comm r e]
    unfold p at hdot
    linear_combination hdot
  · simp [X, dotProduct_add, dotProduct_smul, hRe, hRr]
  · simp [Y, dotProduct_add, dotProduct_smul, hGe, hGg]
  · simp only [X, Y, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hU : Q * U = c * L - δ * p := by dsimp [U]; field_simp
    have hV : Q * V = c * p + δ * L := by dsimp [V]; field_simp
    apply mul_left_cancel₀ hQpos.ne'
    rw [mul_zero]
    unfold residual at hzero
    change D * ((B ⬝ᵥ e) * (c * L - δ * p) + (B ⬝ᵥ g) * (c * p + δ * L)) -
      E * ((B ⬝ᵥ e) * L + (B ⬝ᵥ r) * M) * Q = 0 at hzero
    linear_combination hzero + D * (B ⬝ᵥ e) * hU + D * (B ⬝ᵥ g) * hV

lemma recover (R G B X Y : Vec) (a b : ℝ) (ha : Real.sin a ≠ 0)
    (hX : X ⬝ᵥ X = 1) (hY : Y ⬝ᵥ Y = 1) (hXY : X ⬝ᵥ Y = Real.cos a)
    (hR : R ⬝ᵥ X = 0) (hG : G ⬝ᵥ Y = 0)
    (hB : (Real.sin b / Real.sin a) * (B ⬝ᵥ Y) -
      (Real.sin (b - a) / Real.sin a) * (B ⬝ᵥ X) = 0) :
    ∃ u w : Vec, u ⬝ᵥ u = 1 ∧ w ⬝ᵥ w = 1 ∧ u ⬝ᵥ w = 0 ∧
      R ⬝ᵥ u = 0 ∧ G ⬝ᵥ (Real.cos a • u + Real.sin a • w) = 0 ∧
      B ⬝ᵥ (Real.cos b • u + Real.sin b • w) = 0 := by
  let W : Vec := (Real.sin a)⁻¹ • (Y - Real.cos a • X)
  refine ⟨X, W, hX, ?_, ?_, hR, ?_, ?_⟩
  · simp only [W, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
      hX, hY, hXY, dotProduct_comm Y X, smul_eq_mul]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq a]
  · simp [W, dotProduct_sub, dotProduct_smul, hXY, hX]
  · have hvec : Real.cos a • X + Real.sin a • W = Y := by
      dsimp only [W]
      rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
      abel
    rw [hvec, hG]
  · simp only [W, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    simp only [Real.sin_sub, div_eq_mul_inv] at hB
    have hinv := mul_inv_cancel₀ ha
    linear_combination hB - Real.cos b * (B ⬝ᵥ X) * hinv

lemma acute (R G B : Vec) (hR : R ⬝ᵥ R = 1) (hG : G ⬝ᵥ G = 1)
    (hRG : |R ⬝ᵥ G| < 1) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < Real.pi)
    (ha₂ : a < Real.pi / 2) (hab₂ : b - a ≤ Real.pi / 2) (hb₂ : Real.pi - b ≤ Real.pi / 2) :
    ∃ u w : Vec, u ⬝ᵥ u = 1 ∧ w ⬝ᵥ w = 1 ∧ u ⬝ᵥ w = 0 ∧
      R ⬝ᵥ u = 0 ∧ G ⬝ᵥ (Real.cos a • u + Real.sin a • w) = 0 ∧
      B ⬝ᵥ (Real.cos b • u + Real.sin b • w) = 0 := by
  obtain ⟨e, r, g, he, hr, hg, hRe, hGe, hRr, hGg, her, heg, hrg⟩ :=
    frame R G hR hG hRG
  let c := Real.cos a
  let D := Real.sin b / Real.sin a
  let E := Real.sin (b - a) / Real.sin a
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha₂⟩
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans hb)
  have hc₂ : c ^ 2 < 1 := by
    change Real.cos a ^ 2 < 1
    linarith [Real.sin_sq_add_cos_sq a, pow_pos hs 2]
  have hk₂ : (r ⬝ᵥ g) ^ 2 < 1 := by
    rw [hrg]
    rcases abs_lt.mp hRG with ⟨hl, hu⟩
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1 + R ⬝ᵥ G by linarith)]
  have hD₀ : D * c - E ≤ 0 := by
    have h : D * c - E = Real.cos b := by
      dsimp [D, E, c]
      rw [Real.sin_sub]
      field_simp
      ring
    rw [h]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
  have hD₁ : 0 ≤ D * c - E * c ^ 2 := by
    have hb' : Real.sin b = Real.sin (b - a) * Real.cos a + Real.cos (b - a) * Real.sin a := by
      rw [← Real.sin_add]
      congr 1
      ring
    have h : D * c - E * c ^ 2 = c * Real.cos (b - a) := by
      dsimp [D, E, c]
      rw [hb']
      field_simp
      ring
    rw [h]
    exact mul_nonneg hc.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hab₂⟩)
  have hroot : ∃ L M δ : ℝ, L ^ 2 + M ^ 2 = 1 ∧ c ^ 2 ≤ quad (r ⬝ᵥ g) L M ∧
      δ ^ 2 = quad (r ⬝ᵥ g) L M - c ^ 2 ∧
      residual (r ⬝ᵥ g) c D E (B ⬝ᵥ e) (B ⬝ᵥ r) (B ⬝ᵥ g) L M δ = 0 := by
    rcases le_or_gt (c ^ 2) ((r ⬝ᵥ g) ^ 2) with h | h
    · exact root_circle _ _ _ _ _ _ _ hk₂ h
    · exact root_clipped _ _ _ _ _ _ _ h hc₂ hD₀ hD₁
  obtain ⟨L, M, δ, hLM, hQ, hδ, hzero⟩ := hroot
  obtain ⟨X, Y, hX, hY, hXY, hRX, hGY, hB⟩ :=
    lift R G B e r g c D E L M δ he hr hg hRe hGe hRr hGg her heg hc hLM hQ hδ hzero
  exact recover R G B X Y a b hs.ne' hX hY hXY hRX hGY hB

end OMA.MO433804

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_433804.main := by
  intro R G B hR hG hB hRG hGB _hBR a b ha hab hb ha₂ hab₂ hb₂
  rcases lt_or_eq_of_le ha₂ with hlt | heq
  · exact OMA.MO433804.acute R G B hR hG hRG a b ha hab hb hlt hab₂ hb₂
  -- Start the ring at green when the red-to-green gap is a right angle.
  subst a
  obtain ⟨v, z, hv, hz, hvz, hGv, hBvz, hRz⟩ :=
    OMA.MO433804.acute G B R hG hB hGB (b - Real.pi / 2) (Real.pi / 2)
      (by linarith) (by linarith) (by linarith [Real.pi_pos])
      (by linarith) (by linarith) (by linarith)
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at hRz
  refine ⟨-z, v, ?_, hv, ?_, ?_, ?_, ?_⟩
  · simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using hz
  · simp [neg_dotProduct, dotProduct_comm z v, hvz]
  · simp [dotProduct_neg, hRz]
  · simpa only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] using hGv
  · rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at hBvz
    simpa only [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, mul_neg, neg_mul, add_comm]
      using hBvz
