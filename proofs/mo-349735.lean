import OMAStatements.S_mo_349735

-- Problem: Counting Gaussian integers with an angle condition
-- Upstream: formal-conjectures statements/mo-349735.lean:0 (declaration OMA.S_mo_349735.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma oma_card_le_of_diff (S : Finset ℤ) (K : ℕ) (h : ∀ n ∈ S, ∀ m ∈ S, n - m ≤ K) :
    S.card ≤ K + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hsub : S ⊆ Finset.Icc (S.min' hne) (S.min' hne + K) := by
      intro n hn
      rw [Finset.mem_Icc]
      exact ⟨S.min'_le n hn, by have := h n hn _ (S.min'_mem hne); omega⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega

lemma oma_fiber (S : Finset ℤ) (a : ℤ) (c M L : ℝ) (hL : 0 ≤ L)
    (ha : 2 * M ≤ L * |(a:ℝ)|) (ha0 : a ≠ 0) (hS : ∀ n ∈ S, |(n:ℝ) * a - c| ≤ M) :
    S.card ≤ ⌊L⌋₊ + 1 := by
  apply oma_card_le_of_diff
  intro n hn m hm
  have h1 := hS n hn
  have h2 := hS m hm
  have hapos : (0:ℝ) < |(a:ℝ)| := by
    rw [abs_pos]; exact_mod_cast ha0
  have h3 : |((n:ℝ) - m) * a| ≤ 2 * M := by
    have : ((n:ℝ) - m) * a = ((n:ℝ) * a - c) - ((m:ℝ) * a - c) := by ring
    rw [this]
    calc _ ≤ |(n:ℝ) * a - c| + |(m:ℝ) * a - c| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  rw [abs_mul] at h3
  have h4 : ((n:ℝ) - m) ≤ L := by
    have : ((n:ℝ) - m) * |(a:ℝ)| ≤ L * |(a:ℝ)| :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hapos.le) (h3.trans ha)
    exact le_of_mul_le_mul_right this hapos
  have h5 : ((n - m : ℤ) : ℝ) ≤ L := by push_cast; exact h4
  by_contra hc
  push Not at hc
  have h6 : ((⌊L⌋₊ : ℤ) : ℝ) + 1 ≤ ((n - m : ℤ) : ℝ) := by exact_mod_cast hc
  have h7 := Nat.lt_floor_add_one L
  push_cast at h6
  linarith

lemma oma_mem_annulus {T : ℝ} {x : GaussianInt} (hx : x ∈ OMA.S_mo_349735.annulus T) :
    x.re ∈ Finset.Icc (-(⌊2*T⌋₊ : ℤ)) (⌊2*T⌋₊) ∧ x.im ∈ Finset.Icc (-(⌊2*T⌋₊ : ℤ)) (⌊2*T⌋₊) ∧
    T < ‖(x : ℂ)‖ := by
  unfold OMA.S_mo_349735.annulus at hx
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product] at hx
  obtain ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, h, -⟩ := hx
  exact ⟨hp1, hp2, h⟩

lemma oma_re_mul (x u : GaussianInt) :
    ((x : ℂ) * (u : ℂ)).re = (x.re:ℝ) * u.re - (x.im:ℝ) * u.im := by
  rw [← map_mul]; simp

lemma oma_normsq (x : GaussianInt) : ‖(x : ℂ)‖^2 = (x.re:ℝ)^2 + (x.im:ℝ)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

lemma oma_icc_card (B : ℕ) : (Finset.Icc (-(B:ℤ)) B).card = 2 * B + 1 := by
  rw [Int.card_Icc]; omega

-- generic fibre bound: f picks the fixed coordinate, g the varying one
lemma oma_slice (A : Finset GaussianInt) (B : ℕ) (f g : GaussianInt → ℤ)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → g x = g y → x = y)
    (hf : ∀ x ∈ A, f x ∈ Finset.Icc (-(B:ℤ)) B) (K : ℕ)
    (hfib : ∀ t : ℤ, ((A.filter (fun x => f x = t)).image g).card ≤ K) :
    A.card ≤ (2 * B + 1) * K := by
  have := Finset.card_le_mul_card_image (β := ℤ) (f := f) A K (by
    intro t _
    refine le_trans (le_of_eq (Finset.card_image_of_injOn (f := g) ?_).symm) (hfib t)
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    exact hinj x hx.1 y hy.1 (hx.2.trans hy.2.symm) hxy)
  have h2 : (A.image f).card ≤ 2 * B + 1 := by
    rw [← oma_icc_card B]
    apply Finset.card_le_card
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact hf x hx
  calc A.card ≤ K * (A.image f).card := this
    _ ≤ K * (2 * B + 1) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

lemma oma_per_z (T₁ T₂ M : ℝ) (k : ℕ) (hT2 : 0 < T₂) (hM : 0 ≤ M) (hk : 2 ≤ k) (z : GaussianInt)
    (hz : T₂ < ‖(z:ℂ)‖) :
    ((OMA.S_mo_349735.annulus T₁).filter
      (fun x : GaussianInt => |((x : ℂ) * (z : ℂ)^k).re| ≤ M)).card ≤
      (2 * ⌊2*T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂^k⌋₊ + 1) := by
  classical
  set u : GaussianInt := z ^ k with hu
  have hzu : (z:ℂ)^k = (u:ℂ) := by rw [hu, map_pow]
  have hun : T₂^k < ‖(u:ℂ)‖ := by
    rw [← hzu, norm_pow]
    exact pow_lt_pow_left₀ hz hT2.le (by omega : k ≠ 0)
  have hsq : (T₂^k)^2 < (u.re:ℝ)^2 + (u.im:ℝ)^2 := by
    rw [← oma_normsq]
    exact pow_lt_pow_left₀ hun (by positivity) (by norm_num)
  have hTk : 0 < T₂^k := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set L := 2 * Real.sqrt 2 * M / T₂^k with hLdef
  have hL : 0 ≤ L := by positivity
  have key : ∀ a b : ℤ, |(b:ℝ)| ≤ |(a:ℝ)| → (T₂^k)^2 < (a:ℝ)^2 + (b:ℝ)^2 →
      a ≠ 0 ∧ 2 * M ≤ L * |(a:ℝ)| := by
    intro a b hab h
    have hab2 : (b:ℝ)^2 ≤ (a:ℝ)^2 := by
      rw [← sq_abs (b:ℝ), ← sq_abs (a:ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have h1 : T₂^k ≤ Real.sqrt 2 * |(a:ℝ)| := by
      by_contra hc
      push Not at hc
      have hpos : 0 ≤ Real.sqrt 2 * |(a:ℝ)| := by positivity
      have := pow_lt_pow_left₀ hc hpos (by norm_num : (2:ℕ) ≠ 0)
      rw [mul_pow, hs2, sq_abs] at this
      linarith
    refine ⟨?_, ?_⟩
    · rintro rfl
      simp at hab
      simp [hab] at h
      nlinarith
    · rw [hLdef, div_mul_eq_mul_div, le_div_iff₀ hTk]
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 * M)
      nlinarith
  have hinj : ∀ x ∈ (OMA.S_mo_349735.annulus T₁).filter
      (fun x : GaussianInt => |((x : ℂ) * (z : ℂ)^k).re| ≤ M), ∀ y ∈ (OMA.S_mo_349735.annulus T₁).filter
      (fun x : GaussianInt => |((x : ℂ) * (z : ℂ)^k).re| ≤ M), x.re = y.re → x.im = y.im → x = y :=
    fun x _ y _ h1 h2 => Zsqrtd.ext h1 h2
  rcases le_total |(u.im:ℝ)| |(u.re:ℝ)| with hab | hab
  · obtain ⟨ha0, haL⟩ := key u.re u.im hab hsq
    apply oma_slice _ _ (fun x => x.im) (fun x => x.re)
      (fun x hx y hy h1 h2 => hinj x hx y hy h2 h1)
      (fun x hx => (oma_mem_annulus (Finset.mem_filter.1 hx).1).2.1)
    intro t
    apply oma_fiber _ u.re ((t:ℝ) * u.im) M L hL haL ha0
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter] at hn
    obtain ⟨x, ⟨⟨_, hx⟩, rfl⟩, rfl⟩ := hn
    rw [hzu, oma_re_mul] at hx
    exact hx
  · have hsq' : (T₂^k)^2 < (u.im:ℝ)^2 + (u.re:ℝ)^2 := by linarith
    obtain ⟨ha0, haL⟩ := key u.im u.re hab hsq'
    apply oma_slice _ _ (fun x => x.re) (fun x => x.im)
      (fun x hx y hy h1 h2 => hinj x hx y hy h1 h2)
      (fun x hx => (oma_mem_annulus (Finset.mem_filter.1 hx).1).1)
    intro t
    apply oma_fiber _ u.im ((t:ℝ) * u.re) M L hL haL ha0
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter] at hn
    obtain ⟨x, ⟨⟨_, hx⟩, rfl⟩, rfl⟩ := hn
    rw [hzu, oma_re_mul, abs_sub_comm] at hx
    simpa only [mul_comm] using hx

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := by
  intro T₁ T₂ M k hT1 hT2 hM hk
  unfold OMA.S_mo_349735.count
  classical
  calc _ ≤ ∑ z ∈ OMA.S_mo_349735.annulus T₂,
        (2 * ⌊2*T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂^k⌋₊ + 1) := by
        apply Finset.sum_le_sum
        intro z hz
        convert oma_per_z T₁ T₂ M k hT2 hM hk z (oma_mem_annulus hz).2.2
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]
