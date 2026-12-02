import OMAStatements.S_mo_22697

-- Problem: Convolutions and Toeplitz Operators
-- Upstream: formal-conjectures statements/mo-22697.lean:0 (declaration OMA.S_mo_22697.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Sol22697

open OMA.S_mo_22697

lemma norm_single {d : ℕ} (i0 : Fin d) (k : ℕ) :
    latticeNorm (Pi.single i0 (k : ℤ) : Fin d → ℤ) = k := by
  unfold latticeNorm
  rw [Finset.sum_eq_single i0]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

lemma segment {d : ℕ} (i0 : Fin d) (a : ℕ → ℝ) (g : NNReal → ℝ) (K : ℝ)
    (ha : ∀ n : ℕ, a n = g (n : NNReal)) (hpos : ∀ t, 0 < g t)
    (hsum : ∀ x y : Fin d → ℤ,
      Summable (fun z => g (latticeNorm (x-z)) * g (latticeNorm (z-y))))
    (hconv : ∀ x y : Fin d → ℤ, (∑' z, g (latticeNorm (x-z)) * g (latticeNorm (z-y))) ≤
      K * g (latticeNorm (x-y))) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), a (m-k) * a k) ≤ K * a m := by
  set ax : ℕ → (Fin d → ℤ) := fun k => Pi.single i0 (k : ℤ) with hax
  have inj : Function.Injective ax := by
    intro s t h
    have := congrFun h i0
    simpa [hax] using this
  have key : ∀ k ∈ Finset.range (m+1),
      a (m-k) * a k = g (latticeNorm (ax m - ax k)) * g (latticeNorm (ax k - 0)) := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : ax m - ax k = ax (m-k) := by
      simp only [hax, ← Pi.single_sub]
      congr 1
      push_cast [hk']
      ring
    rw [this, sub_zero]
    simp only [hax, norm_single, ha]
  rw [Finset.sum_congr rfl key]
  rw [← Finset.sum_image (f := fun z => g (latticeNorm (ax m - z)) * g (latticeNorm (z - 0)))
    (fun s _ t _ h => inj h)]
  have h1 := (hsum (ax m) 0).sum_le_tsum ((Finset.range (m+1)).image ax)
    (fun z _ => (mul_pos (hpos _) (hpos _)).le)
  have h2 := hconv (ax m) 0
  rw [sub_zero] at h2
  have h3 : g (latticeNorm (ax m)) = a m := by simp [hax, norm_single, ha]
  rw [h3] at h2
  exact h1.trans h2

lemma catalan_bound (a : ℕ → ℝ) (D : ℝ) (hD : 0 < D) (hpos : ∀ n, 0 < a n)
    (hint : ∀ n : ℕ, (∑ k ∈ Finset.range (n+1), a (k+1) * a (n-k+1)) ≤ D * a (n+2)) :
    ∀ n : ℕ, (catalan n : ℝ) * a 1 ^ (n+1) ≤ D^n * a (n+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => catalan i * catalan j) n]
      push_cast
      rw [Finset.sum_mul]
      calc (∑ k ∈ Finset.range (n+1), (catalan k : ℝ) * catalan (n-k) * a 1 ^ (n+1+1))
          = ∑ k ∈ Finset.range (n+1),
              ((catalan k : ℝ) * a 1 ^ (k+1)) * ((catalan (n-k) : ℝ) * a 1 ^ (n-k+1)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have : n+1+1 = (k+1) + (n-k+1) := by omega
            rw [this, pow_add]
            ring
        _ ≤ ∑ k ∈ Finset.range (n+1), (D^k * a (k+1)) * (D^(n-k) * a (n-k+1)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have h1 := ih k (by omega)
            have h2 := ih (n-k) (by omega)
            apply mul_le_mul h1 h2
            · have := hpos 1
              positivity
            · have := hpos (k+1)
              positivity
        _ = D^n * ∑ k ∈ Finset.range (n+1), a (k+1) * a (n-k+1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have : D^n = D^k * D^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hk']
            rw [this]
            ring
        _ ≤ D^n * (D * a (n+2)) := by
            apply mul_le_mul_of_nonneg_left (hint n)
            positivity
        _ = D^(n+1) * a (n+1+1) := by ring

end OMA.Sol22697

theorem OMA.solution : type_of% @OMA.S_mo_22697.main := by
  intro d hd g K hpos hK _ hsum hconv
  set a : ℕ → ℝ := fun n => g (n : NNReal) with ha_def
  have apos : ∀ n, 0 < a n := fun n => hpos _
  have seg := OMA.Sol22697.segment (⟨0, hd⟩ : Fin d) a g K (fun _ => rfl) hpos hsum hconv
  have a1 : a 1 = g 1 := by simp [ha_def]
  have a0 : a 0 = g 0 := by simp [ha_def]
  have hint : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n+1), a (k+1) * a (n-k+1)) ≤ (K - 2 * a 0) * a (n+2) := by
    intro n
    have h := seg (n+2)
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
    have e : (∑ k ∈ Finset.range (n+1), a (n+2-(k+1)) * a (k+1))
        = ∑ k ∈ Finset.range (n+1), a (k+1) * a (n-k+1) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have : n+2-(k+1) = n-k+1 := by omega
      rw [this, mul_comm]
    rw [e] at h
    simp only [Nat.sub_zero, Nat.sub_self] at h
    nlinarith
  have hD : 0 < K - 2 * a 0 := by
    have h := hint 0
    simp at h
    have : 0 < a 1 * a 1 := mul_pos (apos 1) (apos 1)
    have h2 : 0 < (K - 2 * a 0) * a 2 := lt_of_lt_of_le this h
    exact pos_of_mul_pos_left h2 (apos 2).le
  refine ⟨?_, ?_, ?_⟩
  · rw [← a0]; linarith
  · intro n
    have h := seg (n+1)
    have hle : a (n+1-n) * a n ≤ ∑ k ∈ Finset.range (n+1+1), a (n+1-k) * a k :=
      Finset.single_le_sum (f := fun k => a (n+1-k) * a k)
        (fun k _ => (mul_pos (apos _) (apos _)).le) (by simp)
    have e : n+1-n = 1 := by omega
    rw [e, a1] at hle
    rw [div_le_div_iff₀ hK (apos n)]
    show g 1 * a n ≤ a (n+1) * K
    nlinarith
  · intro n
    have h := OMA.Sol22697.catalan_bound a (K - 2 * a 0) hD apos hint n
    rw [a1, a0] at h
    rw [div_le_iff₀ (pow_pos (by rw [← a0]; exact hD) n)]
    show _ ≤ a (n+1) * _
    linarith
