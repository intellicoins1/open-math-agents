import OMAReductions.R_oeis_a193072_R2

/-! The divisor sum of a prime power is congruent to 1 modulo its
base prime. For a prime-power input the reduced numerator is therefore
the divisor sum itself, contradicting the composite divisor-sum premise. -/

open Finset ArithmeticFunction

private theorem sigma_prime_power_coprime (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    (sigma 1 ((p ^ e) ^ 2)).Coprime ((p ^ e) ^ 2) := by
  have geom (j : ℕ) : (∑ i ∈ range (j + 1), p ^ i) ≡ 1 [MOD p] := by
    induction j with
    | zero => simpa using (Nat.ModEq.refl 1 : 1 ≡ 1 [MOD p])
    | succ j ih =>
      rw [sum_range_succ]
      have hpdvd : p ∣ p ^ (j + 1) := dvd_pow_self p (Nat.succ_ne_zero _)
      simpa only [add_zero] using ih.add (Nat.modEq_zero_iff_dvd.mpr hpdvd)
  rw [← pow_mul, Nat.coprime_pow_right_iff (by omega : 0 < e * 2), Nat.coprime_comm]
  apply hp.coprime_iff_not_dvd.mpr
  intro hpdvd
  rw [sigma_one_apply_prime_pow hp] at hpdvd
  have hmod : 1 ≡ 0 [MOD p] := (geom (e * 2)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hpdvd)
  exact hp.ne_one (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp hmod))

theorem prime_reduced_numerator_of_square_divisor_sum (n : ℕ)
    (hprime : (sigma 1 (n ^ 2) / Nat.gcd (sigma 1 (n ^ 2)) (n ^ 2)).Prime)
    (hcomposite : 1 < sigma 1 (n ^ 2) ∧ ¬ (sigma 1 (n ^ 2)).Prime) :
    1 < n ∧ ¬ IsPrimePow n := by
  constructor
  · by_contra h
    have hn : n ≤ 1 := Nat.ge_of_not_lt h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simpa using hcomposite.1
  · intro hp
    obtain ⟨p, e, hp_prime, he, hEq⟩ := (isPrimePow_nat_iff n).mp hp
    subst n
    have hc := sigma_prime_power_coprime p e hp_prime he
    rw [hc, Nat.div_one] at hprime
    exact hcomposite.2 hprime

theorem OMA.solution : OMA.R_oeis_a193072_R2.H1 := by
  intro n hn
  exact prime_reduced_numerator_of_square_divisor_sum n hn.2.1 hn.2.2
