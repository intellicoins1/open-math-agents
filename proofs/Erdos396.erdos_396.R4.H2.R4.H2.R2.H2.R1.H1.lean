import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1
import Mathlib

namespace OMA.Fable

theorem totient_mul_le_of_dvd : ∀ g r : ℕ, r ∣ g → g.totient * r ≤ r.totient * g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro r hrg
    obtain ⟨m, rfl⟩ := hrg
    rcases Nat.eq_zero_or_pos (r * m) with h0 | hpos
    · rw [h0]
      simp
    · have hr : 0 < r := Nat.pos_of_ne_zero (by
        rintro rfl
        simp at hpos)
      have hm : 0 < m := Nat.pos_of_ne_zero (by
        rintro rfl
        simp at hpos)
      by_cases h1 : r = 1
      · rw [h1, Nat.totient_one, Nat.one_mul, Nat.mul_one, Nat.one_mul]
        exact Nat.totient_le m
      · have hr1 : 1 < r := by omega
        have hlt : m < r * m := (Nat.lt_mul_iff_one_lt_left hm).mpr hr1
        have hd : 0 < (r.gcd m).totient := Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left m hr)
        have hIH := ih m hlt (r.gcd m) (Nat.gcd_dvd_right r m)
        have key := Nat.totient_gcd_mul_totient_mul r m
        have h2 : (r.gcd m).totient * (r * m).totient ≤ (r.gcd m).totient * (r.totient * m) := by
          rw [key]
          calc r.totient * m.totient * r.gcd m = r.totient * (m.totient * r.gcd m) := by ring
            _ ≤ r.totient * ((r.gcd m).totient * m) := Nat.mul_le_mul_left _ hIH
            _ = (r.gcd m).totient * (r.totient * m) := by ring
        have h3 : (r * m).totient ≤ r.totient * m := Nat.le_of_mul_le_mul_left h2 hd
        calc (r * m).totient * r ≤ r.totient * m * r := Nat.mul_le_mul_right r h3
          _ = r.totient * (r * m) := by ring

theorem perfect_power_totient (X a u : ℕ) (hX : 0 < X) (ha : 1 < a) :
    (∃ r y : ℕ, 0 < r ∧ 2 ≤ y ∧ r ∣ X ∧ a = y ^ r ∧ 2 * (u + 1) * r.totient ≤ r) ↔
      2 * (u + 1) * (X.gcd (a.primeFactors.gcd fun q => a.factorization q)).totient
        ≤ X.gcd (a.primeFactors.gcd fun q => a.factorization q) := by
  have ha0 : a ≠ 0 := by omega
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = X.gcd (a.primeFactors.gcd fun q => a.factorization q) :=
    ⟨_, rfl⟩
  rw [← hg]
  have hgX : g ∣ X := by
    rw [hg]
    exact Nat.gcd_dvd_left _ _
  have hgG : g ∣ a.primeFactors.gcd fun q => a.factorization q := by
    rw [hg]
    exact Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := by
    rw [hg]
    exact Nat.gcd_pos_of_pos_left _ hX
  constructor
  · rintro ⟨r, y, hr, _, hrX, hay, hφ⟩
    have hrG : r ∣ a.primeFactors.gcd fun q => a.factorization q := by
      apply Finset.dvd_gcd
      intro q _
      rw [hay, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact Dvd.intro _ rfl
    have hrg : r ∣ g := by
      rw [hg]
      exact Nat.dvd_gcd hrX hrG
    have hmono := totient_mul_le_of_dvd g r hrg
    apply Nat.le_of_mul_le_mul_right _ hr
    calc 2 * (u + 1) * g.totient * r = 2 * (u + 1) * (g.totient * r) := by ring
      _ ≤ 2 * (u + 1) * (r.totient * g) := Nat.mul_le_mul_left _ hmono
      _ = (2 * (u + 1) * r.totient) * g := by ring
      _ ≤ r * g := Nat.mul_le_mul_right _ hφ
      _ = g * r := Nat.mul_comm _ _
  · intro h
    have hgf : ∀ q ∈ a.primeFactors, g ∣ a.factorization q :=
      fun q hq => dvd_trans hgG (Finset.gcd_dvd hq)
    have hprod : ∏ q ∈ a.primeFactors, q ^ a.factorization q = a := by
      have hp := Nat.prod_factorization_pow_eq_self ha0
      rwa [Nat.prod_factorization_eq_prod_primeFactors] at hp
    obtain ⟨y, hy⟩ : ∃ y : ℕ, y = ∏ q ∈ a.primeFactors, q ^ (a.factorization q / g) := ⟨_, rfl⟩
    have hyg : y ^ g = a := by
      rw [hy, ← Finset.prod_pow]
      calc ∏ q ∈ a.primeFactors, (q ^ (a.factorization q / g)) ^ g
          = ∏ q ∈ a.primeFactors, q ^ a.factorization q :=
            Finset.prod_congr rfl (fun q hq => by
              rw [← pow_mul, Nat.div_mul_cancel (hgf q hq)])
        _ = a := hprod
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow hgpos.ne'] at hyg
      omega
    have hy1 : y ≠ 1 := by
      intro h1
      rw [h1, one_pow] at hyg
      omega
    exact ⟨g, y, hgpos, by omega, hgX, hyg.symm, h⟩

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1.H1 := by
  intro X a u hX ha
  exact OMA.Fable.perfect_power_totient X a u hX ha
