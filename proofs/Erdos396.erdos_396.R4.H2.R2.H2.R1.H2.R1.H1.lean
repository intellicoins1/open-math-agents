import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Fable

theorem term_eq (q n : ℕ) (hq : 0 < q) :
    (2 * n) / q - 2 * (n / q) = (2 * (n % q)) / q := by
  have h0 := Nat.div_add_mod n q
  have h1 : q * (2 * (n / q)) = 2 * (q * (n / q)) := by ring
  have h : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by omega
  have h2 : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
    rw [h, Nat.mul_add_div hq]
  rw [h2, Nat.add_sub_cancel_left]

theorem sum_le (s : Finset ℕ) (p n : ℕ) (hp : 0 < p)
    [DecidablePred fun j => p ^ j ≤ 2 * (n % p ^ j)] :
    ∑ j ∈ s, ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      (s.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Finset.card_filter]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hq : 0 < p ^ j := Nat.pow_pos hp
  rw [term_eq (p ^ j) n hq]
  have hr : n % p ^ j < p ^ j := Nat.mod_lt n hq
  split_ifs with hle
  · have h3 : (2 * (n % p ^ j)) / p ^ j < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    omega
  · exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))

theorem kummer_Ico (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p (n + n) < b) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  simp only [← two_mul]

theorem kummer_Icc (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [kummer_Ico p n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff, two_mul]

theorem dvd_central_of_carry (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j)
    (h : p ^ j ≤ 2 * (n % p ^ j)) : p ∣ n.centralBinom := by
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    kummer_Ico p n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)]
  have h3 : n % p ^ j ≤ n := Nat.mod_le n _
  have hlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, h⟩⟩

theorem dvd_central_of_digit (n p r : ℕ) (hp : p.Prime)
    (h : p ≤ 2 * ((n / p ^ r) % p)) : p ∣ n.centralBinom := by
  refine dvd_central_of_carry n p (r + 1) hp (by omega) ?_
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ h
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem carry_of_lt (q n : ℕ) (hq : 0 < q) (h : 2 * (n / q) < (2 * n) / q) :
    q ≤ 2 * (n % q) := by
  by_contra hlt
  have h1 := term_eq q n hq
  have h2 : 2 * (n % q) / q = 0 := Nat.div_eq_of_lt (by omega)
  omega

theorem carry_of_dvd_central (q p : ℕ) (hp : p.Prime) (h : p ∣ q.centralBinom) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j) := by
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q),
    kummer_Ico p q (Nat.log p (q + q) + 1) hp (Nat.lt_succ_self _)] at h
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  exact ⟨j, hj.1.1, hj.2⟩

theorem carry_of_digit (n p r : ℕ) (h : p ≤ 2 * ((n / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ h
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem digit_of_carry (p q : ℕ) : ∀ j : ℕ, 1 ≤ j → p ^ j ≤ 2 * (q % p ^ j) →
    ∃ r : ℕ, p ≤ 2 * ((q / p ^ r) % p) := by
  intro j
  induction j with
  | zero =>
    intro h
    exact absurd h (by omega)
  | succ j ih =>
    intro _ h
    rw [Nat.mod_pow_succ, pow_succ] at h
    by_cases hd : p ≤ 2 * (q / p ^ j % p)
    · exact ⟨j, hd⟩
    · have hd' : 2 * (q / p ^ j % p) + 1 ≤ p := by omega
      have h1 : p ^ j * (2 * (q / p ^ j % p) + 1) ≤ p ^ j * p := Nat.mul_le_mul_left _ hd'
      have h2 : p ^ j * (2 * (q / p ^ j % p) + 1) =
          2 * (p ^ j * (q / p ^ j % p)) + p ^ j := by ring
      have h3 : 2 * (q % p ^ j + p ^ j * (q / p ^ j % p)) =
          2 * (q % p ^ j) + 2 * (p ^ j * (q / p ^ j % p)) := by ring
      have h4 : p ^ j ≤ 2 * (q % p ^ j) := by omega
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rw [pow_zero, Nat.mod_one] at h4
        exact absurd h4 (by omega)
      · exact ih hj h4

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R1.H1 := by
  intro p q hp
  constructor
  · intro h
    obtain ⟨j, hj, hc⟩ := OMA.Fable.carry_of_dvd_central q p hp h
    exact OMA.Fable.digit_of_carry p q j hj hc
  · rintro ⟨j, hj⟩
    exact OMA.Fable.dvd_central_of_digit q p j hp hj
