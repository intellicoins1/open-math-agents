import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3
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

theorem digit_sum_iff (p n : ℕ) (hp : p.Prime) :
    p ∣ n.centralBinom ↔ (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  have hp1 : 1 ≤ p - 1 := by
    have h2 := hp.two_le
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    hp.dvd_iff_one_le_factorization (Nat.choose_pos (by omega)).ne', Nat.factorization_def _ hp]
  constructor
  · intro hv
    have h3 : 1 ≤ (p - 1) * padicValNat p ((n + n).choose n) := Nat.mul_pos hp1 hv
    omega
  · intro hlt
    by_contra hv
    have hz : padicValNat p ((n + n).choose n) = 0 := by omega
    rw [hz, Nat.mul_zero] at h
    omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3.H2 := by
  intro p n hp h
  obtain ⟨j, hj, hc⟩ := h
  exact (OMA.Fable.digit_sum_iff p n hp).mp (OMA.Fable.dvd_central_of_carry n p j hp hj hc)
