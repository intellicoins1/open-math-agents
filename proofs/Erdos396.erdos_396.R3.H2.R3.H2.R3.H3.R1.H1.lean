import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1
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

theorem card_le_sum (s : Finset ℕ) (p n : ℕ) (hp : 0 < p)
    [DecidablePred fun j => p ^ j ≤ 2 * (n % p ^ j)] :
    (s.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      ∑ j ∈ s, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  rw [Finset.card_filter]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hq : 0 < p ^ j := Nat.pow_pos hp
  rw [term_eq (p ^ j) n hq]
  split_ifs with hle
  · exact Nat.div_pos hle hq
  · exact Nat.zero_le _

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1.H1 := by
  intro p n hp
  rw [OMA.Fable.kummer_Ico p n (2 * n + 1) hp (by have h1 := Nat.log_le_self p (n + n); omega)]
  exact OMA.Fable.card_le_sum _ p n hp.pos
