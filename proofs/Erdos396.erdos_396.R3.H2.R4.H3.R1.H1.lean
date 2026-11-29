import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1
import Mathlib

namespace OMA.Fable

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

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1.H1 := by
  intro N p hp hN hd
  rw [← Nat.factorization_def N hp,
    ← OMA.Fable.kummer_Ico p N (2 * N + 1) hp (by have h := Nat.log_le_self p (N + N); omega)]
  exact (Nat.factorization_le_iff_dvd hN.ne' (Nat.centralBinom_ne_zero N)).mpr hd p
