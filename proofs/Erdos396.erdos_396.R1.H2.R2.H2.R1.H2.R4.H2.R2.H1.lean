import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2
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

theorem digit_sum_shift (p m r : ℕ) (hp : 1 < p) (hr : r < p) :
    (Nat.digits p (p * m + r)).sum = r + (Nat.digits p m).sum := by
  rcases Nat.eq_zero_or_pos (p * m + r) with h0 | h0
  · have hr0 : r = 0 := by omega
    have hpm : p * m = 0 := by omega
    have hm0 : m = 0 := by
      rcases Nat.mul_eq_zero.mp hpm with h | h
      · omega
      · exact h
    subst hr0
    subst hm0
    simp
  · rw [Nat.digits_def' hp h0, List.sum_cons]
    have h1 : (p * m + r) % p = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have h2 : (p * m + r) / p = m := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [h1, h2]

theorem central_shift_val (p q i : ℕ) (hp : p.Prime) (hi : 2 * i < p) :
    padicValNat p ((p * q + i).centralBinom) = padicValNat p q.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p)
    (k := p * q + i) (n := p * q + i)
  have h2 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := q) (n := q)
  have e : p * q + i + (p * q + i) = p * (q + q) + 2 * i := by ring
  have hs1 : (Nat.digits p (p * q + i + (p * q + i))).sum =
      2 * i + (Nat.digits p (q + q)).sum := by
    rw [e]
    exact digit_sum_shift p (q + q) (2 * i) hp.one_lt hi
  have hs2 : (Nat.digits p (p * q + i)).sum = i + (Nat.digits p q).sum :=
    digit_sum_shift p q i hp.one_lt (by omega)
  rw [hs1, hs2] at h1
  have hp1 : 0 < p - 1 := by
    have h3 := hp.two_le
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, two_mul, two_mul]
  exact Nat.eq_of_mul_eq_mul_left hp1 (by omega)

theorem sum_eq_count_one (l : List ℕ) (h : ∀ x ∈ l, x < 2) : l.sum = l.count 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a < 2 := h a (by simp)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons, List.count_cons, ih']
    interval_cases a
    · simp
    · simp [Nat.add_comm]

theorem two_adic_fact (m : ℕ) :
    (Nat.factorial m).factorization 2 + (Nat.digits 2 m).count 1 = m := by
  have hf : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) m
  have hs := Nat.digit_sum_le 2 m
  rw [show (2 - 1 : ℕ) = 1 from rfl, one_mul] at h
  rw [Nat.factorization_def _ Nat.prime_two,
    ← sum_eq_count_one _ (fun x hx => Nat.digits_lt_base (by norm_num) hx)]
  omega

theorem bin_count_carries (n : ℕ) :
    (Nat.digits 2 n).count 1 =
      ((Finset.Icc 1 (Nat.log 2 (2 * n))).filter (fun j => 2 ^ j ≤ 2 * (n % 2 ^ j))).card := by
  have hf : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← kummer_Icc 2 n Nat.prime_two, Nat.factorization_def _ Nat.prime_two,
    Nat.centralBinom_eq_two_mul_choose, two_mul]
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := n) (n := n)
  have hs : (Nat.digits 2 (n + n)).sum = (Nat.digits 2 n).sum := by
    have h2 := digit_sum_shift 2 n 0 (by norm_num) (by norm_num)
    rw [Nat.add_zero, Nat.zero_add, two_mul] at h2
    exact h2
  rw [hs, show (2 - 1 : ℕ) = 1 from rfl, one_mul] at h
  rw [← sum_eq_count_one _ (fun x hx => Nat.digits_lt_base (by norm_num) hx)]
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2.H1 := by
  intro n
  exact OMA.Fable.bin_count_carries n
