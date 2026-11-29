import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1
import Mathlib

namespace OMA.Fable

theorem central_mul_prime (p q : ℕ) (hp : p.Prime) :
    (p * q).centralBinom.factorization p = q.centralBinom.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : ∀ m : ℕ, (Nat.digits p (p * m)).sum = (Nat.digits p m).sum := by
    intro m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    · rw [Nat.digits_base_mul hp.one_lt hm, List.sum_cons, Nat.zero_add]
  have h1 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := p * q) (n := p * q)
  have h2 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := q) (n := q)
  have e2 : (Nat.digits p (p * q + p * q)).sum = (Nat.digits p (q + q)).sum := by
    rw [← Nat.mul_add, hd]
  rw [e2, hd] at h1
  have hp1 : 0 < p - 1 := by
    have h3 := hp.two_le
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, two_mul, two_mul,
    Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  exact Nat.eq_of_mul_eq_mul_left hp1 (h1.trans h2.symm)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H1 := by
  intro p q hp
  exact OMA.Fable.central_mul_prime p q hp
