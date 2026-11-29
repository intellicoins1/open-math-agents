import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3
import Mathlib

namespace OMA.Fable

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

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R3.H1 := by
  intro p q i hp hi
  have : Fact p.Prime := ⟨hp⟩
  rw [dvd_iff_padicValNat_ne_zero (Nat.centralBinom_ne_zero _),
    dvd_iff_padicValNat_ne_zero (Nat.centralBinom_ne_zero _),
    OMA.Fable.central_shift_val p q i hp hi]
