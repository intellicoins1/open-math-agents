import OMAReductions.R_Erdos396_erdos_396_R4_H2_R6
import Mathlib

namespace OMA.Fable

theorem cb_fact_val (p m : ℕ) [Fact p.Prime] :
    padicValNat p (Nat.centralBinom m) + 2 * padicValNat p m.factorial
      = padicValNat p (2 * m).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have h2 : 2 * m - m = m := by omega
  rw [h2, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hc : Nat.centralBinom m ≠ 0 := Nat.centralBinom_ne_zero m
  have hf : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  rw [← h, padicValNat.mul (mul_ne_zero hc hf) hf, padicValNat.mul hc hf]
  ring

theorem cb_shift (p q i : ℕ) (hp : p.Prime) (hi : 2 * i < p) :
    (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  have h1 := cb_fact_val p (p * q + i)
  have h2 := cb_fact_val p q
  have e1 : 2 * (p * q + i) = p * (2 * q) + 2 * i := by ring
  have h3 : padicValNat p (p * (2 * q) + 2 * i).factorial
      = padicValNat p (2 * q).factorial + 2 * q := by
    rw [padicValNat_factorial_mul_add (2 * q) hi, padicValNat_factorial_mul]
  have h4 : padicValNat p (p * q + i).factorial = padicValNat p q.factorial + q := by
    rw [padicValNat_factorial_mul_add q (by omega), padicValNat_factorial_mul]
  rw [e1, h3] at h1
  rw [h4] at h1
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R6.H1 := by
  intro p q i hp hi
  exact OMA.Fable.cb_shift p q i hp hi
