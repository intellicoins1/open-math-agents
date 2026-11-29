import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6
import Mathlib

namespace OMA.Fable

theorem sq_dvd_two_pow_add_one (a q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqa : q ∣ a)
    (hd : q ∣ 2 ^ a + 1) : q ^ 2 ∣ 2 ^ a + 1 := by
  obtain ⟨b, rfl⟩ := hqa
  haveI : Fact q.Prime := Fact.mk hq
  have hodd : Odd q := hq.eq_two_or_odd'.resolve_left hq2
  have h1 : q ∣ 2 ^ b + 1 := by
    have e1 : ((2 ^ (q * b) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at e1 ⊢
    rw [mul_comm, pow_mul, ZMod.pow_card] at e1
    exact e1
  have hx : ¬ q ∣ 2 ^ b := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  have h2 := padicValNat.pow_add_pow hodd (x := 2 ^ b) (y := 1) h1 hx hodd
  rw [one_pow, padicValNat_self, ← pow_mul, mul_comm b q] at h2
  have h3 : 1 ≤ padicValNat q (2 ^ b + 1) := one_le_padicValNat_of_dvd (by positivity) h1
  exact (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H1 := by
  intro a q hq hq2 hqa hd
  exact OMA.Fable.sq_dvd_two_pow_add_one a q hq hq2 hqa hd
