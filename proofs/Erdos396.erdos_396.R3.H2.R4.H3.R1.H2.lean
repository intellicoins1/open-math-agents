import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1
import Mathlib

namespace OMA.Fable

theorem shift_card_aux (p v m : ℕ) (hp : p.Prime) :
    ((Finset.Ico 1 (2 * (p ^ v * m) + 1)).filter
      (fun j => p ^ j ≤ 2 * ((p ^ v * m) % p ^ j))).card ≤
      ((Finset.Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
  have hpv : 0 < p ^ v := Nat.pow_pos hp.pos
  have hgt : ∀ j, p ^ j ≤ 2 * ((p ^ v * m) % p ^ j) → v < j := by
    intro j hj
    by_contra hle
    have hd : p ^ j ∣ p ^ v * m := Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) m
    rw [Nat.mod_eq_zero_of_dvd hd] at hj
    have hpos : 0 < p ^ j := Nat.pow_pos hp.pos
    omega
  refine Finset.card_le_card_of_injOn (fun j => j - v) ?_ ?_
  · intro j hj
    have hj' : j ∈ (Finset.Ico 1 (2 * (p ^ v * m) + 1)).filter
        (fun j => p ^ j ≤ 2 * ((p ^ v * m) % p ^ j)) := hj
    obtain ⟨hI, hle⟩ := Finset.mem_filter.mp hj'
    have hvj := hgt j hle
    have hsplit : p ^ j = p ^ v * p ^ (j - v) := by
      rw [← pow_add]
      congr 1
      omega
    have e : (p ^ v * m) % p ^ j = p ^ v * (m % p ^ (j - v)) := by
      rw [hsplit, Nat.mul_mod_mul_left]
    have h1 : p ^ v * p ^ (j - v) ≤ p ^ v * (2 * (m % p ^ (j - v))) := by
      rw [← hsplit]
      calc p ^ j ≤ 2 * ((p ^ v * m) % p ^ j) := hle
        _ = p ^ v * (2 * (m % p ^ (j - v))) := by rw [e]; ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hpv
    have h3 : m % p ^ (j - v) ≤ m := Nat.mod_le _ _
    have h4 : j - v < p ^ (j - v) := Nat.lt_pow_self hp.one_lt
    show j - v ∈ (Finset.Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩
  · intro a ha b hb hab
    have ha' : a ∈ (Finset.Ico 1 (2 * (p ^ v * m) + 1)).filter
        (fun j => p ^ j ≤ 2 * ((p ^ v * m) % p ^ j)) := ha
    have hb' : b ∈ (Finset.Ico 1 (2 * (p ^ v * m) + 1)).filter
        (fun j => p ^ j ≤ 2 * ((p ^ v * m) % p ^ j)) := hb
    have h1 := hgt a (Finset.mem_filter.mp ha').2
    have h2 := hgt b (Finset.mem_filter.mp hb').2
    have h3 : a - v = b - v := hab
    omega

theorem shift_card (N p : ℕ) (hp : p.Prime) :
    ((Finset.Ico 1 (2 * N + 1)).filter (fun j => p ^ j ≤ 2 * (N % p ^ j))).card ≤
      ((Finset.Ico 1 (2 * (N / p ^ padicValNat p N) + 1)).filter
        (fun j => p ^ j ≤ 2 * ((N / p ^ padicValNat p N) % p ^ j))).card := by
  have hNm : p ^ padicValNat p N * (N / p ^ padicValNat p N) = N :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have h := shift_card_aux p (padicValNat p N) (N / p ^ padicValNat p N) hp
  rw [hNm] at h
  exact h

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1.H2 := by
  intro N p hp _ v m
  exact OMA.Fable.shift_card N p hp
