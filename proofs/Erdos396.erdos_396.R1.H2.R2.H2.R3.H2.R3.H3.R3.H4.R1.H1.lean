import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1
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

theorem carry_chain (n p r : ℕ) (h0 : p ≤ 2 * ((n / p ^ r) % p)) :
    ∀ t : ℕ, (∀ j, r < j → j < r + 1 + t → p ≤ 2 * ((n / p ^ j) % p) + 1) →
      p ^ (r + 1 + t) ≤ 2 * (n % p ^ (r + 1 + t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact carry_of_digit n p r h0
  | succ t ih =>
    intro h
    have hc := ih (fun j h1 h2 => h j h1 (by omega))
    have hd := h (r + 1 + t) (by omega) (by omega)
    have e : r + 1 + (t + 1) = r + 1 + t + 1 := by omega
    rw [e, Nat.mod_pow_succ, pow_succ]
    have h3 : p ^ (r + 1 + t) * p ≤ p ^ (r + 1 + t) * (2 * (n / p ^ (r + 1 + t) % p) + 1) :=
      Nat.mul_le_mul_left _ hd
    have h4 : p ^ (r + 1 + t) * (2 * (n / p ^ (r + 1 + t) % p) + 1) =
        2 * (p ^ (r + 1 + t) * (n / p ^ (r + 1 + t) % p)) + p ^ (r + 1 + t) := by ring
    omega

theorem carry_chain_sum (n p r a : ℕ) (hp : p.Prime) (h0 : p ≤ 2 * ((n / p ^ r) % p))
    (h : ∀ j, r < j → j < r + a → p ≤ 2 * ((n / p ^ j) % p) + 1) :
    a ≤ ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have hcar : ∀ j ∈ Finset.Icc (r + 1) (r + a), p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨t, rfl⟩ : ∃ t, j = r + 1 + t := ⟨j - (r + 1), by omega⟩
    exact carry_chain n p r h0 t (fun i h1 h2 => h i h1 (by omega))
  have hsub : Finset.Icc (r + 1) (r + a) ⊆ Finset.Icc 1 (Nat.log p (2 * n)) := by
    intro j hj
    have hc := hcar j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨by omega, Nat.le_log_of_pow_le hp.one_lt
      (le_trans hc (Nat.mul_le_mul_left _ (Nat.mod_le n _)))⟩
  calc a = ∑ _j ∈ Finset.Icc (r + 1) (r + a), 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
        omega
    _ ≤ ∑ j ∈ Finset.Icc (r + 1) (r + a), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hq : 0 < p ^ j := Nat.pow_pos hp.pos
        rw [term_eq (p ^ j) n hq]
        exact (Nat.one_le_div_iff hq).mpr (hcar j hj)
    _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        Finset.sum_le_sum_of_subset hsub

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1.H1 := by
  intro n p r a hp h0 h
  exact OMA.Fable.carry_chain_sum n p r a hp h0 h
