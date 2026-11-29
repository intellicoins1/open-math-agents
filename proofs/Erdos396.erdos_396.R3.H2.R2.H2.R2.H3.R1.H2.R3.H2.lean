import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3
import Mathlib

namespace OMA.Fable

theorem pow_dvd_card (s : Finset ℕ) (p n L : ℕ) (hp : 2 ≤ p) (hL : p ^ L ∣ n + 1)
    [DecidablePred fun j => p ^ j ≤ 2 * (n % p ^ j)]
    (hs : ∀ j, 1 ≤ j → j ≤ L → j ∈ s) :
    L ≤ (s.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hsub : Finset.Icc 1 L ⊆ s.filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    refine Finset.mem_filter.mpr ⟨hs j hj.1 hj.2, ?_⟩
    have hpos : 0 < p ^ j := Nat.pow_pos (by omega)
    have h2 : 2 ≤ p ^ j := le_trans hp (Nat.le_self_pow (by omega) p)
    obtain ⟨c, hc⟩ := (pow_dvd_pow p hj.2).trans hL
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := by
      rcases c with _ | c'
      · simp at hc
      · exact ⟨c', rfl⟩
    have hn : n = p ^ j * c' + (p ^ j - 1) := by
      rw [Nat.mul_succ] at hc
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  calc L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := Finset.card_le_card hsub

theorem pow_le_of_dvd_succ (p n L j : ℕ) (hp : 2 ≤ p) (hn : 0 < n) (hL : p ^ L ∣ n + 1)
    (hj : j ≤ L) : p ^ j ≤ 2 * n ∧ j ≤ n := by
  have h1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hL
  have h2 : p ^ j ≤ p ^ L := Nat.pow_le_pow_right (by omega) hj
  have h3 : j < p ^ j := Nat.lt_pow_self (by omega)
  constructor <;> omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3.H2 := by
  intro p a n hp hn hL
  exact OMA.Fable.pow_dvd_card _ p n a hp.two_le hL
    (fun j h1 h2 => Finset.mem_Icc.mpr ⟨h1, Nat.le_log_of_pow_le hp.one_lt
      (OMA.Fable.pow_le_of_dvd_succ p n a j hp.two_le hn hL h2).1⟩)
