import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib

namespace OMA.Fable

theorem digit_mod (x q L j : ℕ) (hj : j < L) : x % q ^ L / q ^ j % q = x / q ^ j % q := by
  have h1 : q ^ L = q ^ j * q ^ (L - j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self q (by omega))

theorem small_digits_card (q : ℕ) (hq : 2 ≤ q) : ∀ L : ℕ,
    ((Finset.range (q ^ L)).filter
      (fun x => ∀ j < L, 2 * ((x / q ^ j) % q) < q)).card ≤ ((q + 1) / 2) ^ L := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have hqL : 0 < q ^ L := Nat.pow_pos (by omega)
    calc ((Finset.range (q ^ (L + 1))).filter
          (fun x => ∀ j < L + 1, 2 * ((x / q ^ j) % q) < q)).card
        ≤ (((Finset.range (q ^ L)).filter
            (fun x => ∀ j < L, 2 * ((x / q ^ j) % q) < q)) ×ˢ
            Finset.range ((q + 1) / 2)).card := by
          refine Finset.card_le_card_of_injOn (fun x => (x % q ^ L, x / q ^ L)) ?_ ?_
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
              Finset.mem_range]
            refine ⟨⟨Nat.mod_lt _ hqL, fun j hj => ?_⟩, ?_⟩
            · rw [digit_mod x q L j hj]
              exact hx.2 j (by omega)
            · have h0 : x < q ^ L * q := by
                rw [← pow_succ]
                exact hx.1
              have h1 : x / q ^ L < q := Nat.div_lt_of_lt_mul h0
              have h2 := hx.2 L (Nat.lt_succ_self L)
              rw [Nat.mod_eq_of_lt h1] at h2
              show x / q ^ L < (q + 1) / 2
              omega
          · intro x _ y _ hxy
            have h1 : x % q ^ L = y % q ^ L := congrArg Prod.fst hxy
            have h2 : x / q ^ L = y / q ^ L := congrArg Prod.snd hxy
            rw [← Nat.div_add_mod x (q ^ L), ← Nat.div_add_mod y (q ^ L), h1, h2]
      _ = ((Finset.range (q ^ L)).filter
            (fun x => ∀ j < L, 2 * ((x / q ^ j) % q) < q)).card *
            ((q + 1) / 2) := by rw [Finset.card_product, Finset.card_range]
      _ ≤ ((q + 1) / 2) ^ L * ((q + 1) / 2) := Nat.mul_le_mul_right _ ih
      _ = ((q + 1) / 2) ^ (L + 1) := by rw [pow_succ]

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R3.H1 := by
  intro p d hp
  refine le_trans (Finset.card_le_card ?_) (OMA.Fable.small_digits_card p hp d)
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, fun j hj => hc.2 j (Finset.mem_range.mpr hj)⟩
