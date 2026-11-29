import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2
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

theorem class_card (M q T c : ℕ) (hq : 0 < q) (hcop : Nat.Coprime q M) :
    ((Finset.range T).filter (fun u => q ∣ M * (u + 1) - c ∧ c ≤ M * (u + 1))).card ≤
      T / q + 1 := by
  have key : ∀ a b : ℕ, a ≤ b → q ∣ M * (a + 1) - c → c ≤ M * (a + 1) →
      q ∣ M * (b + 1) - c → a / q = b / q → a = b := by
    intro a b hab ha hca hb hdiv
    have h1 : q ∣ (M * (b + 1) - c) - (M * (a + 1) - c) := Nat.dvd_sub hb ha
    have h4 : M * (b + 1) = M * (a + 1) + M * (b - a) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have h2 : (M * (b + 1) - c) - (M * (a + 1) - c) = M * (b - a) := by omega
    rw [h2] at h1
    have h5 : q ∣ b - a := hcop.dvd_of_dvd_mul_left h1
    by_contra hne
    have h6 : q ≤ b - a := Nat.le_of_dvd (by omega) h5
    have h7 : a / q + 1 ≤ b / q := by
      calc a / q + 1 = (a + q) / q := (Nat.add_div_right a hq).symm
        _ ≤ b / q := Nat.div_le_div_right (by omega)
    omega
  have h : ((Finset.range T).filter (fun u => q ∣ M * (u + 1) - c ∧ c ≤ M * (u + 1))).card ≤
      (Finset.range (T / q + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun u => u / q) ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hu.1))
    · intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu hv
      have huv' : u / q = v / q := huv
      rcases Nat.le_total u v with h | h
      · exact key u v h hu.2.1 hu.2.2 hv.2.1 huv'
      · exact (key v u h hv.2.1 hv.2.2 hu.2.1 huv'.symm).symm
  rw [Finset.card_range] at h
  exact h

theorem sum_inv_sq_floor (T B S : ℕ) (hB : 0 < B) :
    ∑ n ∈ Finset.Ioc B S, T / n ^ 2 ≤ T / B := by
  rcases Nat.lt_or_ge S B with hSB | hSB
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp
  have hB0 : B ≠ 0 := by omega
  rw [Nat.le_div_iff_mul_le hB]
  have h1 : ((∑ n ∈ Finset.Ioc B S, T / n ^ 2 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Ioc B S, (T : ℝ) * (((n : ℝ) ^ 2)⁻¹) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    calc ((T / n ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / ((n ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (T : ℝ) * (((n : ℝ) ^ 2)⁻¹) := by rw [Nat.cast_pow, div_eq_mul_inv]
  have h2 : ∑ n ∈ Finset.Ioc B S, (T : ℝ) * (((n : ℝ) ^ 2)⁻¹) ≤ (T : ℝ) * ((B : ℝ)⁻¹) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
    have h3 := sum_Ioc_inv_sq_le_sub (α := ℝ) hB0 hSB
    have h4 : (0 : ℝ) ≤ ((S : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg S)
    linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hreal : ((∑ n ∈ Finset.Ioc B S, T / n ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ (T : ℝ) := by
    calc ((∑ n ∈ Finset.Ioc B S, T / n ^ 2 : ℕ) : ℝ) * (B : ℝ)
        ≤ ((T : ℝ) * ((B : ℝ)⁻¹)) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right (le_trans h1 h2) hBpos.le
      _ = (T : ℝ) := by field_simp
  exact_mod_cast hreal

theorem sq_div_cover (k C B T M S : ℕ) (hM : M = B.factorial ^ (k + 1))
    (hS : S = Nat.sqrt (M * T)) (hB : 2 * C * (k + 1) + 2 ≤ B)
    (hT : 4 * C ^ 2 * (k + 1) ^ 2 * M ≤ T) (X : Finset ℕ)
    (hX : X ⊆ (Finset.range (k + 1)).biUnion (fun i =>
      ((Finset.Ioc B S).filter Nat.Prime).biUnion (fun p =>
        (Finset.range T).filter
          (fun u => p ^ 2 ∣ M * (u + 1) - (1 + i) ∧ 1 + i ≤ M * (u + 1))))) :
    C * X.card ≤ T := by
  have hclass : ∀ i ∈ Finset.range (k + 1), ∀ p ∈ (Finset.Ioc B S).filter Nat.Prime,
      ((Finset.range T).filter
        (fun u => p ^ 2 ∣ M * (u + 1) - (1 + i) ∧ 1 + i ≤ M * (u + 1))).card ≤
        T / p ^ 2 + 1 := by
    intro i _ p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpp : p.Prime := hp.2
    have hcop : Nat.Coprime (p ^ 2) M := by
      rw [hM]
      apply Nat.Coprime.pow
      rw [Nat.Prime.coprime_iff_not_dvd hpp, Nat.Prime.dvd_factorial hpp]
      omega
    exact class_card M (p ^ 2) T (1 + i) (Nat.pow_pos hpp.pos) hcop
  have hprimes : ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (T / p ^ 2 + 1) ≤ T / B + S := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one]
    have h1 : ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, T / p ^ 2 ≤
        ∑ n ∈ Finset.Ioc B S, T / n ^ 2 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : ((Finset.Ioc B S).filter Nat.Prime).card ≤ S := by
      calc ((Finset.Ioc B S).filter Nat.Prime).card ≤ (Finset.Ioc B S).card :=
            Finset.card_filter_le _ _
        _ = S - B := Nat.card_Ioc B S
        _ ≤ S := Nat.sub_le _ _
    exact Nat.add_le_add (le_trans h1 (sum_inv_sq_floor T B S (by omega))) h2
  have hcard : X.card ≤ (k + 1) * (T / B + S) := by
    calc X.card ≤ ((Finset.range (k + 1)).biUnion (fun i =>
          ((Finset.Ioc B S).filter Nat.Prime).biUnion (fun p =>
            (Finset.range T).filter
              (fun u => p ^ 2 ∣ M * (u + 1) - (1 + i) ∧ 1 + i ≤ M * (u + 1))))).card :=
          Finset.card_le_card hX
      _ ≤ ∑ i ∈ Finset.range (k + 1), (((Finset.Ioc B S).filter Nat.Prime).biUnion (fun p =>
            (Finset.range T).filter
              (fun u => p ^ 2 ∣ M * (u + 1) - (1 + i) ∧ 1 + i ≤ M * (u + 1)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime,
            (T / p ^ 2 + 1) :=
          Finset.sum_le_sum (fun i hi => le_trans Finset.card_biUnion_le
            (Finset.sum_le_sum (fun p hp => hclass i hi p hp)))
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B + S) := Finset.sum_le_sum (fun _ _ => hprimes)
      _ = (k + 1) * (T / B + S) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have ha : 2 * (C * (k + 1) * (T / B)) ≤ T := by
    calc 2 * (C * (k + 1) * (T / B)) = (2 * C * (k + 1)) * (T / B) := by ring
      _ ≤ B * (T / B) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ T := Nat.mul_div_le T B
  have hb : 2 * (C * (k + 1) * S) ≤ T := by
    have h10 : (2 * (C * (k + 1) * S)) ^ 2 ≤ T ^ 2 := by
      calc (2 * (C * (k + 1) * S)) ^ 2 = 4 * C ^ 2 * (k + 1) ^ 2 * (S * S) := by ring
        _ ≤ 4 * C ^ 2 * (k + 1) ^ 2 * (M * T) := by
            rw [hS]
            exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)
        _ = (4 * C ^ 2 * (k + 1) ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right _ hT
        _ = T ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h10
  have h : C * X.card ≤ C * ((k + 1) * (T / B + S)) := Nat.mul_le_mul_left _ hcard
  have e : C * ((k + 1) * (T / B + S)) = C * (k + 1) * (T / B) + C * (k + 1) * S := by ring
  omega

theorem sq_div_mem (k C B T u : ℕ) (hB : 2 * C * (k + 1) + 2 ≤ B)
    (hu : u ∈ Finset.range T ∧ ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
      p ^ 2 ∣ B.factorial ^ (k + 1) * (u + 1) - 1 - i) :
    u ∈ (Finset.range (k + 1)).biUnion (fun i =>
      ((Finset.Ioc B (Nat.sqrt (B.factorial ^ (k + 1) * T))).filter Nat.Prime).biUnion (fun p =>
        (Finset.range T).filter (fun u => p ^ 2 ∣ B.factorial ^ (k + 1) * (u + 1) - (1 + i) ∧
          1 + i ≤ B.factorial ^ (k + 1) * (u + 1)))) := by
  obtain ⟨huT, i, hik, p, hp, hBp, hdvd⟩ := hu
  rw [Finset.mem_range] at huT
  have h1 : 2 ≤ B.factorial := le_trans (by omega) (Nat.self_le_factorial B)
  have h2 : 2 ^ (k + 1) ≤ B.factorial ^ (k + 1) := Nat.pow_le_pow_left h1 _
  have h3 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hMu : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos u)
  have hpos : 0 < B.factorial ^ (k + 1) * (u + 1) - 1 - i := by omega
  have hle : p ^ 2 ≤ B.factorial ^ (k + 1) * (u + 1) - 1 - i := Nat.le_of_dvd hpos hdvd
  have hMT : B.factorial ^ (k + 1) * (u + 1) ≤ B.factorial ^ (k + 1) * T :=
    Nat.mul_le_mul_left _ (by omega)
  have hpS : p ≤ Nat.sqrt (B.factorial ^ (k + 1) * T) := by
    rw [Nat.le_sqrt']
    omega
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hpS⟩, hp⟩, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨huT, ?_, by omega⟩
  have e : B.factorial ^ (k + 1) * (u + 1) - (1 + i) =
      B.factorial ^ (k + 1) * (u + 1) - 1 - i := by omega
  rw [e]
  exact hdvd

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

theorem digit_block_count (k M T p d : ℕ) (hp : 2 ≤ p) (hcop : Nat.Coprime p M) (hM : 0 < M)
    (E : Finset ℕ)
    (hE : ∀ t ∈ E, t < T ∧ (M * (t + 1) - 1) % p ≤ k ∧
      ∀ r, 1 ≤ r → r ≤ d → 2 * (((M * (t + 1) - 1) / p ^ r) % p) < p) :
    E.card ≤ (T / p ^ (d + 1) + 1) * ((k + 1) * ((p + 1) / 2) ^ d) := by
  have hp0 : 0 < p := by omega
  have hq : 0 < p ^ (d + 1) := pow_pos hp0 _
  have hcopq : Nat.Coprime (p ^ (d + 1)) M := Nat.Coprime.pow_left _ hcop
  obtain ⟨R, hRdef⟩ : ∃ R : Finset ℕ, R = (Finset.range (p ^ (d + 1))).filter
      (fun c => c % p ≤ k ∧ ∀ r < d, 2 * ((c / p ^ (r + 1)) % p) < p) := ⟨_, rfl⟩
  have hRmem : ∀ c, c ∈ R ↔ c < p ^ (d + 1) ∧ c % p ≤ k ∧
      ∀ r < d, 2 * ((c / p ^ (r + 1)) % p) < p := by
    intro c
    rw [hRdef, Finset.mem_filter, Finset.mem_range]
  have hRcard : R.card ≤ (k + 1) * ((p + 1) / 2) ^ d := by
    refine le_trans (Finset.card_le_card_of_injOn (fun c : ℕ => (c % p, c / p))
      (t := (Finset.range (k + 1)) ×ˢ ((Finset.range (p ^ d)).filter
        (fun x => ∀ j < d, 2 * ((x / p ^ j) % p) < p))) ?_ ?_) ?_
    · intro c hc
      obtain ⟨hcq, hc0, hcd⟩ := (hRmem c).mp (Finset.mem_coe.mp hc)
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩)
      · show c % p < k + 1
        omega
      · show c / p < p ^ d
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ']
        exact hcq
      · intro j hj
        show 2 * ((c / p / p ^ j) % p) < p
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hcd j hj
    · intro a _ b _ hab
      have h1 : a % p = b % p := congrArg Prod.fst hab
      have h2 : a / p = b / p := congrArg Prod.snd hab
      calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
        _ = p * (b / p) + b % p := by rw [h1, h2]
        _ = b := Nat.div_add_mod b p
    · rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul_left _ (small_digits_card p hp d)
  have hsub : E ⊆ R.biUnion (fun c => (Finset.range T).filter
      (fun u => p ^ (d + 1) ∣ M * (u + 1) - (c + 1) ∧ c + 1 ≤ M * (u + 1))) := by
    intro t ht
    obtain ⟨htT, h0, hdig⟩ := hE t ht
    have hpos : 1 ≤ M * (t + 1) := Nat.mul_pos hM (Nat.succ_pos t)
    have hmd := Nat.mod_add_div (M * (t + 1) - 1) (p ^ (d + 1))
    have hml := Nat.mod_le (M * (t + 1) - 1) (p ^ (d + 1))
    rw [Finset.mem_biUnion]
    refine ⟨(M * (t + 1) - 1) % p ^ (d + 1), (hRmem _).mpr ⟨Nat.mod_lt _ hq, ?_, ?_⟩, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero d))]
      exact h0
    · intro r hr
      rw [digit_mod _ p (d + 1) (r + 1) (by omega)]
      exact hdig (r + 1) (by omega) (by omega)
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨htT, ⟨(M * (t + 1) - 1) / p ^ (d + 1), by omega⟩, by omega⟩
  calc E.card ≤ (R.biUnion (fun c => (Finset.range T).filter
        (fun u => p ^ (d + 1) ∣ M * (u + 1) - (c + 1) ∧ c + 1 ≤ M * (u + 1)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ R, ((Finset.range T).filter
          (fun u => p ^ (d + 1) ∣ M * (u + 1) - (c + 1) ∧ c + 1 ≤ M * (u + 1))).card :=
        Finset.card_biUnion_le
    _ ≤ R.card • (T / p ^ (d + 1) + 1) :=
        Finset.sum_le_card_nsmul _ _ _
          (fun c _ => class_card M (p ^ (d + 1)) T (c + 1) hq hcopq)
    _ ≤ (T / p ^ (d + 1) + 1) * ((k + 1) * ((p + 1) / 2) ^ d) := by
        rw [smul_eq_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hRcard

theorem block_bound_rat (k T p d c : ℕ) (hp : 3 ≤ p) (hT : p ^ (d + 1) ≤ T)
    (hc : c ≤ (T / p ^ (d + 1) + 1) * ((k + 1) * ((p + 1) / 2) ^ d)) :
    (c : ℚ) ≤ 2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d * (1 / (p : ℚ)) := by
  have hp0 : (0 : ℚ) < (p : ℚ) := by
    have hpn : 0 < p := by omega
    exact_mod_cast hpn
  have hpq : (0 : ℚ) < (p : ℚ) ^ (d + 1) := pow_pos hp0 _
  have hc' : (c : ℚ) ≤ (((T / p ^ (d + 1) : ℕ) : ℚ) + 1) *
      (((k : ℚ) + 1) * (((p + 1) / 2 : ℕ) : ℚ) ^ d) := by
    exact_mod_cast hc
  have h1 : (((T / p ^ (d + 1) : ℕ) : ℚ) + 1) ≤ 2 * (T : ℚ) / (p : ℚ) ^ (d + 1) := by
    have ha : ((T / p ^ (d + 1) : ℕ) : ℚ) ≤ (T : ℚ) / ((p ^ (d + 1) : ℕ) : ℚ) := Nat.cast_div_le
    have hb : (1 : ℚ) ≤ (T : ℚ) / (p : ℚ) ^ (d + 1) := by
      rw [one_le_div hpq]
      exact_mod_cast hT
    rw [Nat.cast_pow] at ha
    have e : 2 * (T : ℚ) / (p : ℚ) ^ (d + 1)
        = (T : ℚ) / (p : ℚ) ^ (d + 1) + (T : ℚ) / (p : ℚ) ^ (d + 1) := by ring
    rw [e]
    linarith
  have h2 : (((p + 1) / 2 : ℕ) : ℚ) ≤ (2 / 3 : ℚ) * (p : ℚ) := by
    have ha : (((p + 1) / 2 : ℕ) : ℚ) ≤ ((p + 1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := Nat.cast_div_le
    have hb : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    push_cast at ha
    linarith
  have h3 : (((p + 1) / 2 : ℕ) : ℚ) ^ d ≤ ((2 / 3 : ℚ) * (p : ℚ)) ^ d :=
    pow_le_pow_left₀ (by positivity) h2 d
  have hk : (0 : ℚ) ≤ (k : ℚ) + 1 := by positivity
  refine le_trans hc' ?_
  calc (((T / p ^ (d + 1) : ℕ) : ℚ) + 1) * (((k : ℚ) + 1) * (((p + 1) / 2 : ℕ) : ℚ) ^ d)
      ≤ (2 * (T : ℚ) / (p : ℚ) ^ (d + 1)) * (((k : ℚ) + 1) * ((2 / 3 : ℚ) * (p : ℚ)) ^ d) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 hk) (by positivity) (by positivity)
    _ = 2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d * (1 / (p : ℚ)) := by
        rw [mul_pow, pow_succ]
        field_simp

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2.H1 := by
  intro k M T p d hp h2 hkp hkM hpM hT
  classical
  dsimp only
  have hcop : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpM
  refine OMA.Fable.block_bound_rat k T p d _ (by omega) hT
    (OMA.Fable.digit_block_count k M T p d hp.two_le hcop (by omega) _ ?_)
  intro t ht
  obtain ⟨htT, ⟨i, hik, hd⟩, hdig⟩ := Finset.mem_filter.mp ht
  refine ⟨Finset.mem_range.mp htT, ?_, fun r _ _ => hdig r⟩
  rcases Nat.lt_or_ge (M * (t + 1) - 1) i with hlt | hge
  · have hlt' : M * (t + 1) - 1 < p := by omega
    rw [Nat.mod_eq_of_lt hlt']
    omega
  · obtain ⟨c, hc⟩ := hd
    have hn : M * (t + 1) - 1 = p * c + i := by omega
    have hip : i < p := by omega
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
    exact hik
