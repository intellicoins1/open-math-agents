import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1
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

theorem val_sub_eq (p a n i : ℕ) (hp : p.Prime) (hd : p ^ a ∣ n + 1) (hin : i < n)
    (hv : padicValNat p (i + 1) < a) : padicValNat p (n - i) = padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : n - i ≠ 0 := by omega
  have hi1 : i + 1 ≠ 0 := by omega
  apply le_antisymm
  · by_contra hcon
    have hlt : padicValNat p (i + 1) + 1 ≤ padicValNat p (n - i) := by omega
    have h1 : p ^ (padicValNat p (i + 1) + 1) ∣ n - i :=
      (pow_dvd_pow p hlt).trans pow_padicValNat_dvd
    have h2 : p ^ (padicValNat p (i + 1) + 1) ∣ n - i + (i + 1) := by
      have e : n - i + (i + 1) = n + 1 := by omega
      rw [e]
      exact (pow_dvd_pow p (by omega)).trans hd
    have h3 : p ^ (padicValNat p (i + 1) + 1) ∣ i + 1 := (Nat.dvd_add_right h1).mp h2
    have h4 := (padicValNat_dvd_iff_le hi1).mp h3
    omega
  · have h1 : p ^ padicValNat p (i + 1) ∣ i + 1 := pow_padicValNat_dvd
    have h2 : p ^ padicValNat p (i + 1) ∣ i + 1 + (n - i) := by
      have e : i + 1 + (n - i) = n + 1 := by omega
      rw [e]
      exact (pow_dvd_pow p (by omega)).trans hd
    exact (padicValNat_dvd_iff_le hne).mp ((Nat.dvd_add_right h1).mp h2)

theorem sum_val_fact (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), Nat.add_comm]

theorem val_desc (p n : ℕ) [Fact p.Prime] : ∀ k : ℕ, k ≤ n →
    padicValNat p (n.descFactorial k) = ∑ i ∈ Finset.range k, padicValNat p (n - i) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have h1 : n - k ≠ 0 := by omega
    have h2 : n.descFactorial k ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [Nat.descFactorial_succ, padicValNat.mul h1 h2, ih (by omega), Finset.sum_range_succ,
      Nat.add_comm]

theorem pow_dvd_central (p a n : ℕ) (hp : p.Prime) (hn : 0 < n) (h : p ^ a ∣ n + 1) :
    a ≤ (Nat.centralBinom n).factorization p := by
  rw [kummer_Icc p n hp]
  exact pow_dvd_card _ p n a hp.two_le h
    (fun j h1 h2 => Finset.mem_Icc.mpr ⟨h1, Nat.le_log_of_pow_le hp.one_lt
      (pow_le_of_dvd_succ p n a j hp.two_le hn h h2).1⟩)

theorem pow_dvd_central_any (p a n : ℕ) (hp : p.Prime) (h : p ^ a ∣ n + 1) :
    a ≤ (Nat.centralBinom n).factorization p := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 : p ^ a = 1 := Nat.dvd_one.mp h
    have h2 : a = 0 := by
      by_contra hne
      have h3 := Nat.one_lt_pow hne hp.one_lt
      omega
    omega
  · exact pow_dvd_central p a n hp hn h

theorem sum_val_le_succ (p k n : ℕ) (hp : p.Prime) (hk : k < n) (hd : p ^ (k + 1) ∣ n + 1) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    have hik := Finset.mem_range.mp hi
    have h1 : padicValNat p (i + 1) ≤ Nat.log p (i + 1) := padicValNat_le_nat_log _
    have h2 : Nat.log p (i + 1) < i + 1 := Nat.log_lt_self p (by omega)
    exact val_sub_eq p (k + 1) n i hp hd (by omega) (by omega)
  rw [Finset.sum_congr rfl hterm, sum_val_fact p (k + 1)]
  have h3 := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  have h4 : 1 ≤ p - 1 := by
    have h5 := hp.two_le
    omega
  calc padicValNat p (k + 1).factorial
      ≤ (p - 1) * padicValNat p (k + 1).factorial := Nat.le_mul_of_pos_left _ h4
    _ = (k + 1) - (Nat.digits p (k + 1)).sum := h3
    _ ≤ k + 1 := Nat.sub_le _ _

theorem desc_le_central_of_fact_sq (L n : ℕ) (hL : 0 < L) (hLn : L ≤ n)
    (hd : (2 * L).factorial ^ 2 ∣ n + 1) (p : ℕ) (hp : p.Prime) (hpL : p ≤ 2 * L) :
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hF : (2 * L).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hv1 : 1 ≤ padicValNat p (2 * L).factorial :=
    one_le_padicValNat_of_dvd hF ((Nat.Prime.dvd_factorial hp).mpr hpL)
  have hsq : padicValNat p ((2 * L).factorial ^ 2) = 2 * padicValNat p (2 * L).factorial :=
    padicValNat.pow _ 2
  have hpa : p ^ (2 * padicValNat p (2 * L).factorial) ∣ n + 1 := by
    rw [← hsq]
    exact pow_padicValNat_dvd.trans hd
  have h1 := pow_dvd_central p _ n hp (by omega) hpa
  rw [Nat.factorization_def _ hp, val_desc p n L hLn]
  have hterm : ∀ i ∈ Finset.range L, padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    have hiL := Finset.mem_range.mp hi
    have hdiv : i + 1 ∣ (2 * L).factorial :=
      (Nat.dvd_factorial (by omega) (by omega : i + 1 ≤ L)).trans
        (Nat.factorial_dvd_factorial (by omega))
    have hle : padicValNat p (i + 1) ≤ padicValNat p (2 * L).factorial :=
      (padicValNat_dvd_iff_le hF).mp (pow_padicValNat_dvd.trans hdiv)
    exact val_sub_eq p _ n i hp hpa (by omega) (by omega)
  rw [Finset.sum_congr rfl hterm, sum_val_fact p L]
  have hle2 : padicValNat p L.factorial ≤ padicValNat p (2 * L).factorial :=
    (padicValNat_dvd_iff_le hF).mp
      (pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial (by omega)))
  omega

theorem fact_choose_le (p k n : ℕ) (hp : p.Prime) (hk : k + 1 ≤ n) (hd : p ^ (k + 1) ∣ n + 1) :
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ k + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p =
      (n.descFactorial (k + 1)).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hk).ne', Finsupp.coe_add,
      Pi.add_apply]
  rw [h1, Nat.factorization_def _ hp, val_desc p n (k + 1) hk]
  exact sum_val_le_succ p k n hp (by omega) hd

theorem val_shift_fact (B n i p : ℕ) (hp : p.Prime) (hpB : p ≤ B) (hi : i + 1 ≤ B) (hin : i < n)
    (hd : B.factorial ^ 2 ∣ n + 1) : (n - i).factorization p = (i + 1).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hF : B.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hv1 : 1 ≤ padicValNat p B.factorial :=
    one_le_padicValNat_of_dvd hF ((Nat.Prime.dvd_factorial hp).mpr hpB)
  have hsq : padicValNat p (B.factorial ^ 2) = 2 * padicValNat p B.factorial :=
    padicValNat.pow _ 2
  have hpa : p ^ (2 * padicValNat p B.factorial) ∣ n + 1 := by
    rw [← hsq]
    exact pow_padicValNat_dvd.trans hd
  have hdiv : i + 1 ∣ B.factorial := Nat.dvd_factorial (by omega) hi
  have hle : padicValNat p (i + 1) ≤ padicValNat p B.factorial :=
    (padicValNat_dvd_iff_le hF).mp (pow_padicValNat_dvd.trans hdiv)
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  exact val_sub_eq p _ n i hp hpa hin (by omega)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1.H2 := by
  intro B n i p hp hpB hi hin hd
  exact OMA.Fable.val_shift_fact B n i p hp hpB hi hin hd
