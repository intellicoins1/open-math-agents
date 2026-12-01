import OMAStatements.S_mo_497154

-- Problem: Powerful and square free part of an integer
-- Upstream: formal-conjectures statements/mo-497154.lean:0 (declaration OMA.S_mo_497154.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_497154.Aux

open OMA.S_mo_497154 Finset

/-- primes dividing `n` to exponent at least two -/
abbrev A (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)

/-- primes dividing `n` that are at least `N` -/
abbrev g (N n : ℕ) : ℕ := (n.primeFactors.filter (fun p => N ≤ p)).card

lemma pp_card_le (n : ℕ) : (pp n).primeFactors.card ≤ (A n).card := by
  apply Finset.card_le_card
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  obtain ⟨hqp, hqd, -⟩ := hq
  unfold pp at hqd
  obtain ⟨p, hp, hdp⟩ := ((Nat.Prime.prime hqp).dvd_finsetProd_iff _).1 hqd
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  have := (Nat.prime_dvd_prime_iff_eq hqp hpp).1 (hqp.dvd_of_dvd_pow hdp)
  subst this
  exact hp

lemma sqf_card_ge (n : ℕ) :
    (n.primeFactors.filter (fun p => n.factorization p = 1)).card ≤ (sqf n).primeFactors.card := by
  apply Finset.card_le_card
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  rw [Nat.mem_primeFactors]
  refine ⟨hpp, Finset.dvd_prod_of_mem _ hp, ?_⟩
  unfold sqf
  rw [Finset.prod_ne_zero_iff]
  intro a ha
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 ha).1).ne_zero

lemma omega_split (n : ℕ) :
    (A n).card + (n.primeFactors.filter (fun p => n.factorization p = 1)).card
      = n.primeFactors.card := by
  have : n.primeFactors.filter (fun p => n.factorization p = 1)
      = n.primeFactors.filter (fun p => ¬ 2 ≤ n.factorization p) := by
    apply Finset.filter_congr
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  rw [this]
  exact Finset.card_filter_add_card_filter_not _

lemma good_of (n K : ℕ) (h1 : (A n).card < K) (h2 : 2 * K ≤ g 0 n) :
    (pp n).primeFactors.card < (sqf n).primeFactors.card := by
  have e : g 0 n = n.primeFactors.card := by
    unfold g
    rw [Finset.filter_true_of_mem (fun p _ => Nat.zero_le p)]
  have := omega_split n
  have := pp_card_le n
  have := sqf_card_ge n
  omega

lemma sum_inv_sq (N : ℕ) : ∑ d ∈ Ioc 1 (N+1), (1:ℝ) / ((d:ℝ) * d) ≤ 1 - 1 / ((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hN : (0:ℝ) ≤ N := N.cast_nonneg
    have h1 : (1:ℝ) / (((N:ℝ)+1+1) * ((N:ℝ)+1+1)) ≤ 1/((N:ℝ)+1) - 1/((N:ℝ)+1+1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at ih ⊢
    linarith

lemma A_sub (x n : ℕ) (hn : n ∈ Ioc 0 x) : A n ⊆ (Ioc 1 x).filter (fun d => d * d ∣ n) := by
  intro p hp
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hpd, hn0⟩, h2⟩ := hp
  rw [Finset.mem_Ioc] at hn
  rw [Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨hpp.one_lt, (Nat.le_of_dvd hn.1 hpd).trans hn.2⟩, ?_⟩
  have := (hpp.pow_dvd_iff_le_factorization hn0).2 h2
  rwa [pow_two] at this

lemma sum_A_le (x : ℕ) : ∑ n ∈ Ioc 0 x, (A n).card ≤ ∑ d ∈ Ioc 1 x, x / (d * d) := by
  calc ∑ n ∈ Ioc 0 x, (A n).card
      ≤ ∑ n ∈ Ioc 0 x, ∑ d ∈ Ioc 1 x, if d * d ∣ n then 1 else 0 := by
        apply Finset.sum_le_sum
        intro n hn
        rw [← Finset.card_filter]
        exact Finset.card_le_card (A_sub x n hn)
    _ = ∑ d ∈ Ioc 1 x, ∑ n ∈ Ioc 0 x, if d * d ∣ n then 1 else 0 := Finset.sum_comm
    _ = ∑ d ∈ Ioc 1 x, x / (d * d) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]

lemma sum_A_le_real (x : ℕ) : ((∑ n ∈ Ioc 0 x, (A n).card : ℕ) : ℝ) ≤ x := by
  have h := sum_A_le x
  have h2 : ((∑ d ∈ Ioc 1 x, x / (d * d) : ℕ) : ℝ) ≤ x * ∑ d ∈ Ioc 1 x, (1:ℝ) / ((d:ℝ) * d) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [← mul_div_assoc, mul_one]
    have := Nat.cast_div_le (α := ℝ) (m := x) (n := d * d)
    push_cast at this
    exact this
  have h3 : ∑ d ∈ Ioc 1 x, (1:ℝ) / ((d:ℝ) * d) ≤ 1 := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · obtain ⟨N, rfl⟩ : ∃ N, x = N + 1 := ⟨x - 1, by omega⟩
      have := sum_inv_sq N
      have : (0:ℝ) ≤ 1 / ((N:ℝ)+1) := by positivity
      linarith
  have hx : (0:ℝ) ≤ x := Nat.cast_nonneg x
  calc ((∑ n ∈ Ioc 0 x, (A n).card : ℕ) : ℝ) ≤ ((∑ d ∈ Ioc 1 x, x / (d * d) : ℕ) : ℝ) := by
        exact_mod_cast h
    _ ≤ x * ∑ d ∈ Ioc 1 x, (1:ℝ) / ((d:ℝ) * d) := h2
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left h3 hx
    _ = x := mul_one _

lemma markov (x K : ℕ) :
    (K:ℝ) * ((Ioc 0 x).filter (fun n => K ≤ (A n).card)).card ≤ x := by
  have h : K * ((Ioc 0 x).filter (fun n => K ≤ (A n).card)).card ≤ ∑ n ∈ Ioc 0 x, (A n).card := by
    calc K * ((Ioc 0 x).filter (fun n => K ≤ (A n).card)).card
        = ∑ n ∈ (Ioc 0 x).filter (fun n => K ≤ (A n).card), K := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ (Ioc 0 x).filter (fun n => K ≤ (A n).card), (A n).card :=
          Finset.sum_le_sum (fun n hn => (Finset.mem_filter.1 hn).2)
      _ ≤ ∑ n ∈ Ioc 0 x, (A n).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h' : ((K * ((Ioc 0 x).filter (fun n => K ≤ (A n).card)).card : ℕ) : ℝ)
      ≤ ((∑ n ∈ Ioc 0 x, (A n).card : ℕ) : ℝ) := by exact_mod_cast h
  have := sum_A_le_real x
  rw [Nat.cast_mul] at h'
  linarith

lemma prod_small (N : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N', N ≤ N' ∧ ∏ p ∈ (Ico N N').filter Nat.Prime, (1 - 1 / (p:ℝ)) ≤ δ := by
  set f : ℕ → ℝ := Set.indicator {p | p.Prime} (fun n : ℕ => (1:ℝ) / n) with hf
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    rw [hf]
    apply Set.indicator_nonneg
    intro m _
    positivity
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).1 not_summable_one_div_on_primes
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1
    (ht.eventually_ge_atTop (∑ i ∈ range N, f i - Real.log δ))
  refine ⟨max a N, le_max_right _ _, ?_⟩
  have hsum := Finset.sum_range_add_sum_Ico f (le_max_right a N)
  have hb := ha (max a N) (le_max_left _ _)
  have hS : ∑ k ∈ Ico N (max a N), f k
      = ∑ p ∈ (Ico N (max a N)).filter Nat.Prime, (1:ℝ) / p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : Nat.Prime k <;> simp [hf, hk]
  have hge : -Real.log δ ≤ ∑ p ∈ (Ico N (max a N)).filter Nat.Prime, (1:ℝ) / p := by
    rw [← hS]; linarith
  calc ∏ p ∈ (Ico N (max a N)).filter Nat.Prime, (1 - 1 / (p:ℝ))
      ≤ ∏ p ∈ (Ico N (max a N)).filter Nat.Prime, Real.exp (-(1 / (p:ℝ))) := by
        apply Finset.prod_le_prod
        · intro p hp
          have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
          rw [sub_nonneg, div_le_one (by linarith)]
          linarith
        · intro p _
          have := Real.add_one_le_exp (-(1 / (p:ℝ)))
          linarith
    _ = Real.exp (-∑ p ∈ (Ico N (max a N)).filter Nat.Prime, (1:ℝ) / p) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 (by linarith)
    _ = δ := Real.exp_log hδ

lemma coprime_count (M x : ℕ) (hM : M ≠ 0) :
    (((Ioc 0 x).filter (fun n => M.Coprime n)).card : ℝ) ≤ (Nat.totient M : ℝ) / M * x + M := by
  have h1 : (Ioc 0 x).filter (fun n => M.Coprime n) ⊆ (Ico 1 (1 + x)).filter (fun n => M.Coprime n) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have h2 := (Finset.card_le_card h1).trans (Nat.Ico_filter_coprime_le 1 x hM)
  have hMpos : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have h3 : ((Nat.totient M * (x / M + 1) : ℕ) : ℝ) ≤ (Nat.totient M : ℝ) * ((x:ℝ) / M + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have := Nat.cast_div_le (α := ℝ) (m := x) (n := M)
    linarith
  have h4 : (Nat.totient M : ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
  calc (((Ioc 0 x).filter (fun n => M.Coprime n)).card : ℝ)
      ≤ ((Nat.totient M * (x / M + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ (Nat.totient M : ℝ) * ((x:ℝ) / M + 1) := h3
    _ = (Nat.totient M : ℝ) / M * x + Nat.totient M := by ring
    _ ≤ (Nat.totient M : ℝ) / M * x + M := by linarith

lemma totient_ratio (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (Nat.totient (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (1 - 1 / (p:ℝ)) := by
  have hpos : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hS p hp).ne_zero)
  have h := Nat.totient_eq_mul_prod_factors (∏ p ∈ S, p)
  rw [Nat.primeFactors_prod hS] at h
  have h' : (Nat.totient (∏ p ∈ S, p) : ℝ) = (∏ p ∈ S, (p:ℝ)) * ∏ p ∈ S, (1 - 1 / (p:ℝ)) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at this
    rw [this]
    simp only [one_div]
  have hne : (∏ p ∈ S, (p:ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]; exact_mod_cast hpos
  rw [h', Nat.cast_prod]
  exact mul_div_cancel_left₀ _ hne

lemma g_small (L : ℕ) : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ,
    (((Ioc 0 x).filter (fun n => g N n < L)).card : ℝ) ≤ ε * x + C := by
  induction L with
  | zero =>
    intro N ε hε
    refine ⟨0, fun x => ?_⟩
    have : (Ioc 0 x).filter (fun n => g N n < 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun n _ => Nat.not_lt_zero _)
    rw [this, Finset.card_empty, Nat.cast_zero, add_zero]
    positivity
  | succ L ih =>
    intro N ε hε
    obtain ⟨N', hNN', hprod⟩ := prod_small N (ε/2) (by positivity)
    obtain ⟨C, hC⟩ := ih N' (ε/2) (by positivity)
    set S := (Ico N N').filter Nat.Prime with hSdef
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
    set M := ∏ p ∈ S, p with hMdef
    have hM : M ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hSp p hp).ne_zero)
    refine ⟨M + C, fun x => ?_⟩
    have hsub : (Ioc 0 x).filter (fun n => g N n < L + 1) ⊆
        (Ioc 0 x).filter (fun n => M.Coprime n) ∪ (Ioc 0 x).filter (fun n => g N' n < L) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hc : M.Coprime n
      · left; exact ⟨hn.1, hc⟩
      · right
        refine ⟨hn.1, ?_⟩
        obtain ⟨p, hp, hpM, hpn⟩ := (Nat.Prime.not_coprime_iff_dvd).1 hc
        have hpS : p ∈ S := by
          obtain ⟨q, hq, hpq⟩ := ((Nat.Prime.prime hp).dvd_finsetProd_iff _).1 hpM
          have := (Nat.prime_dvd_prime_iff_eq hp (hSp q hq)).1 hpq
          rw [this]; exact hq
        have hpS' := Finset.mem_filter.1 hpS
        rw [Finset.mem_Ico] at hpS'
        obtain ⟨⟨hNp, hpN'⟩, -⟩ := hpS'
        have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.1 hn.1).1; omega
        have hsub2 : insert p (n.primeFactors.filter (fun q => N' ≤ q))
            ⊆ n.primeFactors.filter (fun q => N ≤ q) := by
          intro q hq
          rw [Finset.mem_insert] at hq
          rw [Finset.mem_filter]
          rcases hq with rfl | hq
          · exact ⟨Nat.mem_primeFactors.2 ⟨hp, hpn, hn0⟩, hNp⟩
          · rw [Finset.mem_filter] at hq
            exact ⟨hq.1, by omega⟩
        have hnot : p ∉ n.primeFactors.filter (fun q => N' ≤ q) := by
          rw [Finset.mem_filter]; intro h; omega
        have := Finset.card_le_card hsub2
        rw [Finset.card_insert_of_notMem hnot] at this
        have h2 := hn.2
        unfold g at h2 ⊢
        omega
    have hcard := Finset.card_le_card hsub
    have hu := Finset.card_union_le ((Ioc 0 x).filter (fun n => M.Coprime n))
      ((Ioc 0 x).filter (fun n => g N' n < L))
    have h1 := coprime_count M x hM
    have hr : (Nat.totient M : ℝ) / M = ∏ p ∈ S, (1 - 1 / (p:ℝ)) := totient_ratio S hSp
    rw [hr] at h1
    have h2 := hC x
    have hx : (0:ℝ) ≤ x := Nat.cast_nonneg x
    have h3 : (∏ p ∈ S, (1 - 1 / (p:ℝ))) * x ≤ ε / 2 * x := mul_le_mul_of_nonneg_right hprod hx
    have hfin : (((Ioc 0 x).filter (fun n => g N n < L + 1)).card : ℝ)
        ≤ ((Ioc 0 x).filter (fun n => M.Coprime n)).card
          + ((Ioc 0 x).filter (fun n => g N' n < L)).card := by
      exact_mod_cast hcard.trans hu
    linarith

lemma key (x K : ℕ) : x ≤ cnt x + ((Ioc 0 x).filter (fun n => K ≤ (A n).card)).card
    + ((Ioc 0 x).filter (fun n => g 0 n < 2 * K)).card + 1 := by
  have hsub : Icc 2 x ⊆ ((Icc 2 x).filter
      (fun n => (pp n).primeFactors.card < (sqf n).primeFactors.card)
      ∪ (Ioc 0 x).filter (fun n => K ≤ (A n).card))
      ∪ (Ioc 0 x).filter (fun n => g 0 n < 2 * K) := by
    intro n hn
    have hn' : n ∈ Ioc 0 x := by
      rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc]; omega
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases h1 : K ≤ (A n).card
    · exact Or.inl (Or.inr ⟨hn', h1⟩)
    by_cases h2 : g 0 n < 2 * K
    · exact Or.inr ⟨hn', h2⟩
    exact Or.inl (Or.inl ⟨hn, good_of n K (by omega) (by omega)⟩)
  have h := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Nat.card_Icc] at h
  unfold cnt
  omega

lemma lower (x K : ℕ) (η C : ℝ) (hK : (0:ℝ) < K)
    (hc : (((Ioc 0 x).filter (fun n => g 0 n < 2 * K)).card : ℝ) ≤ η * x + C) :
    (x:ℝ) - x / K - (η * x + C) - 1 ≤ cnt x := by
  have hk : (x:ℝ) ≤ cnt x + ((Ioc 0 x).filter (fun n => K ≤ (A n).card)).card
      + ((Ioc 0 x).filter (fun n => g 0 n < 2 * K)).card + 1 := by exact_mod_cast key x K
  have hm := markov x K
  have hm' : (((Ioc 0 x).filter (fun n => K ≤ (A n).card)).card : ℝ) ≤ x / K := by
    rw [le_div_iff₀ hK]; linarith
  linarith

lemma cnt_le (x : ℕ) : cnt x ≤ x := by
  unfold cnt
  have := Finset.card_filter_le (Icc 2 x)
    (fun n => (pp n).primeFactors.card < (sqf n).primeFactors.card)
  rw [Nat.card_Icc] at this
  omega

end OMA.S_mo_497154.Aux

open OMA.S_mo_497154 OMA.S_mo_497154.Aux

theorem OMA.solution : type_of% @OMA.S_mo_497154.main := by
  show Filter.Tendsto (fun x : ℕ => (cnt x : ℝ) / x) Filter.atTop (nhds 1)
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set η := (1 - a) / 4 with hη
    have hηpos : 0 < η := by rw [hη]; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
    have hKpos : (0:ℝ) < K := lt_trans (by positivity) hK
    have hηK : 1 < K * η := by rwa [div_lt_iff₀ hηpos] at hK
    obtain ⟨C, hC⟩ := g_small (2 * K) 0 η hηpos
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((C + 2) / η)
    have hCN : C + 2 < N0 * η := by rwa [div_lt_iff₀ hηpos] at hN0
    filter_upwards [Filter.eventually_ge_atTop (N0 + 1)] with x hx
    have hxpos : (0:ℝ) < x := by
      have : 0 < x := by omega
      exact_mod_cast this
    have hxN : (N0:ℝ) ≤ x := by exact_mod_cast (show N0 ≤ x by omega)
    have hlow := lower x K η C hKpos (hC x)
    have hxK : (x:ℝ) / K ≤ η * x := by
      rw [div_le_iff₀ hKpos]; nlinarith
    have hCx : C + 2 < η * x := by nlinarith
    rw [lt_div_iff₀ hxpos]
    have : a = 1 - 4 * η := by rw [hη]; ring
    rw [this]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hxpos : (0:ℝ) < x := by
      have : 0 < x := by omega
      exact_mod_cast this
    have h : (cnt x : ℝ) ≤ x := by exact_mod_cast cnt_le x
    have h1 : (cnt x : ℝ) / x ≤ 1 := by rw [div_le_one hxpos]; exact h
    linarith
