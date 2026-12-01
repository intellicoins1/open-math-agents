import OMAStatements.S_oeis_a399375

/-! A finite prime-index test for A399375.
The prior positive-orbit, square and prime-case proofs are by saphitv, board notes
733245 and 733254 through 733270. The new arguments turn an arbitrary binary word
into a short, explicit window of prime-index products. They subsequently eliminate
cases by factor-size bounds, bit congruences, and certified prime-product brackets. -/
-- uses note #733254
-- uses note #733256
-- uses note #733266
-- uses note #733269
-- uses note #733270

-- Prior helper library by saphitv, board notes #733254–733270.

namespace PrimeShiftWork

open OMA.S_oeis_a399375

private lemma nextPrime_is_prime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

lemma shift_positive (n : ℕ) : 0 < A003961 n := by
  apply Nat.pos_of_ne_zero
  apply List.prod_ne_zero
  intro hz
  obtain ⟨p, _, hp⟩ := List.mem_map.mp hz
  exact (nextPrime_is_prime p).ne_zero hp

lemma shift_length (n : ℕ) :
    (A003961 n).primeFactorsList.length = n.primeFactorsList.length := by
  have h : (n.primeFactorsList.map nextPrime).Perm (A003961 n).primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact nextPrime_is_prime p
  simpa using h.length_eq.symm

lemma shift_prime_iff (n : ℕ) : (A003961 n).Prime ↔ n.Prime := by
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime,
    ← ArithmeticFunction.cardFactors_eq_one_iff_prime, ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_apply, shift_length]

lemma tree_factor_count (k : ℕ) (hk : 0 < k) :
    (A163511 k).primeFactorsList.length = k.bits.count false + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · subst k
      rw [A163511]
      norm_num [Nat.primeFactorsList_prime Nat.prime_two]
    have hn : ¬ k ≤ 1 := by omega
    have hd : 0 < k / 2 := by omega
    have hhalf := ih (k / 2) (by omega) hd
    have hne : A163511 (k / 2) ≠ 0 := by
      intro hzero
      simp [hzero] at hhalf
    rw [A163511, if_neg hn]
    split
    next heven =>
      have hbits : k.bits = false :: (k / 2).bits := by
        conv_lhs => rw [show k = 2 * (k / 2) by omega]
        exact Nat.bit0_bits _ hd.ne'
      rw [(Nat.perm_primeFactorsList_mul (by decide : 2 ≠ 0) hne).length_eq,
        List.length_append, Nat.primeFactorsList_prime Nat.prime_two, hhalf, hbits]
      simp [Nat.add_comm]
    next hodd =>
      have hbits : k.bits = true :: (k / 2).bits := by
        conv_lhs => rw [show k = 2 * (k / 2) + 1 by omega]
        exact Nat.bit1_bits _
      simp [shift_length, hhalf, hbits]

private lemma tree_shift_ge {n : ℕ} (hn : 0 < n) : n ≤ A003961 n := by
  have h := List.prod_map_le_prod_map₀ (s := n.primeFactorsList) id nextPrime
    (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_of_lt (Nat.find_spec
      (Nat.exists_infinite_primes (p + 1))).1)
  simpa [A003961, Nat.prod_primeFactorsList hn.ne'] using h

lemma tree_two_le {k : ℕ} (hk : 0 < k) : 2 ≤ A163511 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [A163511]
    split
    · omega
    · have ht := ih (k / 2) (by omega) (by omega)
      split
      · omega
      · exact ht.trans (tree_shift_ge (by omega))

lemma tree_pos (k : ℕ) : 0 < A163511 k := by
  cases k with
  | zero => simp [A163511]
  | succ k => exact lt_of_lt_of_le (by decide : 0 < 2) (tree_two_le (Nat.succ_pos k))

lemma tree_prime_iff (hshift : ∀ n, (A003961 n).Prime ↔ n.Prime)
    {k : ℕ} (hk : 0 < k) : (A163511 k).Prime ↔ ∃ p : ℕ, mersenne p = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k ≤ 1
    · have heq : k = 1 := by omega
      subst k
      constructor
      · exact fun _ => ⟨1, rfl⟩
      · exact fun _ => by simpa [A163511] using Nat.prime_two
    have hhalf : 0 < k / 2 := by omega
    rw [A163511, if_neg hsmall]
    by_cases heven : k % 2 = 0
    · rw [if_pos heven]
      have ht := tree_two_le hhalf
      constructor
      · intro hprime
        rcases Nat.prime_mul_iff.mp hprime with h | h <;> omega
      · rintro ⟨p, rfl⟩
        have hopen := mersenne_odd.mpr ((mersenne_pos.mp hk).ne')
        obtain ⟨t, htodd⟩ := hopen
        omega
    · rw [if_neg heven, hshift, ih (k / 2) (by omega) hhalf]
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p + 1, by rw [mersenne_succ, hp]; omega⟩
      · rintro ⟨p, hp⟩
        cases p with
        | zero => simp at hp; omega
        | succ p =>
          rw [mersenne_succ] at hp
          exact ⟨p, by omega⟩

lemma shift_prime {p : ℕ} (hp : p.Prime) : A003961 p = nextPrime p := by
  simp [A003961, Nat.primeFactorsList_prime hp]

lemma nextPrime_nth (i : ℕ) :
    nextPrime (Nat.nth Nat.Prime i) = Nat.nth Nat.Prime (i + 1) := by
  let p := Nat.nth Nat.Prime i
  have hnext : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have hlt : p < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  apply le_antisymm
  · exact Nat.find_min' (Nat.exists_infinite_primes (p + 1))
      ⟨hlt, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  · by_contra! h
    exact (Nat.not_succ_le_self p) (hnext.1.trans (Nat.le_nth_of_lt_nth_succ h hnext.2))

lemma iterate_two (i : ℕ) : A003961^[i] 2 = Nat.nth Nat.Prime i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shift_prime
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i), nextPrime_nth]

lemma orbit_two_iff {n : ℕ} : (∃ i : ℕ, A003961^[i] 2 = n) ↔ n.Prime := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [iterate_two]
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  · intro hp
    exact ⟨Nat.count Nat.Prime n, (iterate_two _).trans (Nat.nth_count hp)⟩

lemma iterate_one (i : ℕ) : A003961^[i] 1 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Function.iterate_succ_apply', ih, A003961]

lemma normal_mem {n : ℕ} (hn : 0 < n) :
    0 < A348717 n ∧ ∃ i : ℕ, A003961^[i] (A348717 n) = n :=
  Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n}) ⟨n, hn, 0, rfl⟩

lemma normal_two_iff {n : ℕ} (hn : 0 < n) : A348717 n = 2 ↔ n.Prime := by
  constructor
  · intro h
    exact orbit_two_iff.mp (h ▸ (normal_mem hn).2)
  · intro hp
    have hle : A348717 n ≤ 2 :=
      Nat.sInf_le (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n})
        ⟨by decide, orbit_two_iff.mpr hp⟩
    obtain ⟨hpos, i, hi⟩ := normal_mem hn
    have hne : A348717 n ≠ 1 := by
      intro h
      rw [h, iterate_one] at hi
      exact hp.ne_one hi.symm
    omega


private lemma onFactors_mul (f : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (fun (f : ℕ → ℕ) (n : ℕ) => (n.primeFactorsList.map f).prod) f (a * b) = (fun (f : ℕ → ℕ) (n : ℕ) => (n.primeFactorsList.map f).prod) f a * (fun (f : ℕ → ℕ) (n : ℕ) => (n.primeFactorsList.map f).prod) f b := by
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map f).prod_eq

private lemma lower_shift {n : ℕ} (hn : 0 < n) : (fun (f : ℕ → ℕ) (n : ℕ) => (n.primeFactorsList.map f).prod) (fun q : ℕ => Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)) (A003961 n) = n := by
  have hinv (p : ℕ) (hp : p.Prime) : (fun q : ℕ => Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)) (nextPrime p) = p := by
    obtain ⟨i, rfl⟩ : ∃ i, Nat.nth Nat.Prime i = p := ⟨_, Nat.nth_count hp⟩
    simp [nextPrime_nth, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have hperm : (n.primeFactorsList.map nextPrime).Perm (A003961 n).primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact nextPrime_is_prime p
  have hmap : (n.primeFactorsList.map nextPrime).map (fun q : ℕ => Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)) = n.primeFactorsList := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id n.primeFactorsList]
    apply List.map_congr_left
    intro a ha
    exact hinv a (Nat.prime_of_mem_primeFactorsList ha)
  change ((A003961 n).primeFactorsList.map (fun q : ℕ => Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1))).prod = n
  rw [← (hperm.map (fun q : ℕ => Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1))).prod_eq, hmap, Nat.prod_primeFactorsList hn.ne']

lemma shift_square_iff {n : ℕ} (hn : 0 < n) : IsSquare (A003961 n) ↔ IsSquare n := by
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      have := shift_positive n
      rintro rfl
      simp_all
    exact ⟨(fun (f : ℕ → ℕ) (n : ℕ) => (n.primeFactorsList.map f).prod) (fun q : ℕ => Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)) y, by conv_lhs => rw [← lower_shift hn, hy, onFactors_mul (fun q : ℕ => Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)) hy0 hy0]⟩
  · rintro ⟨x, rfl⟩
    have hx : x ≠ 0 := by rintro rfl; simp at hn
    exact ⟨A003961 x, onFactors_mul nextPrime hx hx⟩

lemma shift_odd (n : ℕ) : Odd (A003961 n) := by
  have aux (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) : Odd ((l.map nextPrime).prod) := by
    induction l with
    | nil => simp
    | cons p t ih =>
      have hp := (hl p (by simp)).two_le
      have hq := (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1
      change p + 1 ≤ nextPrime p at hq
      exact ((nextPrime_is_prime p).odd_of_ne_two (by omega)).mul
        (ih (fun q h => hl q (by simp [h])))
  exact aux _ (fun _ h => Nat.prime_of_mem_primeFactorsList h)

private lemma four_square_cancel {a : ℕ} (h : IsSquare (4*a)) : IsSquare a := by
  obtain ⟨r, hr⟩ := h
  rcases Nat.even_or_odd r with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by nlinarith [hr, hv]⟩
  · rw [hv] at hr
    ring_nf at hr
    omega

private lemma twice_odd_nonsquare {a : ℕ} (h : Odd a) : ¬ IsSquare (2*a) := by
  obtain ⟨z, rfl⟩ := h
  rintro ⟨r, hr⟩
  rcases Nat.even_or_odd r with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> ring_nf at hr <;> omega

private lemma tree_even (k : ℕ) (hk : 0 < k) : A163511 (2*k) = 2*A163511 k := by
  rw [A163511, if_neg (by omega), if_pos (by omega), show 2*k/2 = k by omega]

private lemma tree_odd (k : ℕ) (hk : 0 < k) : A163511 (2*k+1) = A003961 (A163511 k) := by
  rw [A163511, if_neg (by omega), if_neg (by omega), show (2*k+1)/2 = k by omega]

lemma tree_square_mod {k : ℕ} (hk : 0 < k) (hs : IsSquare (A163511 k)) : k % 3 = 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · subst k
      exact False.elim (twice_odd_nonsquare (a := 1) (by decide) (by simpa [A163511] using hs))
    by_cases h2 : k = 2
    · omega
    by_cases ho : k % 2 = 1
    · have h : k = 2*(k/2)+1 := by omega
      conv at hs => arg 1; rw [h, tree_odd _ (by omega)]
      have := ih (k/2) (by omega) (by omega) ((shift_square_iff (tree_pos _)).mp hs)
      omega
    have he : k = 2*(k/2) := by omega
    conv at hs => arg 1; rw [he, tree_even _ (by omega)]
    by_cases hh : k/2 % 2 = 1
    · have h : k/2 = 2*(k/4)+1 := by omega
      rw [h, tree_odd _ (by omega)] at hs
      exact False.elim (twice_odd_nonsquare (shift_odd _) hs)
    · have h : k/2 = 2*(k/4) := by omega
      rw [h, tree_even _ (by omega), ← Nat.mul_assoc] at hs
      have := ih (k/4) (by omega) (by omega) (four_square_cancel hs)
      omega

lemma comparable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : A348717 a = A348717 b) :
    (∃ i, A003961^[i] a = b) ∨ ∃ i, A003961^[i] b = a := by
  obtain ⟨i, hi⟩ := (normal_mem ha).2
  obtain ⟨j, hj⟩ := (normal_mem hb).2
  rw [he] at hi
  rcases le_total i j with hij | hji
  · exact Or.inl ⟨j-i, by rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hj]⟩
  · exact Or.inr ⟨i-j, by rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hji, hi]⟩

lemma same_invariants {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : A348717 a = A348717 b) :
    (IsSquare a ↔ IsSquare b) ∧ a.primeFactorsList.length = b.primeFactorsList.length := by
  have iter (x : ℕ) (hx : 0 < x) (i : ℕ) :
      0 < A003961^[i] x ∧ (IsSquare (A003961^[i] x) ↔ IsSquare x) ∧
      (A003961^[i] x).primeFactorsList.length = x.primeFactorsList.length := by
    induction i with
    | zero => exact ⟨hx, Iff.rfl, rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨shift_positive _, (shift_square_iff ih.1).trans ih.2.1,
        (shift_length _).trans ih.2.2⟩
  rcases comparable ha hb he with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨(iter a ha i).2.1.symm, (iter a ha i).2.2.symm⟩
  · exact (iter b hb i).2

lemma nonsquare_of_normal {k : ℕ} (hk : 0 < k) (he : A348717 (A163511 k) = A348717 k) :
    ¬ IsSquare k := by
  intro hs
  have hm := tree_square_mod hk ((same_invariants (tree_pos _) hk he).1.mpr hs)
  obtain ⟨v, rfl⟩ := hs
  rw [Nat.mul_mod] at hm
  have hv := Nat.mod_lt v (by decide : 0 < 3)
  interval_cases (v % 3) <;> omega

private lemma iterate_pos {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < A003961^[j] n := by
  induction j with
  | zero => exact hn
  | succ j _ => rw [Function.iterate_succ_apply']; exact shift_positive _

lemma normal_shift {n : ℕ} (hn : 0 < n) : A348717 (A003961 n) = A348717 n := by
  obtain ⟨ha, i, hi⟩ := normal_mem hn
  obtain ⟨hb, j, hj⟩ := normal_mem (shift_positive n)
  apply le_antisymm
  · apply Nat.sInf_le (s := {a : ℕ | 0 < a ∧ ∃ i, A003961^[i] a = A003961 n})
    exact ⟨ha, i+1, by rw [Function.iterate_succ_apply', hi]⟩
  · cases j with
    | zero =>
      have hl := Nat.sInf_le (s := {a : ℕ | 0 < a ∧ ∃ i, A003961^[i] a = n}) ⟨hn, 0, rfl⟩
      change A348717 (A003961 n) = A003961 n at hj
      exact (hl.trans (tree_shift_ge hn)).trans_eq hj.symm
    | succ j =>
      rw [Function.iterate_succ_apply'] at hj
      have hh := congrArg ((fun (f : ℕ → ℕ) (n : ℕ) => (n.primeFactorsList.map f).prod) (fun q : ℕ => Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1))) hj
      rw [lower_shift (iterate_pos hb j), lower_shift hn] at hh
      exact Nat.sInf_le (s := {a : ℕ | 0 < a ∧ ∃ i, A003961^[i] a = n}) ⟨hb, j, hh⟩

lemma comparable_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    A348717 a = A348717 b ↔ ((∃ i, A003961^[i] a = b) ∨ ∃ i, A003961^[i] b = a) := by
  refine ⟨comparable ha hb, ?_⟩
  have hi (x : ℕ) (hx : 0 < x) (i : ℕ) : A348717 (A003961^[i] x) = A348717 x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', normal_shift (iterate_pos hx i), ih]
  rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact (hi a ha i).symm
  · exact hi b hb i

end PrimeShiftWork

/-!
The positive-orbit lemmas from T82Prior were developed by @saphitv
and posted in the A399375 board notes #733254–#733270.
-/

namespace OMA.T82Rank

open OMA.S_oeis_a399375 PrimeShiftWork

private lemma prime_nth (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma prime_nth_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma shift_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    A003961 (x*y) = A003961 x * A003961 y := by
  have hh := ((Nat.perm_primeFactorsList_mul hx hy).map nextPrime).prod_eq
  simpa [A003961] using hh

lemma iterate_prime_pair (i j s : ℕ) :
    A003961^[s] (Nat.nth Nat.Prime i * Nat.nth Nat.Prime j) =
      Nat.nth Nat.Prime (i+s) * Nat.nth Nat.Prime (j+s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, shift_mul (prime_nth _).ne_zero
      (prime_nth _).ne_zero, shift_prime (prime_nth _), shift_prime (prime_nth _),
      nextPrime_nth, nextPrime_nth, ← Nat.add_assoc, ← Nat.add_assoc]

lemma normal_iterate (n : ℕ) (hn : 0 < n) (s : ℕ) :
    A348717 (A003961^[s] n) = A348717 n :=
  (comparable_iff (by
    cases s with
    | zero => exact hn
    | succ s => rw [Function.iterate_succ_apply']; exact shift_positive _) hn).mpr
      (Or.inr ⟨s, rfl⟩)

lemma normal_of_even {n : ℕ} (hn : 0 < n) (he : Even n) : A348717 n = n := by
  obtain ⟨_, s, hs⟩ := normal_mem hn
  cases s with
  | zero => exact hs
  | succ s =>
    rw [Function.iterate_succ_apply'] at hs
    exact False.elim ((Nat.not_even_iff_odd.mpr (hs ▸ shift_odd _)) he)

lemma normal_prime_pair (i j : ℕ) (h : i ≤ j) :
    A348717 (Nat.nth Nat.Prime i * Nat.nth Nat.Prime j) =
      2 * Nat.nth Nat.Prime (j-i) := by
  have he : Even (2 * Nat.nth Nat.Prime (j-i)) :=
    ⟨Nat.nth Nat.Prime (j-i), two_mul _⟩
  have hp := Nat.mul_pos (by decide : 0 < 2) (prime_nth (j-i)).pos
  have hn := normal_iterate _ hp i
  rw [← Nat.nth_prime_zero_eq_two, iterate_prime_pair, Nat.zero_add, Nat.sub_add_cancel h] at hn
  rw [hn, Nat.nth_prime_zero_eq_two, normal_of_even hp he]

private lemma tree_bit_zero (n : ℕ) (hn : 0 < n) :
    A163511 (2*n) = 2*A163511 n := by
  rw [A163511, if_neg (by omega), if_pos (by omega)]
  rw [show 2*n/2 = n by omega]

private lemma tree_bit_one (n : ℕ) (hn : 0 < n) :
    A163511 (2*n+1) = A003961 (A163511 n) := by
  rw [A163511, if_neg (by omega), if_neg (by omega)]
  rw [show (2*n+1)/2 = n by omega]

lemma tree_append_ones (k a : ℕ) (hk : 0 < k) :
    A163511 ((k+1)*2^a-1) = A003961^[a] (A163511 k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hp : 0 < (k+1)*2^a := by positivity
    have htwo : 2 ≤ (k+1)*2^a := by
      calc
        2 ≤ k+1 := by omega
        _ ≤ (k+1)*2^a := Nat.le_mul_of_pos_right _ (by positivity)
    have hs : (k+1)*2^(a+1)-1 = 2*((k+1)*2^a-1)+1 := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      omega
    rw [hs, tree_bit_one _ (by omega), ih, Function.iterate_succ_apply']

lemma tree_all_ones (d : ℕ) :
    A163511 (2^(d+1)-1) = Nat.nth Nat.Prime d := by
  have h := tree_append_ones 1 d (by decide)
  rw [show A163511 1 = 2 by rw [A163511]; rfl] at h
  change A163511 (2*2^d-1) = A003961^[d] 2 at h
  rwa [← pow_succ', iterate_two] at h

lemma normal_one_zero (d a : ℕ) :
    A348717 (A163511 ((2^(d+2)-1)*2^a-1)) = 2*Nat.nth Nat.Prime d := by
  have hpow : 2 ≤ 2^(d+1) := by
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hs : 2*(2^(d+1)-1)+1 = 2^(d+2)-1 := by
    rw [show d+2 = (d+1)+1 by omega, pow_succ']
    omega
  have h := tree_append_ones (2*(2^(d+1)-1)) a (by omega)
  rw [hs, tree_bit_zero _ (by omega), tree_all_ones] at h
  rw [h, normal_iterate _ (Nat.mul_pos (by decide) (prime_nth _).pos),
    normal_of_even (Nat.mul_pos (by decide) (prime_nth _).pos)
      ⟨_, two_mul _⟩]

/-- A word with d+1 leading ones, one zero and a trailing ones has the
normalized equality for a semiprime exactly when its prime ranks differ by d. -/
lemma one_zero_semiprime_iff {d a p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hk : (2^(d+2)-1)*2^a-1 = p*q) :
    A348717 (A163511 ((2^(d+2)-1)*2^a-1)) =
      A348717 ((2^(d+2)-1)*2^a-1) ↔
    Nat.count Nat.Prime q = Nat.count Nat.Prime p+d := by
  rw [normal_one_zero, hk, ← Nat.nth_count hp, ← Nat.nth_count hq,
    normal_prime_pair _ _ (Nat.count_monotone _ hpq)]
  have hc := Nat.count_monotone Nat.Prime hpq
  have ep := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (Nat.count Nat.Prime p)
  have eq := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (Nat.count Nat.Prime q)
  rw [ep, eq]
  constructor
  · intro h
    have hn := prime_nth_strict.injective (show Nat.nth Nat.Prime d =
      Nat.nth Nat.Prime (Nat.count Nat.Prime q - Nat.count Nat.Prime p) by omega)
    omega
  · intro h
    congr 2
    omega

end OMA.T82Rank

namespace OMA.T82Rank

open OMA.S_oeis_a399375 PrimeShiftWork

private lemma nth_is_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma nth_inj : Function.Injective (Nat.nth Nat.Prime) :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

private lemma prod_nth_pos (xs : List ℕ) :
    0 < (xs.map (Nat.nth Nat.Prime)).prod := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos (nth_is_prime x).pos ih

lemma iterate_prime_list (xs : List ℕ) (j : ℕ) :
    A003961^[j] (xs.map (Nat.nth Nat.Prime)).prod =
      (xs.map (fun i => Nat.nth Nat.Prime (i+j))).prod := by
  have hs (ys : List ℕ) :
      A003961 (ys.map (Nat.nth Nat.Prime)).prod =
        (ys.map (fun i => Nat.nth Nat.Prime (i+1))).prod := by
    induction ys with
    | nil => simp [A003961]
    | cons h ys ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [shift_mul (nth_is_prime h).ne_zero (prod_nth_pos ys).ne',
        shift_prime (nth_is_prime h), nextPrime_nth, ih]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    have step := hs (xs.map (·+j))
    simpa only [List.map_map, Function.comp_def, Nat.add_assoc] using step

lemma normal_prime_list (m : ℕ) (xs : List ℕ) (h : ∀ i ∈ xs, m ≤ i) :
    A348717 (((m::xs).map (Nat.nth Nat.Prime)).prod) =
      2 * (xs.map (fun i => Nat.nth Nat.Prime (i-m))).prod := by
  let t := 2 * (xs.map (fun i => Nat.nth Nat.Prime (i-m))).prod
  have ht : 0 < t :=
    Nat.mul_pos (by decide) (by simpa only [List.map_map, Function.comp_def] using
      (prod_nth_pos (xs.map (·-m))))
  have hn := normal_iterate t ht m
  have he : A003961^[m] t = ((m::xs).map (Nat.nth Nat.Prime)).prod := by
    dsimp only [t]
    rw [← Nat.nth_prime_zero_eq_two]
    have hstep := iterate_prime_list (0::xs.map (·-m)) m
    simp only [List.map_cons, List.prod_cons, Nat.zero_add, List.map_map, Function.comp_def] at hstep
    rw [hstep]
    simp only [List.map_cons, List.prod_cons]
    congr 2
    exact List.map_congr_left (fun i hi => by rw [Nat.sub_add_cancel (h i hi)])
  rw [he, normal_of_even ht ⟨_, two_mul _⟩] at hn
  exact hn

lemma tree_append_zero_ones (k a : ℕ) (hk : 0 < k) :
    A163511 ((2*k+1)*2^a-1) = A003961^[a] (2*A163511 k) := by
  rw [tree_append_ones _ _ (by omega)]
  have hb : A163511 (2*k) = 2*A163511 k := by
    rw [A163511, if_neg (by omega), if_pos (by omega), show 2*k/2 = k by omega]
  rw [hb]

private lemma one_zero_pos (d b : ℕ) : 0 < (2^(d+2)-1)*2^b-1 := by
  have hL : 4 ≤ 2^(d+2) := by
    change 2^2 ≤ 2^(d+2)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hb : 0 < 2^b := by positivity
  have h := Nat.le_mul_of_pos_right (2^(d+2)-1) hb
  omega

lemma tree_one_zero (d b : ℕ) :
    A163511 ((2^(d+2)-1)*2^b-1) =
      Nat.nth Nat.Prime b * Nat.nth Nat.Prime (b+d) := by
  have hpow : 2 ≤ 2^(d+1) := by
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hs : 2*(2^(d+1)-1)+1 = 2^(d+2)-1 := by
    rw [show d+2=(d+1)+1 by omega, pow_succ']
    omega
  rw [← hs, tree_append_zero_ones _ _ (by omega), tree_all_ones, ← Nat.nth_prime_zero_eq_two,
    iterate_prime_pair, Nat.zero_add, Nat.add_comm d b]

/-- The last zero inserts a factor two; the final run shifts every factor
equally and therefore disappears under normalization. -/
lemma normal_two_zeros (d b a : ℕ) :
    A348717 (A163511 ((2*((2^(d+2)-1)*2^b-1)+1)*2^a-1)) =
      2 * (Nat.nth Nat.Prime b * Nat.nth Nat.Prime (b+d)) := by
  rw [tree_append_zero_ones _ _ (one_zero_pos _ _), tree_one_zero,
    normal_iterate _ (by
      exact Nat.mul_pos (by decide) (Nat.mul_pos (nth_is_prime _).pos (nth_is_prime _).pos)),
    normal_of_even (by
      exact Nat.mul_pos (by decide) (Nat.mul_pos (nth_is_prime _).pos (nth_is_prime _).pos))
      ⟨_, two_mul _⟩]

private lemma equal_prime_pair_gaps {i j v w : ℕ} (hij : i ≤ j) (hvw : v ≤ w) :
    Nat.nth Nat.Prime i * Nat.nth Nat.Prime j =
      Nat.nth Nat.Prime v * Nat.nth Nat.Prime w ↔ i = v ∧ j = w := by
  constructor
  · intro h
    have uniq (x y : ℕ) :
        [Nat.nth Nat.Prime x, Nat.nth Nat.Prime y].Perm
          (Nat.nth Nat.Prime x * Nat.nth Nat.Prime y).primeFactorsList := by
      apply Nat.primeFactorsList_unique (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro n (rfl|rfl) <;> exact nth_is_prime _
    have perm := (uniq i j).trans (h ▸ (uniq v w).symm)
    have hp : ([i,j] : List ℕ).Perm [v,w] :=
      (List.map_perm_map_iff nth_inj).mp perm
    have hm := hp.mem_iff (a := i)
    simp at hm
    have hn := hp.mem_iff (a := v)
    simp at hn
    have e : i = v := by omega
    subst v
    have hs := hp.sum_eq
    simp at hs
    exact ⟨rfl,hs⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The high-to-low run lengths are d+1, b, and a. Repeated
prime factors and adjacent zeros are allowed. -/
lemma two_zero_prime_triple_iff {d b a p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q) (hqr : q ≤ r)
    (hk : (2*((2^(d+2)-1)*2^b-1)+1)*2^a-1 = p*(q*r)) :
    A348717 (A163511 ((2*((2^(d+2)-1)*2^b-1)+1)*2^a-1)) =
      A348717 ((2*((2^(d+2)-1)*2^b-1)+1)*2^a-1) ↔
    Nat.count Nat.Prime q = Nat.count Nat.Prime p+b ∧
    Nat.count Nat.Prime r = Nat.count Nat.Prime p+b+d := by
  let i := Nat.count Nat.Prime p
  let j := Nat.count Nat.Prime q
  let k := Nat.count Nat.Prime r
  have hij : i ≤ j := Nat.count_monotone _ hpq
  have hjk : j ≤ k := Nat.count_monotone _ hqr
  have hn := normal_prime_list i [j,k] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl|rfl)
    · exact hij
    · exact hij.trans hjk)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn
  have hi' : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hj' : Nat.nth Nat.Prime j = q := Nat.nth_count hq
  have hk' : Nat.nth Nat.Prime k = r := Nat.nth_count hr
  rw [normal_two_zeros, hk, ← hi', ← hj', ← hk', hn]
  simp only [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  rw [Nat.mul_left_cancel_iff (by decide : 0 < 2),
    equal_prime_pair_gaps (Nat.le_add_right _ _) (Nat.sub_le_sub_right hjk _)]
  omega

end OMA.T82Rank

namespace OMA.T82Rank

open OMA.S_oeis_a399375 PrimeShiftWork

private lemma nth_prime_positive (i : ℕ) : 0 < Nat.nth Nat.Prime i :=
  (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos

/-- Direct search criterion for words with one zero. There is no factorization
premise: the orbit of the even normalization enumerates the whole candidate list. -/
lemma one_zero_exists_iff (d a : ℕ) :
    A348717 (A163511 ((2^(d+2)-1)*2^a-1)) =
      A348717 ((2^(d+2)-1)*2^a-1) ↔
    ∃ i, (2^(d+2)-1)*2^a-1 =
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+d) := by
  let n := (2^(d+2)-1)*2^a-1
  have hp : 4 ≤ 2^(d+2) := by
    change 2^2 ≤ 2^(d+2)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hn : 0 < n := by
    have h := Nat.le_mul_of_pos_right (2^(d+2)-1) (show 0 < 2^a by positivity)
    dsimp [n]
    omega
  rw [normal_one_zero]
  change 2 * Nat.nth Nat.Prime d = A348717 n ↔ _
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (normal_mem hn).2
    rw [← h, ← Nat.nth_prime_zero_eq_two, iterate_prime_pair, Nat.zero_add,
      Nat.add_comm d i] at hi
    exact ⟨i,hi.symm⟩
  · rintro ⟨i,hi⟩
    change n = _ at hi
    rw [hi, normal_prime_pair _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Direct search criterion for words with two zeros. For high-to-low runs
d+1, b, a, the rank offsets are 0, b, b+d, allowing repetitions. -/
lemma two_zero_exists_iff (d b a : ℕ) :
    A348717 (A163511 ((2*((2^(d+2)-1)*2^b-1)+1)*2^a-1)) =
      A348717 ((2*((2^(d+2)-1)*2^b-1)+1)*2^a-1) ↔
    ∃ i, (2*((2^(d+2)-1)*2^b-1)+1)*2^a-1 =
      Nat.nth Nat.Prime i * (Nat.nth Nat.Prime (i+b) * Nat.nth Nat.Prime (i+b+d)) := by
  let m := (2^(d+2)-1)*2^b-1
  let n := (2*m+1)*2^a-1
  have hp : 4 ≤ 2^(d+2) := by
    change 2^2 ≤ 2^(d+2)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hm : 0 < m := by
    have h := Nat.le_mul_of_pos_right (2^(d+2)-1) (show 0 < 2^b by positivity)
    dsimp [m]
    omega
  have hn : 0 < n := by
    have h := Nat.le_mul_of_pos_right (2*m+1) (show 0 < 2^a by positivity)
    dsimp only [n]
    omega
  let s := 2 * (Nat.nth Nat.Prime b * Nat.nth Nat.Prime (b+d))
  have hs : 0 < s := Nat.mul_pos (by decide)
    (Nat.mul_pos (nth_prime_positive _) (nth_prime_positive _))
  have sh (i : ℕ) : A003961^[i] s =
      Nat.nth Nat.Prime i * (Nat.nth Nat.Prime (i+b) * Nat.nth Nat.Prime (i+b+d)) := by
    dsimp only [s]
    rw [← Nat.nth_prime_zero_eq_two]
    have hh := iterate_prime_list [0,b,b+d] i
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
  rw [normal_two_zeros]
  change s = A348717 n ↔ _
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (normal_mem hn).2
    rw [← h, sh] at hi
    exact ⟨i,hi.symm⟩
  · rintro ⟨i,hi⟩
    change n = _ at hi
    rw [hi, ← sh, normal_iterate s hs i, normal_of_even hs ⟨_,two_mul _⟩]

lemma strictMono_triple_rank (b d : ℕ) : StrictMono (fun i =>
    Nat.nth Nat.Prime i * (Nat.nth Nat.Prime (i+b) * Nat.nth Nat.Prime (i+b+d))) := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  intro i j hij
  exact Nat.mul_lt_mul_of_lt_of_lt (mono hij)
    (Nat.mul_lt_mul_of_lt_of_lt (mono (by omega)) (mono (by omega)))

end OMA.T82Rank

namespace OMA.T82Rank

private lemma prime_rank_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma positive_rank_product (offsets : List ℕ) (i : ℕ) :
    0 < (offsets.map (fun j => Nat.nth Nat.Prime (j+i))).prod := by
  induction offsets with
  | nil => simp
  | cons a offsets ih =>
    exact Nat.mul_pos
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (a+i)).pos ih

lemma mono_rank_product (offsets : List ℕ) :
    Monotone (fun i => (offsets.map (fun j => Nat.nth Nat.Prime (j+i))).prod) := by
  intro x y hxy
  induction offsets with
  | nil => rfl
  | cons a offsets ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (prime_rank_mono.monotone (Nat.add_le_add_left hxy _)) ih

lemma strictMono_rank_product {offsets : List ℕ} (h : offsets ≠ []) :
    StrictMono (fun i => (offsets.map (fun j => Nat.nth Nat.Prime (j+i))).prod) := by
  match offsets with
  | [] => exact False.elim (h rfl)
  | a::tail =>
    intro x y hxy
    simp only [List.map_cons, List.prod_cons]
    exact (Nat.mul_lt_mul_of_pos_right
      (prime_rank_mono (Nat.add_lt_add_left hxy _)) (positive_rank_product tail x)).trans_le
      (Nat.mul_le_mul_left _ (mono_rank_product tail hxy.le))

/-- Two adjacent ordinal products suffice to certify there is no solution. -/
lemma rank_product_no_match_between (offsets : List ℕ) (i n : ℕ)
    (hlo : (offsets.map (fun j => Nat.nth Nat.Prime (j+i))).prod < n)
    (hhi : n < (offsets.map (fun j => Nat.nth Nat.Prime (j+(i+1)))).prod) :
    ¬ ∃ i, n = (offsets.map (fun j => Nat.nth Nat.Prime (j+i))).prod := by
  rintro ⟨k,rfl⟩
  have hm := mono_rank_product offsets
  by_cases hk : k ≤ i
  · exact hlo.not_ge (hm hk)
  · exact hhi.not_ge (hm (show i+1 ≤ k by omega))

lemma rank_product_no_match_below (offsets : List ℕ) (n : ℕ)
    (h : n < (offsets.map (Nat.nth Nat.Prime)).prod) :
    ¬ ∃ i, n = (offsets.map (fun j => Nat.nth Nat.Prime (j+i))).prod := by
  rintro ⟨i,rfl⟩
  have hm := mono_rank_product offsets (Nat.zero_le i)
  simp only [Nat.add_zero] at hm
  exact h.not_ge hm

end OMA.T82Rank

namespace OMA.T82Rank

open OMA.S_oeis_a399375

lemma nth_prime_bertrand_iter (i d : ℕ) :
    Nat.nth Nat.Prime (i+d) ≤ Nat.nth Nat.Prime i * 2^d := by
  have hp (j : ℕ) : (Nat.nth Nat.Prime j).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hstep (j : ℕ) : Nat.nth Nat.Prime (j+1) ≤ 2*Nat.nth Nat.Prime j := by
    obtain ⟨q,hq,hlo,hhi⟩ := Nat.bertrand (Nat.nth Nat.Prime j) (hp j).ne_zero
    have hq' : Nat.nth Nat.Prime (j+1) ≤ q := by
      by_contra! hh
      exact hlo.not_ge (Nat.le_nth_of_lt_nth_succ hh hq)
    exact hq'.trans hhi
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact (hstep _).trans (Nat.mul_le_mul_left 2 ih)

/-- Any prime divisor bounds the length of the trailing run in a one-zero
candidate, independently of the size of its leading run. -/
lemma one_zero_tail_bound_of_dvd {d a p q s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hk : (2^(d+2)-1)*2^a-1 = p*q)
    (hs : s.Prime) (hsdvd : s ∣ (2^(d+2)-1)*2^a-1)
    (he : A348717 (A163511 ((2^(d+2)-1)*2^a-1)) =
      A348717 ((2^(d+2)-1)*2^a-1)) :
    3*2^a ≤ s^2+1 := by
  have hrank := (one_zero_semiprime_iff hp hq hpq hk).mp he
  let t := 2^d
  let y := 2^a
  have ht : 0 < t := by dsimp [t]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hq' : q ≤ p*t := by
    have h := nth_prime_bertrand_iter (Nat.count Nat.Prime p) d
    rw [← hrank, Nat.nth_count hq, Nat.nth_count hp] at h
    exact h
  have h2 : 2^(d+2) = 4*t := by rw [pow_add]; dsimp [t]; ring
  have hK : p*q+1 = (4*t-1)*y := by
    rw [h2] at hk
    change (4*t-1)*y-1 = p*q at hk
    have : 0 < (4*t-1)*y := Nat.mul_pos (by omega) hy
    omega
  have hlow : 3*y*t ≤ (p^2+1)*t :=
    calc
      3*y*t = (3*t)*y := by ring
      _ ≤ (4*t-1)*y := Nat.mul_le_mul_right _ (by omega)
      _ = p*q+1 := hK.symm
      _ ≤ p*(p*t)+1 := Nat.add_le_add_right (Nat.mul_le_mul_left p hq') 1
      _ = p^2*t+1 := by ring
      _ ≤ p^2*t+t := Nat.add_le_add_left (by omega) _
      _ = (p^2+1)*t := by ring
  have hps : p ≤ s := by
    rw [hk] at hsdvd
    rcases hs.dvd_mul.mp hsdvd with h|h
    · have h' := (Nat.prime_dvd_prime_iff_eq hs hp).mp h
      omega
    · have h' := (Nat.prime_dvd_prime_iff_eq hs hq).mp h
      omega
  exact (Nat.le_of_mul_le_mul_right hlow ht).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_left hps 2) 1)

private lemma two_pow_even_mod_three (i : ℕ) : 2^(2*i) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

private lemma two_pow_odd_mod_three (i : ℕ) : 2^(2*i+1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_even_mod_three]

/-- If the gap is odd and the trailing run has positive even length,
the required modulus forces the least prime factor to be three. -/
lemma one_zero_excludes_odd_gap_even_tail {d a p q : ℕ}
    (hd : Odd d) (ha : Even a) (ha' : 0 < a)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hk : (2^(d+2)-1)*2^a-1 = p*q) :
    A348717 (A163511 ((2^(d+2)-1)*2^a-1)) ≠ A348717 ((2^(d+2)-1)*2^a-1) := by
  intro he
  have hpow : 4 ≤ 2^a := by
    obtain ⟨j,hj⟩ := ha
    change 2^2 ≤ 2^a
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hmodX : (2^(d+2)-1)%3 = 1 := by
    obtain ⟨j,hj⟩ := hd
    have e : d+2 = 2*(j+1)+1 := by omega
    have h := two_pow_odd_mod_three (j+1)
    rw [← e] at h
    have hp : 0 < 2^(d+2) := by positivity
    omega
  have hmodY : 2^a%3 = 1 := by
    obtain ⟨j,hj⟩ := ha
    rw [show a = 2*j by omega, two_pow_even_mod_three]
  have hX : 0 < 2^(d+2)-1 := by
    have hp : 2^1 ≤ 2^(d+2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hP : 0 < (2^(d+2)-1)*2^a := Nat.mul_pos hX (by positivity)
  have hm : ((2^(d+2)-1)*2^a)%3 = 1 := by
    rw [Nat.mul_mod, hmodX, hmodY]
  have hdiv : 3 ∣ (2^(d+2)-1)*2^a-1 :=
    Nat.dvd_of_mod_eq_zero (by omega)
  have hb := one_zero_tail_bound_of_dvd hp hq hpq hk Nat.prime_three hdiv he
  omega

end OMA.T82Rank

namespace OMA.T82Balance
open Finset Real

private lemma card_primes_le {p : ℕ} (hp : p.Prime) :
    (Nat.primesLE p).card = Nat.count Nat.Prime p + 1 := by
  rw [Nat.primesLE_card_eq_primeCounting]
  change Nat.count Nat.Prime (p+1) = _
  simp [Nat.count_succ, hp]

lemma theta_rank_gap {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hD : Nat.count Nat.Prime q = Nat.count Nat.Prime p + D) :
    Chebyshev.theta q ≤ Chebyshev.theta p + (D : ℝ) * Real.log q := by
  classical
  have hsub := Nat.primesLE_mono hpq
  have hc : (Nat.primesLE q \ Nat.primesLE p).card = D := by
    rw [Finset.card_sdiff_of_subset hsub, card_primes_le hp, card_primes_le hq, hD]
    omega
  have hs := Finset.sum_sdiff hsub (f := fun n : ℕ => Real.log n)
  have hg : (∑ n ∈ Nat.primesLE q \ Nat.primesLE p, Real.log n) ≤ D * Real.log q := by
    calc
      _ ≤ ∑ _n ∈ Nat.primesLE q \ Nat.primesLE p, Real.log q := by
        apply Finset.sum_le_sum
        intro n hn
        have h := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hn).1
        exact Real.log_le_log (by exact_mod_cast h.2.pos) (by exact_mod_cast h.1)
      _ = _ := by simp [hc]
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  linarith

lemma numeric_bound {p q D m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hD : Nat.count Nat.Prime q = Nat.count Nat.Prime p + D)
    (hm : q < 2^m) :
    (q : ℝ) ≤ 2*p + m + (2 * Real.sqrt q + D) * m := by
  have hlow := Chebyshev.theta_ge q
  have hu := Chebyshev.theta_le_log4_mul_x (x:=(p:ℝ)) (by positivity)
  have hgap := theta_rank_gap hp hq hpq hD
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfour : Real.log 4 = 2*Real.log 2 := by
    calc
      Real.log 4 = Real.log ((2:ℝ)^2) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [hfour] at hu
  have hn : (q:ℝ)+1 ≤ (2:ℝ)^m := by exact_mod_cast hm
  have hl : Real.log ((q:ℝ)+1) ≤ (m:ℝ)*Real.log 2 := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hn
  have hl' : Real.log (q:ℝ) ≤ (m:ℝ)*Real.log 2 :=
    (Real.log_le_log (by exact_mod_cast hq.pos) (by linarith : (q:ℝ) ≤ q+1)).trans hl
  have hmul := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2*Real.sqrt q by positivity)
  have hmul' := mul_le_mul_of_nonneg_left hl' (show 0 ≤ (D:ℝ) by positivity)
  apply (mul_le_mul_iff_left₀ h2).mp
  nlinarith only [hlow,hu,hgap,hl,hmul,hmul']

private lemma dyadic_growth (j : ℕ) :
    256*(j+18)^2 ≤ 2^(j+17) := by
  induction j with
  | zero => decide
  | succ j ih =>
    calc
      _ ≤ 2*(256*(j+18)^2) := by ring_nf; omega
      _ ≤ 2*2^(j+17) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [show j+1+17=(j+17)+1 by omega]; exact (pow_succ' 2 (j+17)).symm

lemma large_factors_comparable {p q D : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hD : Nat.count Nat.Prime q = Nat.count Nat.Prime p + D)
    (hlen : D ≤ 4 * (Nat.log 2 q + 1)) (hbig : 2^17 ≤ q) : q < 3*p := by
  let m := Nat.log 2 q + 1
  have hm : q < 2^m := Nat.lt_pow_succ_log_self (by decide) _
  have hlow : 17 ≤ Nat.log 2 q := (Nat.le_log_iff_pow_le (by decide) hq.ne_zero).2 hbig
  have hlen' : D ≤ 4*m := hlen
  have hbd := numeric_bound hp hq hpq hD hm
  have hdy := dyadic_growth (Nat.log 2 q-17)
  have he : Nat.log 2 q-17+17=Nat.log 2 q := by omega
  have he' : Nat.log 2 q-17+18=m := by dsimp [m]; omega
  rw [he,he'] at hdy
  have hsq : 256*m^2 ≤ q := hdy.trans (Nat.pow_log_le_self 2 hq.ne_zero)
  have hr : (256:ℝ)*(m:ℝ)^2 ≤ q := by exact_mod_cast hsq
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ q by positivity)
  have hroot : 16*(m:ℝ) ≤ Real.sqrt q := by nlinarith [Real.sqrt_nonneg (q:ℝ)]
  have hroot' := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (q:ℝ))
  have hD' : (D:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast hlen'
  have hmult := mul_le_mul_of_nonneg_right hD' (show 0 ≤ (m:ℝ) by positivity)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have hmm := mul_le_mul_of_nonneg_right hm1 (show 0 ≤ (m:ℝ) by positivity)
  have hp0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  exact_mod_cast (show (q:ℝ) < 3*p by nlinarith only [hbd,hr,hs,hroot',hmult,hmm,hp0])
open OMA.S_oeis_a399375 in
lemma one_zero_rank_product {a d k : ℕ} (hk : k=(2^(d+2)-1)*2^a-1) (hpos : 0 < k)
    (he : A348717 (A163511 k) = A348717 k) :
    ∃ j : ℕ, k = Nat.nth Nat.Prime j * Nat.nth Nat.Prime (j+d) := by
  obtain ⟨_,j,hj⟩ := PrimeShiftWork.normal_mem hpos
  rw [←he,hk,OMA.T82Rank.normal_one_zero,←Nat.nth_prime_zero_eq_two] at hj
  rw [OMA.T82Rank.iterate_prime_pair] at hj
  exact ⟨j,by simpa [hk,Nat.add_comm] using hj.symm⟩

open OMA.S_oeis_a399375 in
lemma one_zero_large_factors {a d p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hk : (2^(d+2)-1)*2^a-1=p*q)
    (he : A348717 (A163511 ((2^(d+2)-1)*2^a-1))=A348717 ((2^(d+2)-1)*2^a-1))
    (hbig : 2^17 ≤ q) : q < 3*p := by
  have h := (OMA.T82Rank.one_zero_semiprime_iff hp hq hpq hk).mp he
  let m := Nat.log 2 q + 1
  have hq' : q < 2^m := Nat.lt_pow_succ_log_self (by decide) _
  have hpow : 2^d ≤ p*q := by
    rw [← hk,pow_add]
    have t : 0 < (2:ℕ)^d := by positivity
    have v : 1 ≤ (2:ℕ)^a := Nat.succ_le_of_lt (by positivity)
    have w := Nat.mul_le_mul_left ((2:ℕ)^d*2^2-1) v
    simp only [Nat.mul_one] at w
    omega
  have hk' : p*q < 2^(m+m) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (lt_of_le_of_lt hpq hq') hq'
  have hdm : d < m+m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans_lt hk')
  exact large_factors_comparable hp hq hpq h (by change d ≤ 4*m; omega) hbig
end OMA.T82Balance

namespace OMA.T82LunaFactor

open OMA.S_oeis_a399375

lemma prime_count_gap_six {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : q = p + 6) : Nat.count Nat.Prime q ≤ Nat.count Nat.Prime p + 3 := by
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    rw [hpq] at hq
    norm_num at hq
  have hodd : p % 2 = 1 := by
    simpa [Nat.odd_iff] using (hp.odd_of_ne_two hp2)
  have hp2le : 2 ≤ p := hp.two_le
  have hpge : 3 ≤ p := by
    by_contra h
    have : p = 2 := by omega
    exact hp2 this
  rw [hpq, Nat.count_add]
  have hsubset : ∀ j < 6, (p + j).Prime → Even j := by
    intro j hj hjprime
    by_contra hnot
    have hjodd : j % 2 = 1 := by
      have : ¬ Even j := hnot
      have : j % 2 ≠ 0 := by simpa [Nat.even_iff] using this
      omega
    have heven : (p + j) % 2 = 0 := by omega
    have hjpos : 0 < j := by omega
    have hgt : 2 < p + j := by omega
    have he : Even (p + j) := Nat.even_iff.mpr heven
    have heq := hjprime.even_iff.mp he
    omega
  have hcount := Nat.count_mono_left hsubset
  have hevenCount : Nat.count Even 6 = 3 := by decide
  rw [hevenCount] at hcount
  calc
    Nat.count Nat.Prime p + Nat.count (fun j => (p + j).Prime) 6 ≤
        Nat.count Nat.Prime p + 3 := Nat.add_le_add_left hcount _
    _ = Nat.count Nat.Prime p + 3 := rfl

lemma one_zero_factorization {u : ℕ} (hu : 3 ≤ u) :
    2 ^ (2 * u) - 9 = (2 ^ u - 3) * (2 ^ u + 3) := by
  have hx : 3 ≤ 2 ^ u := by
    have hpow : 2 ^ 3 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu
    exact (by decide : 3 ≤ 8).trans (by simpa using hpow)
  have hsub : 2 ^ u - 3 + 3 = 2 ^ u := Nat.sub_add_cancel hx
  have hexp : 2 ^ (2 * u) = (2 ^ u) * (2 ^ u) := by
    rw [show 2 * u = u * 2 by omega, pow_mul, pow_two]
  rw [hexp]
  have hiden : (2 ^ u - 3) * (2 ^ u + 3) + 9 = (2 ^ u) * (2 ^ u) := by
    nlinarith [hsub]
  omega

lemma one_zero_even_length_rank_obstruction {v : ℕ} (hv : 5 ≤ v) :
    ¬ (Nat.Prime (2 ^ v - 3) ∧ Nat.Prime (2 ^ v + 3) ∧
      Nat.count Nat.Prime (2 ^ v + 3) = Nat.count Nat.Prime (2 ^ v - 3) + (2 * v - 5)) := by
  rintro ⟨hp, hq, hrank⟩
  have hpow : 3 ≤ 2 ^ v := by
    have hh : 2 ^ 3 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hh ⊢
    omega
  have hpq : 2 ^ v + 3 = (2 ^ v - 3) + 6 := by omega
  have hgap := prime_count_gap_six hp hq hpq
  omega

end OMA.T82LunaFactor

namespace OMA.T82LunaFactor

open OMA.S_oeis_a399375

lemma one_zero_even_length_value {v : ℕ} (hv : 5 ≤ v) :
    (2 ^ ((2 * v - 5) + 2) - 1) * 2 ^ 3 - 1 = 2 ^ (2 * v) - 9 := by
  have hpow : 2 ^ (2 * v - 3) * 2 ^ 3 = 2 ^ (2 * v) := by
    rw [← pow_add]
    congr 1 <;> omega
  have hpos : 1 ≤ 2 ^ (2 * v - 3) := by
    exact Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hsub : (2 ^ (2 * v - 3) - 1) * 8 = 2 ^ (2 * v) - 8 := by
    rw [show 8 = 2 ^ 3 by norm_num, ← hpow]
    omega
  have hd : (2 * v - 5) + 2 = 2 * v - 3 := by omega
  rw [hd]
  norm_num at hsub ⊢
  omega

lemma no_equal_normalization_one_zero_even_length {v : ℕ} (hv : 5 ≤ v)
    (hp : (2 ^ v - 3).Prime) (hq : (2 ^ v + 3).Prime) :
    A348717 (A163511 (2 ^ (2 * v) - 9)) ≠ A348717 (2 ^ (2 * v) - 9) := by
  have hfactor := one_zero_factorization (by omega : 3 ≤ v)
  have hval := one_zero_even_length_value hv
  have hk : (2 ^ ((2 * v - 5) + 2) - 1) * 2 ^ 3 - 1 =
      (2 ^ v - 3) * (2 ^ v + 3) := by rw [hval, hfactor]
  have hpq : 2 ^ v - 3 ≤ 2 ^ v + 3 := by
    calc
      2 ^ v - 3 ≤ 2 ^ v := Nat.sub_le _ _
      _ ≤ 2 ^ v + 3 := Nat.le_add_right _ _
  have hcrit := OMA.T82Rank.one_zero_semiprime_iff
    (d := 2 * v - 5) (a := 3) hp hq hpq hk
  intro heq
  rw [← hval] at heq
  have hrank : Nat.count Nat.Prime (2 ^ v + 3) =
      Nat.count Nat.Prime (2 ^ v - 3) + (2 * v - 5) := hcrit.mp heq
  exact one_zero_even_length_rank_obstruction hv ⟨hp, hq, hrank⟩


end OMA.T82LunaFactor

namespace OMA.T82Families
open OMA.S_oeis_a399375 OMA.T82Rank OMA.T82LunaFactor

private lemma divisor_pair {x y p q : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hp : p.Prime) (hq : q.Prime) (eqn : x*y=p*q) : x.Prime ∧ y.Prime := by
  have aux {a b : ℕ} (ha : 1<a) (hb : 1<b) (he : a*b=p*q) (hd : p ∣ a) : a.Prime ∧ b.Prime := by
    obtain ⟨c,rfl⟩ := hd
    rw [Nat.mul_assoc] at he
    have hc := Nat.eq_of_mul_eq_mul_left hp.pos he
    have hprime : (c*b).Prime := hc ▸ hq
    rcases Nat.prime_mul_iff.mp hprime with h | h
    · omega
    · rw [h.2,Nat.mul_one]
      exact ⟨hp,h.1⟩
  have hpdiv : p ∣ x*y := eqn ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hpdiv with h | h
  · exact aux hx hy eqn h
  · have h' := aux hy hx ((Nat.mul_comm _ _).trans eqn) h
    exact ⟨h'.2,h'.1⟩

lemma exclude_even_power_minus_nine {v : ℕ} (hv : 5 ≤ v) :
    A348717 (A163511 (2^(2*v)-9)) ≠ A348717 (2^(2*v)-9) := by
  intro he
  have hword := one_zero_even_length_value hv
  rw [←hword] at he
  obtain ⟨i,hi⟩ := (one_zero_exists_iff (2*v-5) 3).mp he
  rw [hword] at hi he
  have hlarge : 32 ≤ 2^v := Nat.pow_le_pow_right (by decide : 0<2) hv
  have hx : 1 < 2^v-3 := by omega
  have hy : 1 < 2^v+3 := by omega
  have hfac := one_zero_factorization (by omega : 3≤v)
  obtain ⟨hp,hq⟩ := divisor_pair hx hy (Nat.prime_nth_prime i)
    (Nat.prime_nth_prime (i+(2*v-5))) (hfac.symm.trans hi)
  exact no_equal_normalization_one_zero_even_length hv hp hq he

lemma exclude_gap_tail {d a : ℕ} (hd : Odd d) (ha : Even a) (ha' : 0<a) :
    A348717 (A163511 ((2^(d+2)-1)*2^a-1)) ≠ A348717 ((2^(d+2)-1)*2^a-1) := by
  intro he
  obtain ⟨j,h⟩ := (one_zero_exists_iff d a).mp he
  exact one_zero_excludes_odd_gap_even_tail hd ha ha' (Nat.prime_nth_prime _)
    (Nat.prime_nth_prime _) ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (Nat.le_add_right _ _)) h he

lemma triple_large_factors {a b d j : ℕ}
    (hk : (2*((2^(d+2)-1)*2^b-1)+1)*2^a-1 =
      Nat.nth Nat.Prime j * (Nat.nth Nat.Prime (j+b) * Nat.nth Nat.Prime (j+b+d)))
    (hbig : 2^17 ≤ Nat.nth Nat.Prime (j+b+d)) :
    Nat.nth Nat.Prime (j+b+d) < 3*Nat.nth Nat.Prime j := by
  let q := Nat.nth Nat.Prime (j+b+d)
  let m := Nat.log 2 q+1
  have hm : q < 2^m := Nat.lt_pow_succ_log_self (by decide) _
  have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have h1 : Nat.nth Nat.Prime j ≤ q := hmono (by omega)
  have h2 : Nat.nth Nat.Prime (j+b) ≤ q := hmono (by omega)
  have hlo : 2^(b+d) ≤ (2*((2^(d+2)-1)*2^b-1)+1)*2^a-1 := by
    have hx : 1 ≤ (2:ℕ)^d := Nat.succ_le_of_lt (by positivity)
    have hy : 1 ≤ (2:ℕ)^b := Nat.succ_le_of_lt (by positivity)
    have hz : 1 ≤ (2:ℕ)^a := Nat.succ_le_of_lt (by positivity)
    have h3 : (2:ℕ)^d+1 ≤ 2^(d+2)-1 := by rw [pow_add]; omega
    have h4 := Nat.mul_le_mul_right (2^b) h3
    rw [Nat.add_mul,Nat.one_mul] at h4
    have h5 := Nat.mul_le_mul_left (2*((2^(d+2)-1)*2^b-1)+1) hz
    rw [Nat.mul_one] at h5
    rw [Nat.add_comm b d,pow_add];omega
  rw [hk] at hlo
  have hhi : Nat.nth Nat.Prime j*(Nat.nth Nat.Prime (j+b)*q) < 2^(m+(m+m)) := by
    calc
      _ < 2^m*(2^m*2^m) := Nat.mul_lt_mul_of_lt_of_lt (h1.trans_lt hm) (Nat.mul_lt_mul_of_lt_of_lt (h2.trans_lt hm) hm)
      _ = _ := by rw [pow_add 2 m (m+m),pow_add 2 m m]
  have hlen := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_lt hhi)
  apply OMA.T82Balance.large_factors_comparable (D:=b+d) (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) h1
  · simp only [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,Nat.add_assoc]
  · change b+d ≤ 4*m
    omega
  · exact hbig
end OMA.T82Families

namespace OMA.T82Word
open OMA.S_oeis_a399375 PrimeShiftWork OMA.T82Rank


lemma rankList_shape (bs : List Bool) :
    ∃ m xs, (fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs=m::xs ∧ ∀ j ∈ xs, m ≤ j := by
  induction bs with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons bit bs ih =>
    obtain ⟨m,xs,hr,hle⟩ := ih
    cases bit with
    | false => exact ⟨0,(fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs,rfl,by simp⟩
    | true =>
      refine ⟨m+1,xs.map (·+1),?_,?_⟩
      · change ((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs).map (·+1) = _
        rw [hr]; rfl
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
        exact Nat.succ_le_succ (hle i hi)

private lemma bits_ne_nil {n : ℕ} (hn : 0 < n) : n.bits ≠ [] := by
  by_cases h : n%2=0
  · have e : n=2*(n/2) := by omega
    conv_lhs => rw [e,Nat.bit0_bits _ (by omega)]
    simp
  · have e : n=2*(n/2)+1 := by omega
    conv_lhs => rw [e,Nat.bit1_bits]
    simp

lemma tree_prime_ranks {k : ℕ} (hk : 0 < k) :
    A163511 k = (((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).map (Nat.nth Nat.Prime)).prod := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k=1
    · subst k
      simp only [Nat.one_bits,List.dropLast_singleton]
      change A163511 1=Nat.nth Nat.Prime 0*1
      rw [Nat.nth_prime_zero_eq_two, A163511]; rfl
    have hn : ¬k ≤ 1 := by omega
    have hh : 0 < k/2 := by omega
    have prev := ih (k/2) (by omega) hh
    rw [A163511,if_neg hn]
    split
    next he =>
      have hb : k.bits = false::(k/2).bits := by
        conv_lhs => rw [show k=2*(k/2) by omega,Nat.bit0_bits _ hh.ne']
      rw [hb,List.dropLast_cons_of_ne_nil (bits_ne_nil hh),prev]
      change 2 * _ = Nat.nth Nat.Prime 0 * _
      rw [Nat.nth_prime_zero_eq_two]
      rfl
    next he =>
      have hb : k.bits = true::(k/2).bits := by
        conv_lhs => rw [show k=2*(k/2)+1 by omega,Nat.bit1_bits]
      rw [hb,List.dropLast_cons_of_ne_nil (bits_ne_nil hh),prev]
      have h := iterate_prime_list ((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) (k/2).bits.dropLast) 1
      change A003961 _ = ((((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) (k/2).bits.dropLast).map (·+1)).map (Nat.nth Nat.Prime)).prod
      simpa [List.map_map,Function.comp_def] using h

lemma normalized_word_iff {k : ℕ} (hk : 0 < k) :
    A348717 (A163511 k)=A348717 k ↔
    ∃ j : ℕ, k = (((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).map
      (fun i => Nat.nth Nat.Prime (j+(i-((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).headD 0)))).prod := by
  obtain ⟨m,rs,he,hle⟩ := rankList_shape k.bits.dropLast
  rw [tree_prime_ranks hk,he,normal_prime_list m rs hle]
  simp only [List.headD_cons,List.map_cons,List.prod_cons,Nat.sub_self,Nat.add_zero]
  let ns := 2*(rs.map (fun i => Nat.nth Nat.Prime (i-m))).prod
  have hpos (t : List ℕ) : 0 < (t.map (fun i => Nat.nth Nat.Prime (i-m))).prod := by
    induction t with
    | nil => simp
    | cons u t ih => exact Nat.mul_pos (Nat.prime_nth_prime _).pos ih
  have hns : 0 < ns := Nat.mul_pos (by decide) (hpos _)
  have hi (j : ℕ) : A003961^[j] ns = Nat.nth Nat.Prime j *
      (rs.map (fun i => Nat.nth Nat.Prime (j+(i-m)))).prod := by
    have h := iterate_prime_list (0::rs.map (·-m)) j
    simpa only [ns,List.map_cons,List.prod_cons,List.map_map,Function.comp_def,
      Nat.nth_prime_zero_eq_two,Nat.zero_add,Nat.add_zero,Nat.add_comm] using h
  change ns=A348717 k ↔ _
  constructor
  · intro e
    obtain ⟨j,hj⟩ := (normal_mem hk).2
    exact ⟨j,by rw [← e,hi] at hj; exact hj.symm⟩
  · rintro ⟨j,hj⟩
    rw [hj,←hi,normal_iterate ns hns j,normal_of_even hns ⟨_,two_mul _⟩]

end OMA.T82Word

namespace OMA.T82Word
open OMA.S_oeis_a399375

lemma rank_le_ones (bs : List Bool) {i : ℕ} (hi : i ∈ (fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs) : i ≤ bs.count true := by
  induction bs generalizing i with
  | nil => simpa using hi
  | cons b bs ih =>
    cases b with
    | false =>
      change i ∈ 0::(fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs at hi
      rcases List.mem_cons.mp hi with h | h
      · omega
      · simpa using ih h
    | true =>
      change i ∈ ((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs).map (·+1) at hi
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      simpa [List.count_cons] using Nat.succ_le_succ (ih hv)

private lemma sandwich (rs : List ℕ) (j m w : ℕ) (hb : ∀ i ∈ rs, i-m ≤ w) :
    (Nat.nth Nat.Prime j)^rs.length ≤
      (rs.map (fun i => Nat.nth Nat.Prime (j+(i-m)))).prod ∧
    (rs.map (fun i => Nat.nth Nat.Prime (j+(i-m)))).prod ≤
      (Nat.nth Nat.Prime (j+w))^rs.length := by
  have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  induction rs with
  | nil => simp
  | cons a rs ih =>
    have ha := hb a List.mem_cons_self
    obtain ⟨hl,hu⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact ⟨Nat.mul_le_mul (hm (Nat.le_add_right _ _)) hl,
      Nat.mul_le_mul (hm (Nat.add_le_add_left ha _)) hu⟩

lemma window_of_product {k j : ℕ}
    (h : k = (((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).map
      (fun i => Nat.nth Nat.Prime (j+(i-((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).headD 0)))).prod) :
    let rs := (fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast
    let center := Nat.count Nat.Prime (Nat.nthRoot rs.length k)
    let width := k.bits.dropLast.count true - rs.headD 0
    j ≤ center ∧ center ≤ j+width := by
  let rs := (fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast
  let width := k.bits.dropLast.count true-rs.headD 0
  change j ≤ Nat.count Nat.Prime (Nat.nthRoot rs.length k) ∧
    Nat.count Nat.Prime (Nat.nthRoot rs.length k) ≤ j+width
  have hne : rs.length ≠ 0 := by
    obtain ⟨m,xs,h,_⟩ := rankList_shape k.bits.dropLast
    simp [rs,h]
  obtain ⟨hl,hu⟩ := sandwich rs j (rs.headD 0) width
    (fun i hi => Nat.sub_le_sub_right (rank_le_ones _ hi) _)
  change k=(rs.map (fun i => Nat.nth Nat.Prime (j+(i-rs.headD 0)))).prod at h
  rw [←h] at hl hu
  have h1 := (Nat.le_nthRoot_iff hne).2 hl
  have h2 : Nat.nthRoot rs.length k ≤ Nat.nth Nat.Prime (j+width) := by
    by_contra! e
    have h3 := (Nat.le_nthRoot_iff hne).1 (Nat.succ_le_of_lt e)
    have h4 := Nat.pow_lt_pow_left (Nat.lt_succ_self (Nat.nth Nat.Prime (j+width))) hne
    omega
  have hc := Nat.count_monotone Nat.Prime
  constructor
  · simpa only [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] using hc h1
  · simpa only [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] using hc h2

lemma normalized_finite_test {k : ℕ} (hk : 0 < k) :
    A348717 (A163511 k)=A348717 k ↔
    let rs := (fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast
    let center := Nat.count Nat.Prime (Nat.nthRoot rs.length k)
    let width := k.bits.dropLast.count true - rs.headD 0
    ∃ j ∈ Finset.Icc (center-width) center,
      k = (rs.map (fun i => Nat.nth Nat.Prime (j+(i-rs.headD 0)))).prod := by
  rw [normalized_word_iff hk]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨hl,hu⟩ := window_of_product hj
    exact ⟨j,Finset.mem_Icc.mpr ⟨by omega,hl⟩,hj⟩
  · rintro ⟨j,_,hj⟩
    exact ⟨j,hj⟩
end OMA.T82Word

namespace OMA.T82Word
open OMA.S_oeis_a399375

private lemma factor_lower (rs : List ℕ) (j m : ℕ) {s : ℕ} (hs : s.Prime)
    (hd : s ∣ (rs.map (fun i => Nat.nth Nat.Prime (j+(i-m)))).prod) :
    Nat.nth Nat.Prime j ≤ s := by
  induction rs with
  | nil =>
    have h : s ∣ 1 := by simpa using hd
    exact False.elim (hs.not_dvd_one h)
  | cons i rs ih =>
    simp only [List.map_cons,List.prod_cons] at hd
    rcases hs.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hs (Nat.prime_nth_prime _)).mp h
      rw [he]
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right _ _)
    · exact ih h

lemma smallest_factor_rank {k j : ℕ} (hk : 1 < k)
    (h : k = (((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).map
      (fun i => Nat.nth Nat.Prime (j+(i-((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).headD 0)))).prod) :
    Nat.nth Nat.Prime j = k.minFac := by
  obtain ⟨m,rs,hr,_⟩ := rankList_shape k.bits.dropLast
  have hm : ((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).headD 0=m := by rw [hr];rfl
  have sub : Nat.nth Nat.Prime j ∣ k := by
    rw [h,hr]
    simp only [List.headD_cons,List.map_cons,List.prod_cons,Nat.sub_self,Nat.add_zero]
    exact dvd_mul_right _ _
  have hmin := Nat.minFac_le_of_dvd (Nat.prime_nth_prime j).one_lt sub
  apply le_antisymm _ hmin
  apply factor_lower ((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast) j m (Nat.minFac_prime (by omega))
  rw [hm] at h
  rw [← h]
  exact Nat.minFac_dvd _

lemma normalized_single_product {k : ℕ} (hk : 1 < k) :
    A348717 (A163511 k) = A348717 k ↔
    let rs := (fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast
    let j := Nat.count Nat.Prime k.minFac
    let m := rs.headD 0
    k=(rs.map (fun i => Nat.nth Nat.Prime (j+(i-m)))).prod := by
  rw [normalized_word_iff (by omega : 0 < k)]
  constructor
  · rintro ⟨j,hj⟩
    have hjmin := smallest_factor_rank hk hj
    have he : Nat.count Nat.Prime k.minFac = j := by
      rw [←hjmin,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    dsimp only
    rwa [he]
  · intro h
    exact ⟨Nat.count Nat.Prime k.minFac,h⟩

end OMA.T82Word

namespace OMA.T82Word

private lemma product_cmp (rs : List ℕ) (f g : ℕ → ℕ) (h : ∀ i, f i ≤ g i) :
    (rs.map f).prod ≤ (rs.map g).prod := by
  induction rs with
  | nil => rfl
  | cons a xs ih => exact Nat.mul_le_mul (h a) ih

/-- Extending a binary prefix cannot decrease its prime product after rank normalization.
An appended one preserves all offsets. An appended zero inserts a prime and raises
the previous offsets by their common minimum. -/
lemma product_mono_prefix (bs : List Bool) (bit : Bool) (j : ℕ) :
    let val := fun t : List Bool => let rs := (fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) t
      (rs.map (fun i => Nat.nth Nat.Prime (j+(i-rs.headD 0)))).prod
    val bs ≤ val (bit::bs) := by
  obtain ⟨m,xs,hr,_⟩ := rankList_shape bs
  cases bit with
  | false =>
    change _ ≤ ((0::(fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs).map (fun i => Nat.nth Nat.Prime (j+(i-(0::(fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs).headD 0)))).prod
    simp only [List.map_cons,List.prod_cons,List.headD_cons,Nat.sub_zero,Nat.add_zero]
    apply le_trans (product_cmp ((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs) _ _ (fun i =>
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
        (Nat.add_le_add_left (Nat.sub_le _ _) j)))
    exact Nat.le_mul_of_pos_left _ (Nat.prime_nth_prime j).pos
  | true =>
    change _ ≤ ((((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs).map (·+1)).map _).prod
    simp only [show (fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) (true::bs)=((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) bs).map (·+1) from rfl,hr,List.map_cons,
      List.headD_cons,List.map_map,Function.comp_def,Nat.add_sub_add_right,List.prod_cons]
    rfl

/-- A lower bound computed at a prefix works for any further list of binary digits. -/
lemma product_mono_prefix_list (newBits bs : List Bool) (j : ℕ) :
    let val := fun t : List Bool => let rs := (fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) t
      (rs.map (fun i => Nat.nth Nat.Prime (j+(i-rs.headD 0)))).prod
    val bs ≤ val (newBits++bs) := by
  induction newBits with
  | nil => rfl
  | cons b tl ih => exact ih.trans (product_mono_prefix (tl++bs) b j)

/-- If the least possible odd prime product for a prefix exceeds a bound,
all odd words extending that prefix up to the bound are ruled out at once. -/
lemma exclude_odd_extensions {k U : ℕ} (hk : 1<k) (odd : Odd k) (ku : k≤U)
    (suffix pre : List Bool) (bits : k.bits.dropLast=suffix++pre)
    (tooLarge : U < (((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) pre).map
        (fun i => Nat.nth Nat.Prime (1+(i-((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) pre).headD 0)))).prod) :
    OMA.S_oeis_a399375.A348717 (OMA.S_oeis_a399375.A163511 k) ≠ OMA.S_oeis_a399375.A348717 k := by
  intro E
  have h := (normalized_single_product hk).mp E
  let j := Nat.count Nat.Prime k.minFac
  have hj : 1≤j := by
    by_contra! hn
    have hz : j=0 := by omega
    have he := Nat.nth_count (Nat.minFac_prime (by omega : k≠1))
    change Nat.nth Nat.Prime j=k.minFac at he
    rw [hz,Nat.nth_prime_zero_eq_two] at he
    have hd := Nat.minFac_dvd k
    rw [← he] at hd
    rcases hd with ⟨x,hx⟩
    rcases odd with ⟨y,hy⟩
    omega
  have grow := product_mono_prefix_list suffix pre 1
  rw [←bits] at grow
  have hr := product_cmp ((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast)
    (fun i => Nat.nth Nat.Prime (1+(i-((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).headD 0)))
    (fun i => Nat.nth Nat.Prime (j+(i-((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) k.bits.dropLast).headD 0))) (fun i =>
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.add_le_add_right hj _))
  exact (tooLarge.trans_le (grow.trans hr)).not_ge (h ▸ ku)

end OMA.T82Word

namespace OMA.T82LunaPortable
open OMA.S_oeis_a399375
set_option maxHeartbeats 0 in
private lemma check_prime_rank_0 :
    ∀ j : Fin 8, 0+j.val<54 →
      ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][0+j.val]?).getD 0).Prime ∧
      Nat.count Nat.Prime ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][0+j.val]?).getD 0) = 0+j.val := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_prime_rank_1 :
    ∀ j : Fin 8, 8+j.val<54 →
      ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][8+j.val]?).getD 0).Prime ∧
      Nat.count Nat.Prime ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][8+j.val]?).getD 0) = 8+j.val := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_prime_rank_2 :
    ∀ j : Fin 8, 16+j.val<54 →
      ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][16+j.val]?).getD 0).Prime ∧
      Nat.count Nat.Prime ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][16+j.val]?).getD 0) = 16+j.val := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_prime_rank_3 :
    ∀ j : Fin 8, 24+j.val<54 →
      ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][24+j.val]?).getD 0).Prime ∧
      Nat.count Nat.Prime ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][24+j.val]?).getD 0) = 24+j.val := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_prime_rank_4 :
    ∀ j : Fin 8, 32+j.val<54 →
      ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][32+j.val]?).getD 0).Prime ∧
      Nat.count Nat.Prime ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][32+j.val]?).getD 0) = 32+j.val := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_prime_rank_5 :
    ∀ j : Fin 8, 40+j.val<54 →
      ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][40+j.val]?).getD 0).Prime ∧
      Nat.count Nat.Prime ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][40+j.val]?).getD 0) = 40+j.val := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_prime_rank_6 :
    ∀ j : Fin 8, 48+j.val<54 →
      ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][48+j.val]?).getD 0).Prime ∧
      Nat.count Nat.Prime ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][48+j.val]?).getD 0) = 48+j.val := by
  decide +kernel

private lemma prime_table_checked :
    ∀ i : Fin 54, ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][i.val]?).getD 0).Prime ∧
      Nat.count Nat.Prime ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][i.val]?).getD 0) = i.val := by
  intro i
  have hi := i.isLt
  let q := i.val/8
  have hq : q < 7 := by dsimp [q]; omega
  have h := Nat.mod_add_div i.val 8
  have he : i.val%8 + 8*q = i.val := h
  interval_cases q

  · have he' : 0 + i.val%8 = i.val := by omega
    have exactRank := check_prime_rank_0 ⟨i.val%8,by omega⟩ (by simpa only [he'] using hi)
    simpa only [he'] using exactRank

  · have he' : 8 + i.val%8 = i.val := by omega
    have exactRank := check_prime_rank_1 ⟨i.val%8,by omega⟩ (by simpa only [he'] using hi)
    simpa only [he'] using exactRank

  · have he' : 16 + i.val%8 = i.val := by omega
    have exactRank := check_prime_rank_2 ⟨i.val%8,by omega⟩ (by simpa only [he'] using hi)
    simpa only [he'] using exactRank

  · have he' : 24 + i.val%8 = i.val := by omega
    have exactRank := check_prime_rank_3 ⟨i.val%8,by omega⟩ (by simpa only [he'] using hi)
    simpa only [he'] using exactRank

  · have he' : 32 + i.val%8 = i.val := by omega
    have exactRank := check_prime_rank_4 ⟨i.val%8,by omega⟩ (by simpa only [he'] using hi)
    simpa only [he'] using exactRank

  · have he' : 40 + i.val%8 = i.val := by omega
    have exactRank := check_prime_rank_5 ⟨i.val%8,by omega⟩ (by simpa only [he'] using hi)
    simpa only [he'] using exactRank

  · have he' : 48 + i.val%8 = i.val := by omega
    have exactRank := check_prime_rank_6 ⟨i.val%8,by omega⟩ (by simpa only [he'] using hi)
    simpa only [he'] using exactRank

private lemma prime_table_nth (i : ℕ) (hi : i < 54) :
    Nat.nth Nat.Prime i = (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][i]?).getD 0 := by
  have h := prime_table_checked ⟨i, hi⟩
  have hn := Nat.nth_count h.1
  rw [h.2] at hn
  exact hn

/-- Finite kernel certificate for all admissible small ranks and trailing runs. -/
lemma no_small_one_zero_rank_equation :
    ∀ i < 31, ∀ d < 24, ∀ a < 24, 1 ≤ a →
      (2 ^ (d + 2) - 1) * 2 ^ a - 1 ≠
        ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][i]?).getD 0) *
          ((#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][i+d]?).getD 0) := by
  set_option maxHeartbeats 0 in decide +kernel

lemma one_zero_no_equal_small_factor {d a p q : ℕ}
    (ha : 1 ≤ a) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hpBound : p ≤ 127)
    (hk : (2 ^ (d + 2) - 1) * 2 ^ a - 1 = p * q)
    (he : A348717 (A163511 ((2 ^ (d + 2) - 1) * 2 ^ a - 1)) =
      A348717 ((2 ^ (d + 2) - 1) * 2 ^ a - 1)) : False := by
  have hqSmall : q < 2 ^ 17 := by
    by_contra h
    have hbig : 2 ^ 17 ≤ q := by omega
    have hcomp := OMA.T82Balance.one_zero_large_factors hp hq hpq hk he hbig
    have h3p : 3 * p ≤ 381 := by nlinarith [hpBound]
    have hq381 : q < 381 := lt_of_lt_of_le hcomp h3p
    norm_num at hq381
    omega
  have hqBound : q ≤ 2 ^ 17 - 1 := by omega
  have hprod : p * q < 2 ^ 24 := by
    have hmul := Nat.mul_le_mul hpBound hqBound
    have hnum : 127 * (2 ^ 17 - 1) < 2 ^ 24 := by norm_num
    exact lt_of_le_of_lt hmul hnum
  have hfacPos : 0 < 2 ^ (d + 2) - 1 := by
    have hpow : 4 ≤ 2 ^ (d + 2) := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ d + 2)
    omega
  have hplus : (2 ^ (d + 2) - 1) * 2 ^ a = p * q + 1 := by
    have hpos := Nat.mul_pos hfacPos (by positivity : 0 < 2 ^ a)
    omega
  have hupper : (2 ^ (d + 2) - 1) * 2 ^ a ≤ 2 ^ 24 := by
    rw [hplus]
    omega
  have hfactorLower : 3 ≤ 2 ^ (d + 2) - 1 := by
    have hpow : 4 ≤ 2 ^ (d + 2) := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ d + 2)
    omega
  have haLt : a < 24 := by
    by_contra h
    have hpow : 2 ^ 24 ≤ 2 ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 24 ≤ a)
    nlinarith [hupper, hfactorLower]
  have hdLt : d < 24 := by
    by_contra h
    have hpow : 2 ^ 25 ≤ 2 ^ (d + 2) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 25 ≤ d + 2)
    have hbase : 2 ^ (d + 2) ≤ 2 ^ 24 + 1 := by
      have hm : 2 ^ (d + 2) - 1 ≤ (2 ^ (d + 2) - 1) * 2 ^ a := by
        have hone : 1 ≤ 2 ^ a := Nat.succ_le_of_lt (pow_pos (by decide) _)
        simpa using Nat.mul_le_mul_left (2 ^ (d + 2) - 1) hone
      omega
    norm_num at hpow hbase
    omega
  have hrank := (OMA.T82Rank.one_zero_semiprime_iff hp hq hpq hk).mp he
  let i := Nat.count Nat.Prime p
  have hc127 : Nat.count Nat.Prime 127 = 30 := by
    set_option maxRecDepth 100000 in decide
  have hcount : i ≤ 30 := by
    dsimp [i]
    have hm := Nat.count_monotone Nat.Prime hpBound
    rw [hc127] at hm
    exact hm
  have hpNth : Nat.nth Nat.Prime i = p := by
    dsimp [i]
    exact Nat.nth_count hp
  have hqNth : Nat.nth Nat.Prime (i + d) = q := by
    dsimp [i]
    rw [← hrank]
    exact Nat.nth_count hq
  have hpi : i < 31 := by omega
  have hpid : i + d < 54 := by omega
  have hpt : p = (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][i]?).getD 0 := hpNth.symm.trans (prime_table_nth i (by omega))
  have hqt : q = (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251][i + d]?).getD 0 := hqNth.symm.trans (prime_table_nth (i + d) hpid)
  have hfinite := no_small_one_zero_rank_equation i hpi d hdLt a haLt ha
  rw [← hpt, ← hqt] at hfinite
  exact hfinite hk



end OMA.T82LunaPortable

namespace OMA.T82RankFinitePort18

open OMA.S_oeis_a399375 OMA.T82Rank

set_option maxHeartbeats 0 in
private lemma prime_table_checked :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ i : Fin 30, (get i).Prime ∧ Nat.count Nat.Prime (get i) = i.val := by decide +kernel

private lemma prime_table_nth (i : ℕ) (hi : i < 30) :
    Nat.nth Nat.Prime i = (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0 := by
  have verified := prime_table_checked ⟨i,hi⟩
  have exactRank := Nat.nth_count verified.1
  rw [verified.2] at exactRank
  exact exactRank

private lemma replay_sound {get : ℕ → ℕ} {d b a i cap : ℕ}
    (table : ∀ j, j < cap → Nat.nth Nat.Prime j = get j)
    (h :
      let n := (2*((2^(d+2)-1)*2^b-1)+1)*2^a-1
      i+b+d < cap ∧
      n < get i * (get (i+b) * get (i+b+d)) ∧
      (i = 0 ∨ get (i-1) * (get (i-1+b) * get (i-1+b+d)) < n)) :
    A348717 (A163511 ((2*((2^(d+2)-1)*2^b-1)+1)*2^a-1)) ≠
      A348717 ((2*((2^(d+2)-1)*2^b-1)+1)*2^a-1) := by
  let n := (2*((2^(d+2)-1)*2^b-1)+1)*2^a-1
  change i+b+d < cap ∧
    n < get i * (get (i+b) * get (i+b+d)) ∧
    (i = 0 ∨ get (i-1) * (get (i-1+b) * get (i-1+b+d)) < n) at h
  rcases h with ⟨hr,hhi,hlo⟩
  have lift (j : ℕ) (hj : j ≤ i) :
      ([0,b,b+d].map (fun k => Nat.nth Nat.Prime (k+j))).prod =
        get j * (get (j+b) * get (j+b+d)) := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Nat.zero_add, show b+j=j+b by omega, show b+d+j=j+b+d by omega]
    rw [table j (by omega), table (j+b) (by omega), table (j+b+d) (by omega)]
  intro he
  obtain ⟨z,hz⟩ := (two_zero_exists_iff d b a).mp he
  have compared : n = ([0,b,b+d].map (fun k => Nat.nth Nat.Prime (k+z))).prod := by
    simpa [n, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz
  by_cases hzero : i=0
  · subst i
    have high := (lift 0 le_rfl).trans_gt hhi
    simp only [Nat.add_zero] at high
    exact rank_product_no_match_below [0,b,b+d] _ high ⟨z,compared⟩
  · have lo := (lift (i-1) (by omega)).trans_lt (hlo.resolve_left hzero)
    have hi := hhi.trans_eq (lift i le_rfl).symm
    have hsucc : i-1+1=i := by omega
    exact rank_product_no_match_between [0,b,b+d] (i-1) _
      lo (by simpa only [hsucc] using hi) ⟨z,compared⟩

set_option maxHeartbeats 0 in
private lemma check_1 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 15, d.val+b.val+1+3≤18 →
      let i := (#[1,1,1,2,2,3,3,4,4,6,6,8,9,11,15,0,0,0,1,1,1,2,2,3,3,4,5,6,8,9,11,14,0,0,0,0,0,1,1,2,2,3,4,5,6,7,9,11,14,0,0,0,0,0,0,1,1,2,3,3,4,6,7,9,11,13,0,0,0,0,0,0,0,1,2,2,3,4,5,7,8,11,13,0,0,0,0,0,0,0,1,1,2,3,4,5,6,8,10,13,0,0,0,0,0,0,0,0,1,2,3,3,5,6,8,10,12,0,0,0,0,0,0,0,0,0,1,2,3,4,6,8,9,12,0,0,0,0,0,0,0,0,0,0,2,3,4,5,7,9,11,0,0,0,0,0,0,0,0,0,0,0,2,4,5,7,9,11,0,0,0,0,0,0,0,0,0,0,0,0,3,5,6,9,11,0,0,0,0,0,0,0,0,0,0,0,0,0,4,6,8,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,8,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^1-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_2 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 14, d.val+b.val+2+3≤18 →
      let i := (#[1,2,2,2,3,3,4,4,6,7,8,10,12,15,0,0,0,0,1,2,2,2,3,3,4,5,6,8,9,11,14,0,0,0,0,0,1,1,2,2,3,4,5,6,7,9,11,14,0,0,0,0,0,0,1,2,2,3,4,4,6,7,9,11,14,0,0,0,0,0,0,0,1,2,2,3,4,5,7,8,11,13,0,0,0,0,0,0,0,0,1,2,3,4,5,6,8,10,13,0,0,0,0,0,0,0,0,0,2,3,4,5,6,8,10,12,0,0,0,0,0,0,0,0,0,0,2,3,4,6,8,9,12,0,0,0,0,0,0,0,0,0,0,0,3,4,6,7,9,12,0,0,0,0,0,0,0,0,0,0,0,0,4,5,7,9,11,0,0,0,0,0,0,0,0,0,0,0,0,0,5,6,9,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,8,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^2-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_3 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 13, d.val+b.val+3+3≤18 →
      let i := (#[2,2,2,3,4,4,5,6,7,9,10,12,15,0,0,0,0,0,2,2,3,3,4,4,5,7,8,10,12,15,0,0,0,0,0,0,2,2,3,3,4,5,6,8,9,11,14,0,0,0,0,0,0,0,2,2,3,4,5,6,7,9,11,14,0,0,0,0,0,0,0,0,2,3,3,4,5,7,9,11,13,0,0,0,0,0,0,0,0,0,2,3,4,5,6,8,11,13,0,0,0,0,0,0,0,0,0,0,3,4,5,6,8,10,12,0,0,0,0,0,0,0,0,0,0,0,3,4,6,8,10,12,0,0,0,0,0,0,0,0,0,0,0,0,4,6,8,9,12,0,0,0,0,0,0,0,0,0,0,0,0,0,5,7,9,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,9,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^3-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_4 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 12, d.val+b.val+4+3≤18 →
      let i := (#[2,3,3,4,4,5,6,7,9,10,12,15,0,0,0,0,0,0,2,3,3,4,4,5,7,8,10,12,15,0,0,0,0,0,0,0,2,3,4,4,5,6,8,9,12,14,0,0,0,0,0,0,0,0,2,3,4,5,6,8,9,11,14,0,0,0,0,0,0,0,0,0,3,4,4,6,7,9,11,14,0,0,0,0,0,0,0,0,0,0,3,4,5,7,9,11,13,0,0,0,0,0,0,0,0,0,0,0,4,5,6,8,10,13,0,0,0,0,0,0,0,0,0,0,0,0,4,6,8,10,12,0,0,0,0,0,0,0,0,0,0,0,0,0,6,7,9,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^4-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_5 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 11, d.val+b.val+5+3≤18 →
      let i := (#[3,3,4,4,5,6,8,9,11,12,15,0,0,0,0,0,0,0,3,3,4,5,6,7,8,10,12,15,0,0,0,0,0,0,0,0,3,4,4,6,7,8,9,12,14,0,0,0,0,0,0,0,0,0,3,4,5,6,8,9,12,14,0,0,0,0,0,0,0,0,0,0,4,4,6,7,9,11,14,0,0,0,0,0,0,0,0,0,0,0,4,5,7,9,11,14,0,0,0,0,0,0,0,0,0,0,0,0,5,6,8,10,13,0,0,0,0,0,0,0,0,0,0,0,0,0,6,8,10,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^5-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_6 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 10, d.val+b.val+6+3≤18 →
      let i := (#[3,4,4,6,6,8,9,11,13,15,0,0,0,0,0,0,0,0,3,4,5,6,7,9,10,13,15,0,0,0,0,0,0,0,0,0,4,4,6,7,8,10,12,15,0,0,0,0,0,0,0,0,0,0,4,5,6,8,9,12,15,0,0,0,0,0,0,0,0,0,0,0,5,6,8,9,11,14,0,0,0,0,0,0,0,0,0,0,0,0,5,7,9,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,6,8,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,10,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^6-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_7 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 9, d.val+b.val+7+3≤18 →
      let i := (#[4,5,6,6,8,9,11,13,16,0,0,0,0,0,0,0,0,0,4,5,6,7,9,10,13,15,0,0,0,0,0,0,0,0,0,0,4,6,7,9,10,12,15,0,0,0,0,0,0,0,0,0,0,0,5,6,8,10,12,15,0,0,0,0,0,0,0,0,0,0,0,0,6,7,9,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^7-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_8 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 8, d.val+b.val+8+3≤18 →
      let i := (#[4,6,7,8,9,11,13,16,0,0,0,0,0,0,0,0,0,0,5,6,8,9,11,13,16,0,0,0,0,0,0,0,0,0,0,0,6,7,9,10,12,15,0,0,0,0,0,0,0,0,0,0,0,0,6,8,10,12,15,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,12,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^8-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_9 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 7, d.val+b.val+9+3≤18 →
      let i := (#[6,7,8,9,11,14,16,0,0,0,0,0,0,0,0,0,0,0,6,8,9,11,13,16,0,0,0,0,0,0,0,0,0,0,0,0,7,9,11,13,16,0,0,0,0,0,0,0,0,0,0,0,0,0,8,10,12,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,11,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^9-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_10 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 6, d.val+b.val+10+3≤18 →
      let i := (#[7,8,9,11,14,16,0,0,0,0,0,0,0,0,0,0,0,0,8,9,11,14,16,0,0,0,0,0,0,0,0,0,0,0,0,0,9,11,13,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,12,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^10-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_11 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 5, d.val+b.val+11+3≤18 →
      let i := (#[8,10,12,14,17,0,0,0,0,0,0,0,0,0,0,0,0,0,9,11,14,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,13,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^11-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_12 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 4, d.val+b.val+12+3≤18 →
      let i := (#[9,11,14,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,14,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^12-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_13 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 3, d.val+b.val+13+3≤18 →
      let i := (#[11,14,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^13-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_14 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 2, d.val+b.val+14+3≤18 →
      let i := (#[14,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^14-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_15 :
    let get := fun i : ℕ => (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113][i]?).getD 0
    ∀ b d : Fin 1, d.val+b.val+15+3≤18 →
      let i := (#[16][18*b.val+d.val]?).getD 0
      let n : ℕ := (2*((2^(d.val+2)-1)*2^b.val-1)+1)*2^15-1
      i+b.val+d.val < 30 ∧
      n < get i * (get (i+b.val) * get (i+b.val+d.val)) ∧
      (i=0 ∨ get (i-1) * (get (i-1+b.val) * get (i-1+b.val+d.val)) < n) := by
  decide +kernel

/-- Complete initial two-zero range. Each witness is a strict bracket
between consecutive products of primes with the prescribed rank offsets. -/
lemma excludes_two_zero_through_18 (d b a : ℕ) (ha : 1≤a) (hlen : d+b+a+3≤18) :
    A348717 (A163511 ((2*((2^(d+2)-1)*2^b-1)+1)*2^a-1)) ≠
      A348717 ((2*((2^(d+2)-1)*2^b-1)+1)*2^a-1) := by
  have hd : d<18 := by omega
  have hb : b<18 := by omega
  have hav : a<18-2 := by omega
  interval_cases a
  · exact replay_sound prime_table_nth (check_1 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_2 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_3 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_4 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_5 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_6 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_7 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_8 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_9 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_10 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_11 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_12 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_13 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_14 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)
  · exact replay_sound prime_table_nth (check_15 ⟨b,by omega⟩ ⟨d,by omega⟩ hlen)

end OMA.T82RankFinitePort18

namespace OMA.R_oeis_a399375_R2
open OMA.S_oeis_a399375 OMA.T82Rank OMA.T82Families OMA.T82Word

/-- A word with one zero has two prime factors with prescribed rank gap d.
The modular and factor-size tests remove infinite families. -/
def H1 : Prop :=
  ∀ d a j : ℕ, 0 < a → ¬(Odd d ∧ Even a) → ¬(a=3 ∧ Odd d ∧ 5≤d) →
    let p := Nat.nth Nat.Prime j
    let q := Nat.nth Nat.Prime (j+d)
    127 < p → (q < 2^17 ∨ q < 3*p) → 3*2^a ≤ p^2+1 →
    (2^(d+2)-1)*2^a-1 ≠ p*q

/-- Two zeros prescribe three prime ranks. Only words beyond the checked
initial interval, with two comparable outside factors or small largest factor, remain. -/
def H2 : Prop :=
  ∀ d b a j : ℕ, 0 < a → 18 < d+b+a+3 →
    let p := Nat.nth Nat.Prime j
    let q := Nat.nth Nat.Prime (j+b)
    let r := Nat.nth Nat.Prime (j+b+d)
    (r < 2^17 ∨ r < 3*p) →
    (2*((2^(d+2)-1)*2^b-1)+1)*2^a-1 ≠ p*(q*r)

/-- For other composites the least prime factor fixes the only possible rank.
Its position must also lie in the window bounded using the binary digits. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → ¬ k.Prime → ¬ IsSquare k →
    k.primeFactorsList.length = k.bits.count false + 1 →
    (∀ d a : ℕ, k ≠ (2^(d+2)-1)*2^a-1) →
    (∀ d b a : ℕ, k ≠ (2*((2^(d+2)-1)*2^b-1)+1)*2^a-1) →
    let bs := k.bits.dropLast
    let rs := bs.foldr (fun bit (xs : List ℕ) => if bit then xs.map (·+1) else 0::xs) [0]
    (∀ suffix pre : List Bool, bs=suffix++pre →
      let ranks := pre.foldr (fun (b : Bool) (xs : List ℕ) => if b then xs.map (·+1) else 0::xs) [0]
      (ranks.map (fun i => Nat.nth Nat.Prime (1+(i-ranks.headD 0)))).prod ≤ k) →
    let m := rs.headD 0
    let c := Nat.count Nat.Prime (Nat.nthRoot rs.length k)
    let j := Nat.count Nat.Prime k.minFac
    j ∈ Finset.Icc (c-(bs.count true-m)) c →
      k ≠ (rs.map (fun i => Nat.nth Nat.Prime (j+(i-m)))).prod

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a399375.main := by
  intro h1 h2 h3
  intro k ho
  have hk : 0 < k := by obtain ⟨u,hu⟩ := ho;omega
  have Hp := PrimeShiftWork.normal_two_iff hk
  have Ht := (PrimeShiftWork.normal_two_iff (PrimeShiftWork.tree_pos k)).trans
    (PrimeShiftWork.tree_prime_iff PrimeShiftWork.shift_prime_iff hk)
  constructor
  · intro E
    by_cases hp : k.Prime
    · exact ⟨hp,Ht.mp (E.trans (Hp.mpr hp))⟩
    exfalso
    by_cases hcase : ∃ d a : ℕ, k=(2^(d+2)-1)*2^a-1
    · obtain ⟨d,a,he⟩ := hcase
      subst k
      have ha : 0 < a := by
        by_contra! h
        have h0 : a=0 := by omega
        rw [h0,pow_zero,Nat.mul_one,pow_add] at ho
        obtain ⟨u,hu⟩ := ho
        have hx : 0 < (2:ℕ)^d := by positivity
        omega
      obtain ⟨j,hj⟩ := (one_zero_exists_iff d a).mp E
      have hpar : ¬(Odd d ∧ Even a) := fun ⟨u,v⟩ => exclude_gap_tail u v ha E
      have hthree : ¬(a=3 ∧ Odd d ∧ 5≤d) := by
        rintro ⟨rfl,⟨x,hx⟩,hd⟩
        let v := x+3
        have hv : 5≤v := by dsimp [v];omega
        have heq : 2*v-5=d := by dsimp [v];omega
        have hval := OMA.T82LunaFactor.one_zero_even_length_value hv
        rw [heq] at hval
        rw [hval] at E
        exact exclude_even_power_minus_nine hv E
      have pl := Nat.prime_nth_prime j
      have pr := Nat.prime_nth_prime (j+d)
      have ple := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right j d)
      have hsize := or_iff_not_imp_left.mpr (fun hn => OMA.T82Balance.one_zero_large_factors pl pr ple hj E (Nat.le_of_not_gt hn))
      have hdiv : Nat.nth Nat.Prime j ∣ (2^(d+2)-1)*2^a-1 := hj ▸ dvd_mul_right _ _
      have hmin : 127 < Nat.nth Nat.Prime j := by
        by_contra! hb
        exact OMA.T82LunaPortable.one_zero_no_equal_small_factor ha pl pr ple hb hj E
      exact h1 d a j ha hpar hthree hmin hsize (one_zero_tail_bound_of_dvd pl pr ple hj pl hdiv E) hj
    by_cases hc : ∃ d b a : ℕ, k=(2*((2^(d+2)-1)*2^b-1)+1)*2^a-1
    · obtain ⟨d,b,a,he⟩ := hc
      subst k
      have ha : 0 < a := by
        by_contra! h
        have h0 : a=0 := by omega
        rw [h0,pow_zero,Nat.mul_one] at ho
        obtain ⟨u,hu⟩ := ho;omega
      have hlen : 18 < d+b+a+3 := by
        by_contra! h
        exact OMA.T82RankFinitePort18.excludes_two_zero_through_18 d b a ha h E
      obtain ⟨j,hj⟩ := (two_zero_exists_iff d b a).mp E
      exact h2 d b a j ha hlen (or_iff_not_imp_left.mpr
        (fun hn => triple_large_factors hj (Nat.le_of_not_gt hn))) hj
    have hlen := (PrimeShiftWork.same_invariants (PrimeShiftWork.tree_pos k) hk E).2.symm.trans
      (PrimeShiftWork.tree_factor_count k hk)
    have hn := PrimeShiftWork.nonsquare_of_normal hk E
    have hk1 : 1 < k := by
      by_contra! he
      obtain rfl : k=1 := by omega
      exact hn ⟨1,rfl⟩
    have hv := (normalized_single_product hk1).mp E
    obtain ⟨hl,hu⟩ := window_of_product hv
    have hlow := Nat.sub_le_of_le_add hu
    have prefix_bound (suffix pre : List Bool) (e : k.bits.dropLast=suffix++pre) :
        (((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) pre).map (fun i => Nat.nth Nat.Prime (1+(i-((fun bs : List Bool => bs.foldr (fun b (rs : List ℕ) => if b then rs.map (·+1) else 0::rs) [0]) pre).headD 0)))).prod ≤ k := by
      by_contra! h
      exact exclude_odd_extensions hk1 ho le_rfl suffix pre e h E
    exact h3 k ho hp (PrimeShiftWork.nonsquare_of_normal hk E) hlen
      (fun d a e => hcase ⟨d,a,e⟩) (fun d b a e => hc ⟨d,b,a,e⟩) prefix_bound (Finset.mem_Icc.mpr ⟨hlow,hl⟩) hv
  · rintro ⟨hp,hm⟩
    exact (Ht.mpr hm).trans (Hp.mpr hp).symm
end OMA.R_oeis_a399375_R2
