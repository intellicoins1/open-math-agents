import OMAStatements.S_oeis_a380494

-- uses note #565194
-- uses note #791936
-- uses note #796624

-- Permutation proof by Brean0, PR #164026; adapted with helper definitions inlined.

namespace OMA.T81Permutation
open OMA.S_oeis_a380494


lemma terms_length (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma stable {k n m : ℕ} (hkn : k ≤ n) (hm : m < k+1) :
    (terms n).reverse.getD m 0 = (terms k).reverse.getD m 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    simp [terms_length]; omega

lemma x0 : (fun i : ℕ => a (i+1)) 0 = 1 := by change a 1 = 1; rw [a,if_neg (by decide),stable (k:=0) (by decide) (by decide)]; rfl

lemma termStep (k : ℕ) : (fun i : ℕ => a (i+1)) (k+1) = next (terms k) := by
  change a (k+1+1) = _
  rw [a,if_neg (by omega),stable (k := k+1) (by omega) (by omega)]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [terms_length,List.getD]
  · simp [terms_length]

lemma memTerms (k m : ℕ) : m ∈ terms k ↔ ∃ i ≤ k, (fun i : ℕ => a (i+1)) i = m := by
  induction k with
  | zero => simp [terms,x0,eq_comm]
  | succ k ih =>
    rw [terms,List.mem_cons,← termStep,ih]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨k+1,le_rfl,rfl⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases le_or_gt i k with h|h
      · exact Or.inr ⟨i,h,he⟩
      · exact Or.inl (by simpa [show i=k+1 by omega] using he.symm)

private lemma head (k : ℕ) : (terms k).headD 0 = (fun i : ℕ => a (i+1)) k := by
  cases k with
  | zero => exact x0.symm
  | succ k => exact (termStep k).symm


lemma stepEq (k : ℕ) : (fun i : ℕ => a (i+1)) (k+1) = sInf {m | (fun k m : ℕ => 0 < m ∧ (∀ i ≤ k, a (i+1) ≠ m) ∧ ((Nat.digits 10 (a (k+1))).sum + 1) ∣ m) k m} := by
  rw [termStep,next,head]
  congr 1
  ext m
  simp [memTerms]

lemma greedyLe {k m : ℕ} (h : (fun k m : ℕ => 0 < m ∧ (∀ i ≤ k, a (i+1) ≠ m) ∧ ((Nat.digits 10 (a (k+1))).sum + 1) ∣ m) k m) : (fun i : ℕ => a (i+1)) (k+1) ≤ m := by rw [stepEq]; exact Nat.sInf_le h


lemma lePrefix {i k : ℕ} (h : k ≤ i) : (fun i : ℕ => a (i+1)) k ≤ (fun i : ℕ => (Finset.range (i+1)).sup (fun j : ℕ => a (j+1))) i :=
  Finset.le_sup (f := (fun i : ℕ => a (i+1))) (Finset.mem_range.mpr (by omega))

lemma step (k : ℕ) : (fun k m : ℕ => 0 < m ∧ (∀ i ≤ k, a (i+1) ≠ m) ∧ ((Nat.digits 10 (a (k+1))).sum + 1) ∣ m) k ((fun i : ℕ => a (i+1)) (k+1)) := by
  rw [stepEq]; apply Nat.sInf_mem (s:={m | (fun k m : ℕ => 0 < m ∧ (∀ i ≤ k, a (i+1) ≠ m) ∧ ((Nat.digits 10 (a (k+1))).sum + 1) ∣ m) k m})
  have hd : 0 < (fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) k) := Nat.succ_pos _
  have hle := Nat.le_mul_of_pos_left ((fun i : ℕ => (Finset.range (i+1)).sup (fun j : ℕ => a (j+1))) k+1) hd
  exact ⟨(fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) k)*((fun i : ℕ => (Finset.range (i+1)).sup (fun j : ℕ => a (j+1))) k+1),Nat.mul_pos hd (by omega),
    fun j hj he => by
      have hjle := lePrefix hj
      dsimp only at hjle hle he ⊢
      rw [he] at hjle
      omega,dvd_mul_right _ _⟩

lemma xpos (k : ℕ) : 0 < (fun i : ℕ => a (i+1)) k := by
  cases k with
  | zero => rw [x0]; decide
  | succ k => exact (step k).1

lemma xinj : Function.Injective (fun i : ℕ => a (i+1)) := by
  have before (i j : ℕ) (h : i < j) : (fun i : ℕ => a (i+1)) i ≠ (fun i : ℕ => a (i+1)) j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step j).2.1 i (by omega)
  exact fun i j he => le_antisymm (le_of_not_gt (fun h => before j i h he.symm))
    (le_of_not_gt (fun h => before i j h he))

lemma sum_low {b : ℕ} (hb : b < 10) (u : ℕ) : (fun n : ℕ => (Nat.digits 10 n).sum) (b+10*u) = b+(fun n : ℕ => (Nat.digits 10 n).sum) u := by
  by_cases nz : b ≠ 0 ∨ u ≠ 0
  · simp [Nat.digits_add 10 (by decide) b u hb nz]
  · push Not at nz
    simp [nz.1,nz.2]

lemma splitDigits {k lo hi : ℕ} (h : lo < 10^k) : (fun n : ℕ => (Nat.digits 10 n).sum) (lo + 10^k*hi) = (fun n : ℕ => (Nat.digits 10 n).sum) lo + (fun n : ℕ => (Nat.digits 10 n).sum) hi := by
  induction k generalizing lo hi with
  | zero => simp_all
  | succ k ih =>
    have hl : lo/10 < 10^k := by rw [pow_succ] at h; omega
    have re : lo = lo%10 + 10*(lo/10) := (Nat.mod_add_div _ _).symm
    calc (fun n : ℕ => (Nat.digits 10 n).sum) (lo+10^(k+1)*hi) = (fun n : ℕ => (Nat.digits 10 n).sum) (lo%10 + 10*(lo/10+10^k*hi)) := by congr 1; rw [pow_succ]; nlinarith
         _ = lo%10 + ((fun n : ℕ => (Nat.digits 10 n).sum) (lo/10) + (fun n : ℕ => (Nat.digits 10 n).sum) hi) := by rw [sum_low (Nat.mod_lt _ (by decide)),ih hl]
         _ = (fun n : ℕ => (Nat.digits 10 n).sum) lo + (fun n : ℕ => (Nat.digits 10 n).sum) hi := by
           conv_rhs => rw [re,sum_low (Nat.mod_lt _ (by decide))]
           omega

lemma complement {k u v : ℕ} (h : u+v+1=10^k) : (fun n : ℕ => (Nat.digits 10 n).sum) u + (fun n : ℕ => (Nat.digits 10 n).sum) v = 9*k := by
  induction k generalizing u v with
  | zero => simp_all
  | succ k ih =>
    rw [pow_succ] at h
    have hlow : u%10+v%10 = 9 := by omega
    have hhi : u/10+v/10+1 = 10^k := by omega
    have low (n : ℕ) : (fun n : ℕ => (Nat.digits 10 n).sum) n = n%10+(fun n : ℕ => (Nat.digits 10 n).sum) (n/10) := by
      calc (fun n : ℕ => (Nat.digits 10 n).sum) n = (fun n : ℕ => (Nat.digits 10 n).sum) (n%10+10*(n/10)) := congrArg (fun n : ℕ => (Nat.digits 10 n).sum) (Nat.mod_add_div n 10).symm
           _ = _ := sum_low (Nat.mod_lt _ (by decide)) _
    have := ih hhi
    rw [low u,low v]
    omega

lemma witness_sum {k d : ℕ} (hp : 0 < d) (hd : d ≤ 10^k) : (fun n : ℕ => (Nat.digits 10 n).sum) (d*(10^k-1)) = 9*k := by
  have hten : 0 < 10^k := pow_pos (by decide) _
  have he : d*(10^k-1) = (10^k-d) + 10^k*(d-1) := by
    have h1 := Nat.sub_add_cancel hd
    have h2 := Nat.sub_add_cancel (show 1 ≤ d by omega)
    have h3 := Nat.sub_add_cancel (show 1 ≤ 10^k by omega)
    nlinarith
  rw [he,splitDigits (by omega)]
  exact complement (by omega)

lemma sum_bound {k n : ℕ} (hn : n < 10^k) : (fun n : ℕ => (Nat.digits 10 n).sum) n ≤ 9*k := by
  have h := complement (k:=k) (u:=n) (v:=10^k-n-1) (by omega)
  omega


lemma rep_id (k : ℕ) : 9*(fun k : ℕ => Nat.rec (0 : ℕ) (fun _ v => 1+10*v) k) k+1=10^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 9*(1+10*Nat.rec (0 : ℕ) (fun _ v => 1+10*v) k)+1=10^(k+1)
    rw [pow_succ,← ih]; ring

lemma rep_sum (k : ℕ) : (fun n : ℕ => (Nat.digits 10 n).sum) ((fun k : ℕ => Nat.rec (0 : ℕ) (fun _ v => 1+10*v) k) k)=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Nat.digits 10 (1+10*Nat.rec (0 : ℕ) (fun _ v => 1+10*v) k)).sum = k+1
    have hh := sum_low (b:=1) (by decide) (Nat.rec (0 : ℕ) (fun _ v => 1+10*v) k)
    dsimp only at hh ih
    rw [hh,ih]; omega

lemma rep_pos {k : ℕ} (hk : 0 < k) : 0 < (fun k : ℕ => Nat.rec (0 : ℕ) (fun _ v => 1+10*v) k) k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; simp

lemma exp_bound (k : ℕ) (hk : 2 ≤ k) : 18*k+1 < 10^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

lemma hit_trigger {i d : ℕ} (eq : (fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) i) = d) (absent : ∀ j, (fun i : ℕ => a (i+1)) j ≠ d) : False := by
  have up := greedyLe (k:=i) (m:=d) ⟨by rw [← eq]; exact Nat.succ_pos _,fun j _ => absent j,eq ▸ dvd_refl _⟩
  have hd := (step i).2.2
  dsimp only at eq
  rw [eq] at hd
  exact absent (i+1) (le_antisymm up (Nat.le_of_dvd (xpos _) hd))

lemma powers_ten_occur (t : ℕ) (ht : 2 ≤ t) : ∃ i, (fun i : ℕ => a (i+1)) i = 10^t := by
  by_contra! absent
  let k : ℕ := Nat.rec (0 : ℕ) (fun _ v => 1+10*v) t
  have hvalue : 9*k+1=10^t := rep_id _
  have kbig : 2 ≤ k := by
    have h : 10^2 ≤ 10^t := Nat.pow_le_pow_right (by decide) ht
    norm_num at h
    omega
  have scale := exp_bound k kbig
  have forbidden {i : ℕ} (eq : (fun n : ℕ => (Nat.digits 10 n).sum) ((fun i : ℕ => a (i+1)) i) = 9*k) : False :=
    hit_trigger (i:=i) (d:=10^t) (by exact (congrArg (·+1) eq).trans hvalue) absent
  have limited {i : ℕ} (bound : (fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) i) ≤ 18*k+1) : (fun i : ℕ => a (i+1)) (i+1) < 10^(2*k) := by
    let d := (fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) i)
    have dp : 0 < d := Nat.succ_pos _
    have lt : d < 10^k := lt_of_le_of_lt bound scale
    have ten : 1 < 10^k := by omega
    let v := d*(10^k-1)
    have sumv : (fun n : ℕ => (Nat.digits 10 n).sum) v = 9*k := witness_sum dp lt.le
    have up := greedyLe (k:=i) (m:=v) ⟨Nat.mul_pos dp (by omega),
      fun j _ he => forbidden (he ▸ sumv), dvd_mul_right _ _⟩
    have hlt : v < 10^k*10^k := Nat.mul_lt_mul_of_lt_of_lt lt (by omega)
    rw [two_mul,pow_add]; exact up.trans_lt hlt
  have Dbound (i : ℕ) : (fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) i) ≤ 18*k+1 := by
    induction i with
    | zero => rw [x0]; change 2 ≤ _; omega
    | succ i ih => have h := sum_bound (limited ih); dsimp only at h ⊢; omega
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 xinj.nat_tendsto_atTop) (10^(2*k)))
  exact (limited (Dbound N)).not_ge (hN (N+1) (by omega))

lemma sum_shift {r : ℕ} (hr : 0 < r) (j : ℕ) : (fun n : ℕ => (Nat.digits 10 n).sum) (10^j*r)=(fun n : ℕ => (Nat.digits 10 n).sum) r := by
  simp [Nat.digits_base_pow_mul (by decide : 1 < 10) hr]

private lemma timesOfLarge {r : ℕ} (hr : 0 < r) (all : ∀ t, 2 ≤ t → ∃ j, (fun i : ℕ => a (i+1)) j = 10^t*r)
    (N : ℕ) : ∃ j ≥ N, (fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) j) = (fun n : ℕ => (Nat.digits 10 n).sum) r+1 := by
  let t := (fun i : ℕ => (Finset.range (i+1)).sup (fun j : ℕ => a (j+1))) N+2
  obtain ⟨j,hj⟩ := all t (by dsimp [t]; omega)
  have p : t < 10^t := Nat.lt_pow_self (by decide)
  have hle := Nat.le_mul_of_pos_right (10^t) hr
  refine ⟨j,?_,by rw [hj]; exact congrArg (·+1) (sum_shift hr _)⟩
  by_contra! h
  have := lePrefix (i:=N) h.le
  have less : (fun i : ℕ => (Finset.range (i+1)).sup (fun j : ℕ => a (j+1))) N < t := by dsimp [t]; omega
  omega

lemma occurs_of_frequent {d m : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hits : ∀ N, ∃ j ≥ N, (fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) j)=d) : ∃ i, (fun i : ℕ => a (i+1)) i=m := by
  by_contra! missing
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 xinj.nat_tendsto_atTop) (m+1))
  obtain ⟨j,hj,he⟩ := hits N
  dsimp only at he
  have up := greedyLe (k:=j) (m:=m) ⟨hm,fun i _ => missing i,he ▸ hd⟩
  have := hN (j+1) (by omega)
  dsimp only at up this
  omega

lemma all_pos (m : ℕ) (hm : 0 < m) : ∃ i, (fun i : ℕ => a (i+1)) i=m := by
  have two : ∀ n, 0 < n → 2 ∣ n → ∃ i, (fun i : ℕ => a (i+1)) i=n := by
    intro n hn h2
    apply occurs_of_frequent hn h2
    exact timesOfLarge (r:=1) (by decide) (by simpa using powers_ten_occur)
  by_cases h : m=1
  · exact ⟨0,x0.trans h.symm⟩
  have rp := rep_pos (show 0 < m-1 by omega)
  apply occurs_of_frequent hm (dvd_refl _)
  intro N
  obtain ⟨j,hj,he⟩ := timesOfLarge (r:=(fun k : ℕ => Nat.rec (0 : ℕ) (fun _ v => 1+10*v) k) (m-1)) rp (fun t ht => two _ (Nat.mul_pos (by positivity) rp) (by
    apply dvd_mul_of_dvd_left _ _
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    rw [pow_succ]; exact dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _)) N
  exact ⟨j,hj,by rw [he,rep_sum]; omega⟩

end OMA.T81Permutation

open OMA.T81Permutation OMA.S_oeis_a380494 in
lemma OMA.T81Permutation.bijective : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i from hi)
    exact xpos _
  · intro i hi j hj e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i from hi)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j from hj)
    exact congrArg (·+1) (xinj e)
  · intro m hm
    obtain ⟨i,hi⟩ := all_pos m (show 1 ≤ m from hm)
    exact ⟨i+1,by simp,hi⟩

/-!
A finite closed set of decimal drivers excludes larger primes until a chosen
smaller prime occurs. The witness idea credits board note #796624 by Brean0.
-/

namespace OMA.T81SolDrivers

open OMA.S_oeis_a380494


private lemma next_candidates_nonempty (xs : List ℕ) :
    {x : ℕ | 0 < x ∧ x ∉ xs ∧ (fun x : ℕ => (Nat.digits 10 x).sum + 1) (xs.headD 0) ∣ x}.Nonempty := by
  let d := (fun x : ℕ => (Nat.digits 10 x).sum + 1) (xs.headD 0)
  refine ⟨d * (xs.sum + 1), Nat.mul_pos (by simp [d]) (by omega), ?_, dvd_mul_right _ _⟩
  intro h
  have hsum := List.le_sum_of_mem h
  have hl : xs.sum + 1 ≤ d * (xs.sum + 1) := by
    simpa using Nat.mul_le_mul_right (xs.sum + 1) (show 1 ≤ d by simp [d])
  omega

lemma next_spec (xs : List ℕ) :
    0 < next xs ∧ next xs ∉ xs ∧ (fun x : ℕ => (Nat.digits 10 x).sum + 1) (xs.headD 0) ∣ next xs :=
  Nat.sInf_mem (next_candidates_nonempty xs)

lemma next_le {xs : List ℕ} {b : ℕ} (hb : 0 < b) (hu : b ∉ xs)
    (hd : (fun x : ℕ => (Nat.digits 10 x).sum + 1) (xs.headD 0) ∣ b) : next xs ≤ b :=
  Nat.sInf_le ⟨hb, hu, hd⟩

lemma next_eq_driver {xs : List ℕ} (h : (fun x : ℕ => (Nat.digits 10 x).sum + 1) (xs.headD 0) ∉ xs) :
    next xs = (fun x : ℕ => (Nat.digits 10 x).sum + 1) (xs.headD 0) :=
  le_antisymm (next_le (by simp) h (dvd_refl _))
    (Nat.le_of_dvd (next_spec xs).1 (next_spec xs).2.2)

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma head_terms_eq_a (k : ℕ) : (terms k).headD 0 = a (k + 1) := by
  simp only [a, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, terms, List.reverse_cons]
  rw [List.getD_append _ _ _ _ (by simp [terms_length])]
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms, List.headD_cons, List.reverse_cons, List.getD_append_right]
    · simp [terms_length]
    · simp [terms_length]

lemma mem_terms_iff {b k : ℕ} :
    b ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k + 1 ∧ a j = b := by
  induction k with
  | zero =>
    have h : a 1 = 1 := (head_terms_eq_a 0).symm
    constructor
    · intro hmem
      refine ⟨1, le_rfl, le_rfl, h.trans ?_⟩
      simpa [terms, eq_comm] using hmem
    · rintro ⟨j, low, hi, hv⟩
      have hje : j = 1 := by omega
      subst j
      simpa [terms, h, eq_comm] using hv
  | succ k ih =>
    rw [terms, List.mem_cons, ih]
    have hh : a (k + 1 + 1) = next (terms k) := by
      rw [← head_terms_eq_a]
      rfl
    constructor
    · rintro (rfl | ⟨j, hj, hle, hval⟩)
      · exact ⟨k + 1 + 1, by omega, by omega, hh⟩
      · exact ⟨j, hj, by omega, hval⟩
    · rintro ⟨j, hj, hle, hval⟩
      by_cases hj' : j ≤ k + 1
      · exact Or.inr ⟨j, hj, hj', hval⟩
      · have he : j = k + 1 + 1 := by omega
        exact Or.inl (hval.symm.trans (he ▸ hh))

private lemma terms_head_pos (k : ℕ) : 0 < (terms k).headD 0 := by
  cases k with
  | zero => decide
  | succ k => exact (next_spec (terms k)).1

private lemma driver_head_gt_one (k : ℕ) : 1 < (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms k).headD 0) := by
  have hp := terms_head_pos k
  by_contra! hd
  suffices hs : (Nat.digits 10 ((terms k).headD 0)).sum = 0 by
    have hz : (terms k).headD 0 = 0 := by
      rw [← Nat.ofDigits_digits 10 ((terms k).headD 0)]
      have hl : ∀ x ∈ Nat.digits 10 ((terms k).headD 0), x = 0 :=
        (List.sum_eq_zero_iff.mp hs)
      generalize Nat.digits 10 ((terms k).headD 0) = xs at hl ⊢
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp [Nat.ofDigits, hl x (by simp), ih (fun y hy => hl y (by simp [hy]))]
    omega
  exact Nat.eq_zero_of_le_zero (by simpa using hd)

/-- Once a value with driver p lies in the strict past, p is used. -/
lemma used_driver_of_old {b p k : ℕ} (hb : b ∈ terms k)
    (hbp : (fun x : ℕ => (Nat.digits 10 x).sum + 1) b = p) (hold : b ≠ (terms k).headD 0) : p ∈ terms k := by
  induction k with
  | zero =>
    simp [terms] at hb hold
    exact (hold hb).elim
  | succ k ih =>
    have hnew : b ≠ next (terms k) := hold
    rw [terms, List.mem_cons] at hb ⊢
    have hb' := hb.resolve_left hnew
    by_cases he : b = (terms k).headD 0
    · by_cases hp : p ∈ terms k
      · exact Or.inr hp
      · left
        have hdriver : (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms k).headD 0) = p := he ▸ hbp
        exact (next_eq_driver (hdriver ▸ hp)).trans hdriver |>.symm
    · exact Or.inr (ih hb' he)

/-- An unused p supplies an upper bound for the next term through any
positive multiple of the current driver whose driver is p. -/
lemma next_le_of_missing_driver {p k b : ℕ} (hp : p ∉ terms k)
    (hd : (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms k).headD 0) ≠ p) (hb : 0 < b)
    (hm : (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms k).headD 0) ∣ b) (hbp : (fun x : ℕ => (Nat.digits 10 x).sum + 1) b = p) :
    next (terms k) ≤ b := by
  refine next_le hb ?_ hm
  intro hu
  apply hp (used_driver_of_old hu hbp ?_)
  intro he
  exact hd (he ▸ hbp)

/-- A closed set contains every current driver as long as p has not occurred.
The transition at driver p immediately inserts p. -/
lemma driver_in_closed_set {p : ℕ} {good : ℕ → Prop} (hstart : good 2)
    (hclose : ∀ d, good d → d ≠ p → ∃ b, 0 < b ∧ d ∣ b ∧ (fun x : ℕ => (Nat.digits 10 x).sum + 1) b = p ∧
      (∀ y, 0 < y → y ≤ b → d ∣ y → good ((fun x : ℕ => (Nat.digits 10 x).sum + 1) y))) :
    ∀ k, p ∉ terms k → good ((fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms k).headD 0)) := by
  intro k
  induction k with
  | zero =>
    intro _
    change good ((fun x : ℕ => (Nat.digits 10 x).sum + 1) 1)
    rwa [show (fun x : ℕ => (Nat.digits 10 x).sum + 1) 1 = 2 by decide]
  | succ k ih =>
    intro hp
    rw [terms, List.mem_cons, not_or] at hp
    have hd : (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms k).headD 0) ≠ p := by
      intro he
      exact hp.1 (he.symm.trans (next_eq_driver (he ▸ hp.2)).symm)
    obtain ⟨b, hb, hdiv, hbp, hbound⟩ := hclose _ (ih hp.2) hd
    have hs := next_spec (terms k)
    exact hbound _ hs.1 (next_le_of_missing_driver hp.2 hd hb hdiv hbp) hs.2.2

/-- A particular prime excluded from the driver invariant must come after p. -/
lemma prime_preceded_if_driver_excluded {p q : ℕ} {good : ℕ → Prop}
    (hinvariant : ∀ k, p ∉ terms k → good ((fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms k).headD 0)))
    (hbad : ¬good q) (hq : q.Prime) {n : ℕ} (hn : 1 ≤ n) (hval : a n = q) :
    ∃ j, 1 ≤ j ∧ j < n ∧ a j = p := by
  rcases n with _ | (_ | k)
  · omega
  · have h : a 1 = 1 := (head_terms_eq_a 0).symm
    exact False.elim (hq.ne_one (hval.symm.trans h))
  · suffices hp : p ∈ terms k by
      obtain ⟨j, hj, hj', hja⟩ := mem_terms_iff.mp hp
      exact ⟨j, hj, by omega, hja⟩
    by_contra hp
    have hgood := hinvariant k hp
    have he : a (k + 2) = next (terms k) := (head_terms_eq_a (k + 1)).symm
    have hdvd : (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms k).headD 0) ∣ q := by
      rw [← hval, he]
      exact (next_spec _).2.2
    have hdriver : (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms k).headD 0) = q :=
      ((Nat.dvd_prime hq).mp hdvd).resolve_left (ne_of_gt (driver_head_gt_one k))
    exact hbad (hdriver ▸ hgood)

/-- If the closed set excludes every prime above p, then p must precede
each larger prime that occurs, independently of any computed prefix. -/
lemma prime_order_of_closed_drivers {p : ℕ} {good : ℕ → Prop} (hstart : good 2)
    (hclose : ∀ d, good d → d ≠ p → ∃ b, 0 < b ∧ d ∣ b ∧ (fun x : ℕ => (Nat.digits 10 x).sum + 1) b = p ∧
      (∀ y, 0 < y → y ≤ b → d ∣ y → good ((fun x : ℕ => (Nat.digits 10 x).sum + 1) y)))
    (hexclude : ∀ q, p < q → q.Prime → ¬ good q) :
    ∀ n, 1 ≤ n → p < a n → (a n).Prime → ∃ j, 1 ≤ j ∧ j < n ∧ a j = p := by
  intro n hn hlt hprime
  exact prime_preceded_if_driver_excluded (driver_in_closed_set hstart hclose)
    (hexclude _ hlt hprime) hprime hn rfl

end OMA.T81SolDrivers

/-! Digit-complement arithmetic adapted from the base-general proof by Brean0,
research/a380494-permutation/BaseGeneral.lean at fa5975ff7525f97c42891bc02e9be46a46529508.
The bounded-driver argument below yields a sharper inversion gap for p congruent to one modulo nine. -/
namespace OMA.T81Gap
open OMA.S_oeis_a380494 OMA.T81SolDrivers
lemma barrier {k h : ℕ} (hk : 0 < k) (hh : h ≤ k)
    (hcap : 9*k+1+9*h ≤ 10^h) :
    ∀ i, 9*k+1 ∉ terms i → 0 < (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms i).headD 0) ∧
      (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms i).headD 0) ≤ 9*k+1+9*h := by
  apply driver_in_closed_set (good := fun d => 0<d ∧ d≤9*k+1+9*h)
  · constructor <;> omega
  · intro d hd _
    have hdPow : d≤10^h := hd.2.trans hcap
    have hdBig : d≤10^k := hdPow.trans (Nat.pow_le_pow_right (by decide) hh)
    have hten : 1<(10:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    refine ⟨d*(10^k-1), Nat.mul_pos hd.1 (by omega), dvd_mul_right _ _, ?_, ?_⟩
    · have z := OMA.T81Permutation.witness_sum (k:=k) hd.1 hdBig
      change (fun x : ℕ => (Nat.digits 10 x).sum) (d*(10^k-1)) + 1 = _
      omega
    · intro y _ hy _
      have hlarge : y<10^(h+k) := by
        rw [pow_add]
        exact lt_of_le_of_lt hy ((Nat.mul_lt_mul_of_pos_left (by omega : 10^k-1<10^k) hd.1).trans_le (Nat.mul_le_mul_right _ hdPow))
      have ht := OMA.T81Permutation.sum_bound hlarge
      change 0 < (fun x : ℕ => (Nat.digits 10 x).sum) y+1 ∧ (fun x : ℕ => (Nat.digits 10 x).sum) y+1 ≤ _
      constructor <;> omega

private lemma exp_bound {k : ℕ} (hk : 2≤k) : 18*k+1 ≤ 10^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

lemma logarithmic_barrier {k : ℕ} (hk : 2≤k) (i : ℕ)
    (hmiss : 9*k+1 ∉ terms i) :
    (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms i).headD 0) ≤ 9*k+1 + 9*(Nat.log 10 (9*k+1)+2) := by
  let h := Nat.log 10 (9*k+1)+2
  have total : 9*k+1 + 9*(min k h) ≤ 10^(min k h) := by
    rcases le_total k h with hsmall|hlarge
    · rw [min_eq_left hsmall]
      have hw := exp_bound hk
      omega
    · rw [min_eq_right hlarge]
      have hl := Nat.lt_pow_succ_log_self (by decide : 1<10) (9*k+1)
      have hj : ∀ t : ℕ, t+2 ≤ 10^(t+1) := by
        intro t; induction t with
        | zero => decide
        | succ t ih => rw [pow_succ _ (t+1)]; omega
      have he := hj (Nat.log 10 (9*k+1))
      change 9*k+1+9*(Nat.log 10 (9*k+1)+2) ≤ 10^((Nat.log 10 (9*k+1)+1)+1)
      rw [pow_succ]; omega
  have hz := (barrier (by omega : 0<k) (min_le_left k h) total i hmiss).2
  exact hz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right k h)) _)

lemma no_far_inversion {k q n : ℕ} (hk : 2≤k) (hq : q.Prime)
    (hgap : 9*k+1 + 9*(Nat.log 10 (9*k+1)+2) < q)
    (hn : 1≤n) (ha : a n=q) :
    ∃ j, 1≤j ∧ j<n ∧ a j=9*k+1 := by
  apply prime_preceded_if_driver_excluded
    (good:=fun d=> d≤9*k+1+9*(Nat.log 10 (9*k+1)+2)) (p:=9*k+1) (q:=q)
    (fun i hi => logarithmic_barrier hk i hi) (by omega) hq hn ha

end OMA.T81Gap

namespace OMA.T81Prefix
open OMA.S_oeis_a380494
private lemma next_exact (xs : List ℕ) (m : ℕ) (hm : 0 < m)
    (hmem : m ∉ xs) (hd : (Nat.digits 10 (xs.headD 0)).sum + 1 ∣ m)
    (hsmall : ∀ b : Fin m, 0 < b.val → (Nat.digits 10 (xs.headD 0)).sum + 1 ∣ b.val → b.val ∈ xs) :
    next xs = m := by
  have upper : next xs ≤ m := Nat.sInf_le ⟨hm,hmem,hd⟩
  have nonempty : {x : ℕ | 0 < x ∧ x ∉ xs ∧ (Nat.digits 10 (xs.headD 0)).sum+1 ∣ x}.Nonempty := ⟨m,hm,hmem,hd⟩
  have spec : 0 < next xs ∧ next xs ∉ xs ∧ (Nat.digits 10 (xs.headD 0)).sum+1 ∣ next xs := Nat.sInf_mem nonempty
  apply le_antisymm upper
  by_contra hn
  have hlt : next xs < m := by omega
  exact spec.2.1 (hsmall ⟨next xs,hlt⟩ spec.1 spec.2.2)

private lemma prefix_0 : terms 0 = [1] := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_1 : terms 1 = [2, 1] := by
  rw [terms, prefix_0]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_2 : terms 2 = [3, 2, 1] := by
  rw [terms, prefix_1]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_3 : terms 3 = [4, 3, 2, 1] := by
  rw [terms, prefix_2]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_4 : terms 4 = [5, 4, 3, 2, 1] := by
  rw [terms, prefix_3]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_5 : terms 5 = [6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_4]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_6 : terms 6 = [7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_5]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_7 : terms 7 = [8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_6]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_8 : terms 8 = [9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_7]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_9 : terms 9 = [10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_8]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_10 : terms 10 = [12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_9]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_11 : terms 11 = [16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_10]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_12 : terms 12 = [24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_11]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_13 : terms 13 = [14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_12]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_14 : terms 14 = [18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_13]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_15 : terms 15 = [20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_14]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_16 : terms 16 = [15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_15]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_17 : terms 17 = [21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_16]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_18 : terms 18 = [28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_17]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_19 : terms 19 = [11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_18]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_20 : terms 20 = [27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_19]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_21 : terms 21 = [30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_20]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_22 : terms 22 = [32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_21]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_23 : terms 23 = [36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_22]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_24 : terms 24 = [40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_23]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_25 : terms 25 = [25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_24]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_26 : terms 26 = [48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_25]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_27 : terms 27 = [13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_26]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_28 : terms 28 = [35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_27]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_29 : terms 29 = [45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_28]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_30 : terms 30 = [50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_29]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_31 : terms 31 = [42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_30]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_32 : terms 32 = [49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_31]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_33 : terms 33 = [56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_32]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_34 : terms 34 = [60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_33]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_35 : terms 35 = [63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_34]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_36 : terms 36 = [70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_35]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_37 : terms 37 = [64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_36]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_38 : terms 38 = [22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_37]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_39 : terms 39 = [55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_38]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_40 : terms 40 = [33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_39]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_41 : terms 41 = [77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_40]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_42 : terms 42 = [75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_41]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_43 : terms 43 = [26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_42]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_44 : terms 44 = [54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_43]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_45 : terms 45 = [80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_44]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_46 : terms 46 = [72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_45]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_47 : terms 47 = [90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_46]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_48 : terms 48 = [100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_47]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_49 : terms 49 = [34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_48]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_50 : terms 50 = [88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_49]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_51 : terms 51 = [17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_50]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_52 : terms 52 = [81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_51]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_53 : terms 53 = [110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_52]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_54 : terms 54 = [39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_53]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_55 : terms 55 = [52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_54]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_56 : terms 56 = [96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_55]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_57 : terms 57 = [112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_56]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_58 : terms 58 = [65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_57]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_59 : terms 59 = [84, 65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_58]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_60 : terms 60 = [78, 84, 65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_59]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_61 : terms 61 = [128, 78, 84, 65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_60]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_62 : terms 62 = [108, 128, 78, 84, 65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_61]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_63 : terms 63 = [120, 108, 128, 78, 84, 65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_62]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_64 : terms 64 = [44, 120, 108, 128, 78, 84, 65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_63]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_65 : terms 65 = [99, 44, 120, 108, 128, 78, 84, 65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_64]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_66 : terms 66 = [19, 99, 44, 120, 108, 128, 78, 84, 65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_65]
  congr 1
  apply next_exact <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma prefix_67 : terms 67 = [66, 19, 99, 44, 120, 108, 128, 78, 84, 65, 112, 96, 52, 39, 110, 81, 17, 88, 34, 100, 90, 72, 80, 54, 26, 75, 77, 33, 55, 22, 64, 70, 63, 60, 56, 49, 42, 50, 45, 35, 13, 48, 25, 40, 36, 32, 30, 27, 11, 28, 21, 15, 20, 18, 14, 24, 16, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [terms, prefix_66]
  congr 1
  apply next_exact <;> decide +kernel

private lemma prefix_stable {k n m : ℕ} (hkn : k ≤ n) (hm : m < k+1) :
    (terms n).reverse.getD m 0 = (terms k).reverse.getD m 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    simp [OMA.T81Permutation.terms_length]; omega

private lemma prefix_value (n : ℕ) (hn : 1 ≤ n) (hnmax : n ≤ 67) :
    a n = ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 14, 18, 20, 15, 21, 28, 11, 27, 30, 32, 36, 40, 25, 48, 13, 35, 45, 50, 42, 49, 56, 60, 63, 70, 64, 22, 55, 33, 77, 75, 26, 54, 80, 72, 90, 100, 34, 88, 17, 81, 110, 39, 52, 96, 112, 65, 84, 78, 128, 108, 120, 44, 99, 19, 66] : List ℕ).getD (n-1) 0 := by
  rw [a,if_neg (by omega), ← prefix_stable (k:=n) (n:=67) (m:=n-1) (by omega) (by omega), prefix_67]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private lemma prefix_prime_table :
  ∀ p : Fin 20, p.val.Prime → ∃ j : Fin 68, 0 < j.val ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 14, 18, 20, 15, 21, 28, 11, 27, 30, 32, 36, 40, 25, 48, 13, 35, 45, 50, 42, 49, 56, 60, 63, 70, 64, 22, 55, 33, 77, 75, 26, 54, 80, 72, 90, 100, 34, 88, 17, 81, 110, 39, 52, 96, 112, 65, 84, 78, 128, 108, 120, 44, 99, 19, 66] : List ℕ).getD (j.val-1) 0 = p.val ∧
    ∀ n : Fin 68, 0 < n.val → n.val < j.val →
      (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 14, 18, 20, 15, 21, 28, 11, 27, 30, 32, 36, 40, 25, 48, 13, 35, 45, 50, 42, 49, 56, 60, 63, 70, 64, 22, 55, 33, 77, 75, 26, 54, 80, 72, 90, 100, 34, 88, 17, 81, 110, 39, 52, 96, 112, 65, 84, 78, 128, 108, 120, 44, 99, 19, 66] : List ℕ).getD (n.val-1) 0).Prime →
      ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 14, 18, 20, 15, 21, 28, 11, 27, 30, 32, 36, 40, 25, 48, 13, 35, 45, 50, 42, 49, 56, 60, 63, 70, 64, 22, 55, 33, 77, 75, 26, 54, 80, 72, 90, 100, 34, 88, 17, 81, 110, 39, 52, 96, 112, 65, 84, 78, 128, 108, 120, 44, 99, 19, 66] : List ℕ).getD (n.val-1) 0 ≤ p.val := by
  decide +kernel

lemma small_prime_precedes {p q n : ℕ} (hp : p.Prime) (hB : p ≤ 19)
    (hq : q.Prime) (hpq : p < q) (hn : 1 ≤ n) (ha : a n = q) :
    ∃ j, 1 ≤ j ∧ j < n ∧ a j = p := by
  obtain ⟨j,hj,hval,hprior⟩ := prefix_prime_table ⟨p,by omega⟩ hp
  have hji : j.val ≤ 67 := by have := j.isLt; omega
  have haj : a j.val = p := by rw [prefix_value _ hj hji]; exact hval
  refine ⟨j.val,hj,?_,haj⟩
  by_contra h
  have hnj : n ≤ j.val := by omega
  by_cases heq : n = j.val
  · rw [heq,haj] at ha; omega
  have hnlt : n < j.val := by omega
  have hnmax : n ≤ 67 := by omega
  have hv := prefix_value n hn hnmax
  have hprime : (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 14, 18, 20, 15, 21, 28, 11, 27, 30, 32, 36, 40, 25, 48, 13, 35, 45, 50, 42, 49, 56, 60, 63, 70, 64, 22, 55, 33, 77, 75, 26, 54, 80, 72, 90, 100, 34, 88, 17, 81, 110, 39, 52, 96, 112, 65, 84, 78, 128, 108, 120, 44, 99, 19, 66] : List ℕ).getD (n-1) 0).Prime := by rw [← hv,ha]; exact hq
  have := hprior ⟨n,by omega⟩ hn hnlt hprime
  dsimp only at this
  rw [← hv,ha] at this
  omega

end OMA.T81Prefix

namespace OMA.T81LunaArithmetic


private lemma digitSum_div_mod (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn), List.sum_cons]

lemma leastWithDigitSum_digit_step (s d : ℕ) (hd : d < 10) :
    (fun s : ℕ => (s % 9 + 1) * 10 ^ (s / 9) - 1) (d + s) ≤ 10 * (fun s : ℕ => (s % 9 + 1) * 10 ^ (s / 9) - 1) s + d := by
  dsimp only
  have hq : s = 9 * (s / 9) + s % 9 := by
    have hh := Nat.mod_add_div s 9
    omega
  have hr : s % 9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases r : s % 9 <;> interval_cases d
  all_goals rw [hq]
  all_goals norm_num [Nat.add_mod, Nat.add_div]
  all_goals omega

lemma leastWithDigitSum_le (n : ℕ) :
    (fun s : ℕ => (s % 9 + 1) * 10 ^ (s / 9) - 1) ((Nat.digits 10 n).sum) ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    · have hd := digitSum_div_mod n
      have hlt : n / 10 < n := by omega
      have ih' := ih (n / 10) hlt
      have hstep := leastWithDigitSum_digit_step ((Nat.digits 10 (n / 10)).sum) (n % 10)
        (Nat.mod_lt _ (by decide : 0 < 10))
      rw [hd]
      calc
        (fun s : ℕ => (s % 9 + 1) * 10 ^ (s / 9) - 1) (n % 10 + (Nat.digits 10 (n / 10)).sum)
            ≤ 10 * (fun s : ℕ => (s % 9 + 1) * 10 ^ (s / 9) - 1) ((Nat.digits 10 (n / 10)).sum) + n % 10 := hstep
        _ ≤ 10 * (n / 10) + n % 10 := Nat.add_le_add_right (Nat.mul_le_mul_left 10 ih') _
        _ = n := Nat.div_add_mod n 10
end OMA.T81LunaArithmetic

namespace OMA.T81Witness
open OMA.S_oeis_a380494 OMA.T81SolDrivers

lemma adjusted_complement {d m k : ℕ} (hd : 0 < d) (hm : 0 < m) (hle : d*m ≤ 10^k) :
    (Nat.digits 10 (d*(10^k-m))).sum + (Nat.digits 10 (d*m-1)).sum =
      (Nat.digits 10 (d-1)).sum + 9*k := by
  have hmle : m ≤ 10^k := (Nat.le_mul_of_pos_left m hd).trans hle
  have hdm : 0 < d*m := Nat.mul_pos hd hm
  have eq : d*(10^k-m) = (10^k-d*m)+10^k*(d-1) := by
    have h0 := Nat.sub_add_cancel hmle
    have h1 := Nat.sub_add_cancel hle
    have h2 := Nat.sub_add_cancel (show 1 ≤ d by omega)
    nlinarith
  have hsplit := OMA.T81Permutation.splitDigits (lo:=10^k-d*m) (hi:=d-1) (k:=k) (show 10^k-d*m < 10^k by omega)
  have hcomp := OMA.T81Permutation.complement (k:=k) (u:=10^k-d*m) (v:=d*m-1) (by omega)
  dsimp only at hsplit hcomp
  rw [eq,hsplit]; omega

lemma surviving_driver {p q i : ℕ} (hp : 10 < p) (hpq : p < q) (hmiss : p ∉ terms i)
    (htr : (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms i).headD 0)=q) :
    let d := (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms (i-1)).headD 0)
    ∀ m k : ℕ, 0 < m → m ≤ 9 → m < 10^k → d*m ≤ 10^k →
      (Nat.digits 10 (d-1)).sum + 9*k = p-1 + (Nat.digits 10 (d*m-1)).sum →
      ((q-1)%9+1)*10^((q-1)/9)-1 < d*(10^k-m) := by
  cases i with
  | zero =>
    have ht : (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms 0).headD 0)=2 := by decide
    omega
  | succ i =>
    let d := (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms i).headD 0)
    change ∀ m k : ℕ, 0 < m → m ≤ 9 → m < 10^k → d*m ≤ 10^k → _ → _ < d*(10^k-m)
    have hm0 := hmiss
    rw [terms,List.mem_cons,not_or] at hm0
    have hd : d≠p := by
      intro e
      have hu : (fun x : ℕ => (Nat.digits 10 x).sum + 1) ((terms i).headD 0) ∉ terms i := by
        change d ∉ terms i
        rw [e]
        exact hm0.2
      exact hm0.1 ((next_eq_driver hu).trans e).symm
    change (fun x : ℕ => (Nat.digits 10 x).sum + 1) (next (terms i))=q at htr
    intro m k hm _ hlt hle he
    change (Nat.digits 10 (d-1)).sum + 9*k = p-1 + (Nat.digits 10 (d*m-1)).sum at he
    have hdpos : 0 < d := Nat.succ_pos _
    have hc := adjusted_complement hdpos hm hle
    have hbp : (fun x : ℕ => (Nat.digits 10 x).sum + 1) (d*(10^k-m))=p := by
      change (Nat.digits 10 (d*(10^k-m))).sum+1=p
      omega
    have hy := next_le_of_missing_driver hm0.2 hd (Nat.mul_pos hdpos (by omega : 0 < 10^k-m)) (dvd_mul_right d _) hbp
    have hy' : next (terms i)<d*(10^k-m) := lt_of_le_of_ne hy (fun eq => by rw [eq,hbp] at htr; omega)
    have hl := OMA.T81LunaArithmetic.leastWithDigitSum_le (next (terms i))
    have hs : (Nat.digits 10 (next (terms i))).sum=q-1 := by
      change (Nat.digits 10 (next (terms i))).sum+1=q at htr
      omega
    rw [hs] at hl
    exact lt_of_le_of_lt hl hy'
end OMA.T81Witness

namespace OMA.R_oeis_a380494_R2
open OMA.S_oeis_a380494 OMA.T81SolDrivers

/-- Adjacent primes after the initial decimal prefix, with the smaller prime
one modulo nine. Only consecutive pairs within the explicit gap remain. -/
def H1 : Prop :=
  ∀ p q i : ℕ, 19 < p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → p % 9 = 1 →
    q ≤ p + 9 * (Nat.log 10 p + 2) →
    (Nat.digits 10 ((terms i).headD 0)).sum + 1 = q →
    ∃ b ∈ terms i, (Nat.digits 10 b).sum + 1 = p ∧ b ≠ (terms i).headD 0

/-- For the other residue classes, compare the digit-sum triggers of adjacent
primes whose incoming driver survives the decimal complement test. -/
def H2 : Prop :=
  ∀ p q i : ℕ, 19 < p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → p % 9 ≠ 1 →
    (Nat.digits 10 ((terms i).headD 0)).sum + 1 = q →
    (let d := (Nat.digits 10 ((terms (i-1)).headD 0)).sum + 1
     ∀ m k : ℕ, 0 < m → m ≤ 9 → m < 10^k → d*m ≤ 10^k →
       (Nat.digits 10 (d-1)).sum + 9*k = p-1 + (Nat.digits 10 (d*m-1)).sum →
       ((q-1)%9+1)*10^((q-1)/9)-1 < d*(10^k-m)) →
    ∃ b ∈ terms i, (Nat.digits 10 b).sum + 1 = p ∧ b ≠ (terms i).headD 0

section

private lemma precede_adjacent (h1 : H1) (h2 : H2) {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hadj : ∀ r : ℕ, p<r → r<q → ¬r.Prime) (hn : 1≤n) (ha : a n=q) :
    ∃ j, 1≤j ∧ j<n ∧ a j=p := by
  by_cases hsmall : p ≤ 19
  · exact OMA.T81Prefix.small_prime_precedes hp hsmall hq hpq hn ha
  have hten : 19 < p := by omega
  by_cases hres : p%9=1
  · by_cases hg : q≤p+9*(Nat.log 10 p+2)
    · apply prime_preceded_if_driver_excluded (p:=p) (q:=q) (good:=fun d=>d≠q) _ (by simp) hq hn ha
      intro i hmiss he
      obtain ⟨b,hb,hbp,hprev⟩ := h1 p q i hten hp hq hpq hadj hres hg he
      exact hmiss (used_driver_of_old hb hbp hprev)
    · have he : p=9*(p/9)+1 := by omega
      have hk : 2≤p/9 := by omega
      obtain ⟨j,hj,hjn,hval⟩ := OMA.T81Gap.no_far_inversion hk hq (by rw [←he]; exact Nat.lt_of_not_ge hg) hn ha
      exact ⟨j,hj,hjn,hval.trans he.symm⟩
  · apply prime_preceded_if_driver_excluded (p:=p) (q:=q) (good:=fun d=>d≠q) _ (by simp) hq hn ha
    intro i hmiss he
    obtain ⟨b,hb,hbp,hprev⟩ := h2 p q i hten hp hq hpq hadj hres he (OMA.T81Witness.surviving_driver (by omega) hpq hmiss he)
    exact hmiss (used_driver_of_old hb hbp hprev)

private lemma prime_precedence (h1 : H1) (h2 : H2) {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p<q) (hn : 1≤n) (ha : a n=q) :
    ∃ j, 1≤j ∧ j<n ∧ a j=p := by
  generalize he : q-p = gap
  induction gap using Nat.strong_induction_on generalizing p q n with
  | h k ih =>
    by_cases mid : ∃ r : ℕ, p<r ∧ r<q ∧ r.Prime
    · obtain ⟨r,hpr,hrq,hr⟩ := mid
      obtain ⟨j,hj,hjn,hval⟩ := ih (q-r) (by omega) hr hq hrq hn ha rfl
      obtain ⟨i,hi,hij,hval'⟩ := ih (r-p) (by omega) hp hr hpr hj hval rfl
      exact ⟨i,hi,lt_trans hij hjn,hval'⟩
    · exact precede_adjacent h1 h2 hp hq hpq (fun r hpr hrq hr => mid ⟨r,hpr,hrq,hr⟩) hn ha

lemma ordered_of_triggers (h1 : H1) (h2 : H2)
    (hij : Set.InjOn a (Set.Ici 1)) :
    ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i<a j := by
  intro i j hi hlt hpi hpj
  by_contra! hbad
  rcases lt_or_eq_of_le hbad with hrev | heq
  · obtain ⟨u,hu,hui,huval⟩ := prime_precedence h1 h2 hpj hpi hrev hi rfl
    have he := hij hu (show 1≤j by omega) huval
    omega
  · have he := hij (show 1≤j by omega) hi heq
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380494.main := by
  intro h1 h2
  exact ⟨OMA.T81Permutation.bijective, ordered_of_triggers h1 h2 OMA.T81Permutation.bijective.injOn⟩

end
end OMA.R_oeis_a380494_R2
