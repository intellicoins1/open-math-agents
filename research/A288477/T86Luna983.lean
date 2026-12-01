import Mathlib

namespace OMA.T86Luna983

def compositeNat (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

def center : ℕ := 983028
def primePool : List ℕ := [3, 5, 7, 17, 29, 73, 101, 257, 337]

def nearRows : List (ℕ × Bool × ℕ) := [
  (1, true, 3),
  (2, false, 3),
  (3, false, 5),
  (3, true, 3),
  (4, false, 3),
  (4, true, 5),
  (5, false, 7),
  (5, true, 3),
  (6, false, 3),
  (6, true, 17),
  (7, false, 5),
  (7, true, 3),
  (8, false, 3),
  (8, true, 5),
  (9, false, 257),
  (9, true, 3),
  (10, false, 3),
  (10, true, 7),
  (11, false, 5),
  (11, true, 3),
  (12, false, 3),
  (12, true, 5),
  (13, false, 17),
  (13, true, 3),
  (14, false, 3),
  (14, true, 17),
  (15, false, 5),
  (15, true, 3),
  (16, false, 3),
  (16, true, 5),
  (17, false, 7),
  (17, true, 3),
  (18, false, 3),
  (19, false, 5),
  (19, true, 3),
  (20, false, 3),
  (20, true, 5),
  (21, false, 17),
  (21, true, 3),
  (22, false, 3),
  (22, true, 7),
  (23, false, 5),
  (23, true, 3),
  (24, false, 3),
  (24, true, 5),
  (25, false, 257),
  (25, true, 3),
  (26, false, 3),
  (26, true, 257),
  (27, false, 5),
  (27, true, 3),
  (28, false, 3),
  (28, true, 5),
  (29, false, 7),
  (29, true, 3),
  (30, false, 3),
  (30, true, 17),
  (31, false, 5),
  (31, true, 3),
  (32, false, 3),
  (32, true, 5),
  (33, true, 3),
  (34, false, 3),
  (34, true, 7),
  (35, false, 5),
  (35, true, 3),
  (36, false, 3),
  (36, true, 5),
  (37, false, 17),
  (37, true, 3),
  (38, false, 3),
  (38, true, 17),
  (39, false, 5),
  (39, true, 3),
  (40, false, 3),
  (40, true, 5),
  (41, false, 7),
  (41, true, 3),
  (42, false, 3),
  (42, true, 257),
  (43, false, 5),
  (43, true, 3),
  (44, false, 3),
  (44, true, 5),
  (45, false, 17),
  (45, true, 3),
  (46, false, 3),
  (46, true, 7),
  (47, false, 5),
  (47, true, 3),
  (48, false, 3),
  (48, true, 5)
]

def allRows : List (ℕ × Bool × ℕ) := [
  (1, false, 337),
  (1, true, 3),
  (2, false, 3),
  (2, true, 101),
  (3, false, 5),
  (3, true, 3),
  (4, false, 3),
  (4, true, 5),
  (5, false, 7),
  (5, true, 3),
  (6, false, 3),
  (6, true, 17),
  (7, false, 5),
  (7, true, 3),
  (8, false, 3),
  (8, true, 5),
  (9, false, 257),
  (9, true, 3),
  (10, false, 3),
  (10, true, 7),
  (11, false, 5),
  (11, true, 3),
  (12, false, 3),
  (12, true, 5),
  (13, false, 17),
  (13, true, 3),
  (14, false, 3),
  (14, true, 17),
  (15, false, 5),
  (15, true, 3),
  (16, false, 3),
  (16, true, 5),
  (17, false, 7),
  (17, true, 3),
  (18, false, 3),
  (18, true, 29),
  (19, false, 5),
  (19, true, 3),
  (20, false, 3),
  (20, true, 5),
  (21, false, 17),
  (21, true, 3),
  (22, false, 3),
  (22, true, 7),
  (23, false, 5),
  (23, true, 3),
  (24, false, 3),
  (24, true, 5),
  (25, false, 257),
  (25, true, 3),
  (26, false, 3),
  (26, true, 257),
  (27, false, 5),
  (27, true, 3),
  (28, false, 3),
  (28, true, 5),
  (29, false, 7),
  (29, true, 3),
  (30, false, 3),
  (30, true, 17),
  (31, false, 5),
  (31, true, 3),
  (32, false, 3),
  (32, true, 5),
  (33, false, 73),
  (33, true, 3),
  (34, false, 3),
  (34, true, 7),
  (35, false, 5),
  (35, true, 3),
  (36, false, 3),
  (36, true, 5),
  (37, false, 17),
  (37, true, 3),
  (38, false, 3),
  (38, true, 17),
  (39, false, 5),
  (39, true, 3),
  (40, false, 3),
  (40, true, 5),
  (41, false, 7),
  (41, true, 3),
  (42, false, 3),
  (42, true, 257),
  (43, false, 5),
  (43, true, 3),
  (44, false, 3),
  (44, true, 5),
  (45, false, 17),
  (45, true, 3),
  (46, false, 3),
  (46, true, 7),
  (47, false, 5),
  (47, true, 3),
  (48, false, 3),
  (48, true, 5)
]

def term (k : ℕ) (plus : Bool) : ℕ :=
  if plus then center + 2 ^ k + 1 else center + 2 ^ k - 1

def poolHit (k : ℕ) (plus : Bool) : Bool :=
  nearRows.any (fun r => r.1 == k && r.2.1 == plus)

def fullHit (k : ℕ) (plus : Bool) : Bool :=
  allRows.any (fun r => r.1 == k && r.2.1 == plus)

def rowOK (r : ℕ × Bool × ℕ) : Bool :=
  term r.1 r.2.1 % r.2.2 == 0

def exceptionalB (k : ℕ) (plus : Bool) : Bool :=
  (k == 1 && plus == false) || (k == 2 && plus == true) ||
  (k == 18 && plus == true) || (k == 33 && plus == false)

theorem poolRows_exact :
    ∀ k ∈ Finset.Icc 1 48, ∀ plus : Bool,
      (poolHit k plus = true ↔ exceptionalB k plus = false) := by
  decide +kernel

theorem allRows_hit :
    ∀ k ∈ Finset.Icc 1 48, ∀ plus : Bool, fullHit k plus = true := by
  decide +kernel

theorem allRows_div : allRows.all rowOK = true := by
  decide +kernel

theorem allRows_primePool :
    allRows.all (fun r => primePool.contains r.2.2) = true := by
  decide +kernel

theorem primePool_prime : ∀ q ∈ primePool, q.Prime := by
  norm_num [primePool]

theorem every_slot_factor :
    ∀ k ∈ Finset.Icc 1 48, ∀ plus : Bool,
      ∃ q, q.Prime ∧ q ≤ 673 ∧ q ∣ term k plus := by
  intro k hk plus
  have hhas := allRows_hit k hk plus
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp hhas
  have hh' : (r.1 == k) = true ∧ (r.2.1 == plus) = true := by
    simpa [fullHit, Bool.and_eq_true] using hh
  have hrk : r.1 = k := beq_iff_eq.mp hh'.1
  have hrs : r.2.1 = plus := beq_iff_eq.mp hh'.2
  have hpdiv := (List.all_eq_true.mp allRows_div) r hr
  have hqmem' := (List.all_eq_true.mp allRows_primePool) r hr
  have hqmem : r.2.2 ∈ primePool := by simpa using hqmem'
  have hqprime := primePool_prime r.2.2 hqmem
  have hqbound : r.2.2 ≤ 673 := by
    simp [primePool] at hqmem
    omega
  have hmod : term k plus % r.2.2 = 0 := by
    have hbool : term r.1 r.2.1 % r.2.2 == 0 := hpdiv
    have hzero : term r.1 r.2.1 % r.2.2 = 0 := beq_iff_eq.mp hbool
    simpa [hrk, hrs] using hzero
  exact ⟨r.2.2, hqprime, hqbound, Nat.dvd_iff_mod_eq_zero.mpr hmod⟩

theorem all_first48_composite :
    ∀ k ∈ Finset.Icc 1 48, ∀ plus : Bool, compositeNat (term k plus) := by
  intro k hk plus
  obtain ⟨q, hq, hqle, hdiv⟩ := every_slot_factor k hk plus
  have hlarge : 673 < term k plus := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    dsimp [term]
    split_ifs <;> norm_num [center] <;> omega
  refine ⟨by omega, ?_⟩
  intro hn
  have hqeq := hn.eq_one_or_self_of_dvd q hdiv
  rcases hqeq with hqone | hqsame
  · exact hq.ne_one hqone
  · omega

def nearPrimePool : List ℕ := [3, 5, 7, 17, 257]

def exceptionalTail (k : ℕ) (plus : Bool) : Prop :=
  (k % 48 = 1 ∧ plus = false) ∨ (k % 48 = 2 ∧ plus = true) ∨
  (k % 48 = 18 ∧ plus = true) ∨ (k % 48 = 33 ∧ plus = false)

def exceptionalAt (k : ℕ) (plus : Bool) : Prop :=
  (k = 1 ∧ plus = false) ∨ (k = 2 ∧ plus = true) ∨
  (k = 18 ∧ plus = true) ∨ (k = 33 ∧ plus = false)

def residueRep (k : ℕ) : ℕ := if k % 48 = 0 then 48 else k % 48

lemma exceptionalB_true_iff (k : ℕ) (plus : Bool) :
    exceptionalB k plus = true ↔ exceptionalAt k plus := by
  simp [exceptionalB, exceptionalAt, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  <;> tauto

lemma exceptional_rep (k : ℕ) (plus : Bool) :
    exceptionalAt (residueRep k) plus ↔ exceptionalTail k plus := by
  by_cases hz : k % 48 = 0
  · simp [exceptionalAt, exceptionalTail, residueRep, hz]
  · simp [exceptionalAt, exceptionalTail, residueRep, hz]

theorem nearRows_div : nearRows.all rowOK = true := by
  decide +kernel

theorem nearRows_primePool :
    nearRows.all (fun r => nearPrimePool.contains r.2.2) = true := by
  decide +kernel

theorem nearPrimePool_prime : ∀ q ∈ nearPrimePool, q.Prime := by
  norm_num [nearPrimePool]

theorem nearPrimePool_period : ∀ q ∈ nearPrimePool, (2 : ZMod q) ^ 48 = 1 := by
  intro q hq
  have hcases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 17 ∨ q = 257 := by
    simpa [nearPrimePool] using hq
  have hdvd : q ∣ 2 ^ 48 - 1 := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hmod : 1 ≡ 2 ^ 48 [MOD q] :=
    (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2 ^ 48)).2 hdvd
  have hcastNat : ((1 : ℕ) : ZMod q) = ((2 ^ 48 : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff 1 (2 ^ 48) q).2 hmod
  have hcast : (1 : ZMod q) = (2 : ZMod q) ^ 48 := by
    calc
      (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by norm_num
      _ = ((2 ^ 48 : ℕ) : ZMod q) := hcastNat
      _ = (2 : ZMod q) ^ 48 := map_pow (Nat.castRingHom (ZMod q)) 2 48
  exact hcast.symm

lemma nearRows_in_pool {r : ℕ × Bool × ℕ} (hr : r ∈ nearRows) :
    r.2.2 ∈ nearPrimePool := by
  have hm := (List.all_eq_true.mp nearRows_primePool) r hr
  simpa using hm

lemma nearRows_period {r : ℕ × Bool × ℕ} (hr : r ∈ nearRows) :
    (2 : ZMod r.2.2) ^ 48 = 1 :=
  nearPrimePool_period r.2.2 (nearRows_in_pool hr)

lemma nearRows_dvd {r : ℕ × Bool × ℕ} (hr : r ∈ nearRows) :
    r.2.2 ∣ term r.1 r.2.1 := by
  have hm := (List.all_eq_true.mp nearRows_div) r hr
  have hz : term r.1 r.2.1 % r.2.2 = 0 := beq_iff_eq.mp hm
  exact Nat.dvd_iff_mod_eq_zero.mpr hz

lemma pow_eq_mod48 {q k r : ℕ} (hperiod : (2 : ZMod q) ^ 48 = 1)
    (hkr : k % 48 = r % 48) : (2 : ZMod q) ^ k = (2 : ZMod q) ^ r := by
  calc
    (2 : ZMod q) ^ k = (2 : ZMod q) ^ (k % 48 + 48 * (k / 48)) := by
      rw [Nat.mod_add_div]
    _ = (2 : ZMod q) ^ (k % 48) * ((2 : ZMod q) ^ 48) ^ (k / 48) := by
      rw [pow_add, pow_mul]
    _ = (2 : ZMod q) ^ (k % 48) := by simp [hperiod]
    _ = (2 : ZMod q) ^ (r % 48) := by rw [hkr]
    _ = (2 : ZMod q) ^ r := by
      rw [← Nat.mod_add_div r 48, pow_add, pow_mul]
      simp [hperiod]

lemma cast_term_zmod (q k : ℕ) (plus : Bool) :
    (term k plus : ZMod q) = (center : ZMod q) + (2 : ZMod q) ^ k +
      (if plus then 1 else -1) := by
  simp only [term]
  split_ifs with hp
  · push_cast
    ring
  · have hc : 1 ≤ center := by norm_num [center]
    have hle : 1 ≤ center + 2 ^ k := le_trans hc (Nat.le_add_right center (2 ^ k))
    rw [Nat.cast_sub hle]
    push_cast
    ring

lemma near_divisor_lifts {q k r : ℕ} (plus : Bool)
    (hperiod : (2 : ZMod q) ^ 48 = 1)
    (hkr : k % 48 = r % 48) (hdiv : q ∣ term r plus) :
    q ∣ term k plus := by
  have hz : (term r plus : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (term r plus) q).2 hdiv
  have hpow := pow_eq_mod48 hperiod hkr
  have hterm : (term k plus : ZMod q) = (term r plus : ZMod q) := by
    rw [cast_term_zmod, cast_term_zmod, hpow]
  have hz' : (term k plus : ZMod q) = 0 := hterm.trans hz
  exact (ZMod.natCast_eq_zero_iff (term k plus) q).1 hz'

theorem near_cover_outside_tails {k : ℕ} (hk : 1 ≤ k) (plus : Bool)
    (hnot : ¬ exceptionalTail k plus) :
    ∃ q, q.Prime ∧ q ≤ 257 ∧ q ∣ term k plus := by
  let r := residueRep k
  have hrlo : 1 ≤ r := by dsimp [r, residueRep]; split_ifs <;> omega
  have hrhi : r ≤ 48 := by dsimp [r, residueRep]; split_ifs <;> omega
  have hrmod : r % 48 = k % 48 := by
    dsimp [r, residueRep]
    split_ifs with hz
    · simp [hz]
    · exact Nat.mod_eq_of_lt (by omega : k % 48 < 48)
  have hnotAt : ¬ exceptionalAt r plus := by
    intro hex
    exact hnot ((exceptional_rep k plus).mp (by simpa [r] using hex))
  have hBfalse : exceptionalB r plus = false := by
    cases hx : exceptionalB r plus with
    | false => rfl
    | true => exact (hnotAt ((exceptionalB_true_iff r plus).mp hx)).elim
  have hhit : poolHit r plus = true := by
    have hiff := poolRows_exact r (by simp [Finset.mem_Icc, hrlo, hrhi]) plus
    exact hiff.mpr hBfalse
  obtain ⟨row, hrow, hh⟩ := List.any_eq_true.mp hhit
  have hh' : (row.1 == r) = true ∧ (row.2.1 == plus) = true := by
    simpa [poolHit, Bool.and_eq_true] using hh
  have hrowr : row.1 = r := beq_iff_eq.mp hh'.1
  have hrows : row.2.1 = plus := beq_iff_eq.mp hh'.2
  have hprimeMem := nearRows_in_pool hrow
  have hprime := nearPrimePool_prime row.2.2 hprimeMem
  have hqbound : row.2.2 ≤ 257 := by
    simp [nearPrimePool] at hprimeMem
    omega
  have hdivr := nearRows_dvd hrow
  have hdivr' : row.2.2 ∣ term r plus := by simpa [hrowr, hrows] using hdivr
  have hdivk := near_divisor_lifts plus (nearRows_period hrow) hrmod.symm hdivr'
  exact ⟨row.2.2, hprime, hqbound, hdivk⟩

theorem composite_outside_four_tails {k : ℕ} (hk : 1 ≤ k) (plus : Bool)
    (hnot : ¬ exceptionalTail k plus) : compositeNat (term k plus) := by
  obtain ⟨q, hq, hqle, hdiv⟩ := near_cover_outside_tails hk plus hnot
  have hlarge : 257 < term k plus := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    dsimp [term]
    split_ifs <;> norm_num [center] <;> omega
  refine ⟨by omega, ?_⟩
  intro hn
  have hqeq := hn.eq_one_or_self_of_dvd q hdiv
  rcases hqeq with hqone | hqsame
  · exact hq.ne_one hqone
  · omega

theorem prime_forces_four_tails {k : ℕ} (hk : 1 ≤ k) (plus : Bool)
    (hp : (term k plus).Prime) : exceptionalTail k plus := by
  by_contra hnot
  exact (composite_outside_four_tails hk plus hnot).2 hp

end OMA.T86Luna983

#print axioms OMA.T86Luna983.poolRows_exact
#print axioms OMA.T86Luna983.all_first48_composite
#print axioms OMA.T86Luna983.near_cover_outside_tails
#print axioms OMA.T86Luna983.composite_outside_four_tails
#print axioms OMA.T86Luna983.prime_forces_four_tails
