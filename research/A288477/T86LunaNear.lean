import Mathlib

namespace OMA.T86LunaNear

def compositeNat (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

def center : ℕ := 17816541768
def period : ℕ := 144

def primePool : List ℕ := [3, 5, 7, 13, 17, 19, 37, 73, 97, 109, 257]

def certRows : List (ℕ × Bool × ℕ) := [
  (1, false, 13),
  (1, true, 3),
  (2, false, 3),
  (2, true, 17),
  (3, false, 5),
  (3, true, 3),
  (4, false, 3),
  (4, true, 5),
  (5, false, 7),
  (5, true, 3),
  (6, false, 3),
  (6, true, 97),
  (7, false, 5),
  (7, true, 3),
  (8, false, 3),
  (8, true, 5),
  (9, false, 73),
  (9, true, 3),
  (10, false, 3),
  (10, true, 7),
  (11, false, 5),
  (11, true, 3),
  (12, false, 3),
  (12, true, 5),
  (13, false, 13),
  (13, true, 3),
  (14, false, 3),
  (14, true, 19),
  (15, false, 5),
  (15, true, 3),
  (16, false, 3),
  (16, true, 5),
  (17, false, 7),
  (17, true, 3),
  (18, false, 3),
  (18, true, 17),
  (19, false, 5),
  (19, true, 3),
  (20, false, 3),
  (20, true, 5),
  (21, false, 19),
  (21, true, 3),
  (22, false, 3),
  (22, true, 7),
  (23, false, 5),
  (23, true, 3),
  (24, false, 3),
  (24, true, 5),
  (25, false, 13),
  (25, true, 3),
  (26, false, 3),
  (26, true, 17),
  (27, false, 5),
  (27, true, 3),
  (28, false, 3),
  (28, true, 5),
  (29, false, 7),
  (29, true, 3),
  (30, false, 3),
  (30, true, 257),
  (31, false, 5),
  (31, true, 3),
  (32, false, 3),
  (32, true, 5),
  (33, false, 109),
  (33, true, 3),
  (34, false, 3),
  (34, true, 7),
  (35, false, 5),
  (35, true, 3),
  (36, false, 3),
  (36, true, 5),
  (37, false, 13),
  (37, true, 3),
  (38, false, 3),
  (39, false, 5),
  (39, true, 3),
  (40, false, 3),
  (40, true, 5),
  (41, false, 7),
  (41, true, 3),
  (42, false, 3),
  (42, true, 17),
  (43, false, 5),
  (43, true, 3),
  (44, false, 3),
  (44, true, 5),
  (45, false, 73),
  (45, true, 3),
  (46, false, 3),
  (46, true, 7),
  (47, false, 5),
  (47, true, 3),
  (48, false, 3),
  (48, true, 5),
  (49, false, 13),
  (49, true, 3),
  (50, false, 3),
  (50, true, 17),
  (51, false, 5),
  (51, true, 3),
  (52, false, 3),
  (52, true, 5),
  (53, false, 7),
  (53, true, 3),
  (54, false, 3),
  (54, true, 97),
  (55, false, 5),
  (55, true, 3),
  (56, false, 3),
  (56, true, 5),
  (57, false, 19),
  (57, true, 3),
  (58, false, 3),
  (58, true, 7),
  (59, false, 5),
  (59, true, 3),
  (60, false, 3),
  (60, true, 5),
  (61, false, 13),
  (61, true, 3),
  (62, false, 3),
  (62, true, 37),
  (63, false, 5),
  (63, true, 3),
  (64, false, 3),
  (64, true, 5),
  (65, false, 7),
  (65, true, 3),
  (66, false, 3),
  (66, true, 17),
  (67, false, 5),
  (67, true, 3),
  (68, false, 3),
  (68, true, 5),
  (69, false, 109),
  (69, true, 3),
  (70, false, 3),
  (70, true, 7),
  (71, false, 5),
  (71, true, 3),
  (72, false, 3),
  (72, true, 5),
  (73, false, 13),
  (73, true, 3),
  (74, false, 3),
  (74, true, 17),
  (75, false, 5),
  (75, true, 3),
  (76, false, 3),
  (76, true, 5),
  (77, false, 7),
  (77, true, 3),
  (78, false, 3),
  (78, true, 257),
  (79, false, 5),
  (79, true, 3),
  (80, false, 3),
  (80, true, 5),
  (81, false, 73),
  (81, true, 3),
  (82, false, 3),
  (82, true, 7),
  (83, false, 5),
  (83, true, 3),
  (84, false, 3),
  (84, true, 5),
  (85, false, 13),
  (85, true, 3),
  (86, false, 3),
  (86, true, 19),
  (87, false, 5),
  (87, true, 3),
  (88, false, 3),
  (88, true, 5),
  (89, false, 7),
  (89, true, 3),
  (90, false, 3),
  (90, true, 17),
  (91, false, 5),
  (91, true, 3),
  (92, false, 3),
  (92, true, 5),
  (93, false, 19),
  (93, true, 3),
  (94, false, 3),
  (94, true, 7),
  (95, false, 5),
  (95, true, 3),
  (96, false, 3),
  (96, true, 5),
  (97, false, 13),
  (97, true, 3),
  (98, false, 3),
  (98, true, 17),
  (99, false, 5),
  (99, true, 3),
  (100, false, 3),
  (100, true, 5),
  (101, false, 7),
  (101, true, 3),
  (102, false, 3),
  (102, true, 97),
  (103, false, 5),
  (103, true, 3),
  (104, false, 3),
  (104, true, 5),
  (105, false, 109),
  (105, true, 3),
  (106, false, 3),
  (106, true, 7),
  (107, false, 5),
  (107, true, 3),
  (108, false, 3),
  (108, true, 5),
  (109, false, 13),
  (109, true, 3),
  (110, false, 3),
  (110, true, 257),
  (111, false, 5),
  (111, true, 3),
  (112, false, 3),
  (112, true, 5),
  (113, false, 7),
  (113, true, 3),
  (114, false, 3),
  (114, true, 17),
  (115, false, 5),
  (115, true, 3),
  (116, false, 3),
  (116, true, 5),
  (117, false, 73),
  (117, true, 3),
  (118, false, 3),
  (118, true, 7),
  (119, false, 5),
  (119, true, 3),
  (120, false, 3),
  (120, true, 5),
  (121, false, 13),
  (121, true, 3),
  (122, false, 3),
  (122, true, 17),
  (123, false, 5),
  (123, true, 3),
  (124, false, 3),
  (124, true, 5),
  (125, false, 7),
  (125, true, 3),
  (126, false, 3),
  (126, true, 257),
  (127, false, 5),
  (127, true, 3),
  (128, false, 3),
  (128, true, 5),
  (129, false, 19),
  (129, true, 3),
  (130, false, 3),
  (130, true, 7),
  (131, false, 5),
  (131, true, 3),
  (132, false, 3),
  (132, true, 5),
  (133, false, 13),
  (133, true, 3),
  (134, false, 3),
  (134, true, 37),
  (135, false, 5),
  (135, true, 3),
  (136, false, 3),
  (136, true, 5),
  (137, false, 7),
  (137, true, 3),
  (138, false, 3),
  (138, true, 17),
  (139, false, 5),
  (139, true, 3),
  (140, false, 3),
  (140, true, 5),
  (141, false, 109),
  (141, true, 3),
  (142, false, 3),
  (142, true, 7),
  (143, false, 5),
  (143, true, 3),
  (144, false, 3),
  (144, true, 5)
]

def term (k : ℕ) (plus : Bool) : ℕ :=
  if plus then center + 2 ^ k + 1 else center + 2 ^ k - 1

def rowDivOK (r : ℕ × Bool × ℕ) : Bool :=
  term r.1 r.2.1 % r.2.2 == 0

theorem certRows_div : certRows.all rowDivOK = true := by
  decide +kernel

theorem primePool_prime : ∀ q ∈ primePool, q.Prime := by
  norm_num [primePool]

def hasGoodRow (k : ℕ) (plus : Bool) : Bool :=
  certRows.any (fun r =>
    r.1 == k && r.2.1 == plus && (primePool.contains r.2.2) && rowDivOK r)

theorem all_residues_have_row :
    ∀ k ∈ Finset.Icc 1 144, ∀ plus : Bool,
      (k, plus) ≠ (38, true) → hasGoodRow k plus = true := by
  decide +kernel

theorem all_residues_except_one :
    ∀ k ∈ Finset.Icc 1 144, ∀ plus : Bool,
      (k, plus) ≠ (38, true) →
      ∃ r ∈ certRows, r.1 = k ∧ r.2.1 = plus ∧
        r.2.2.Prime ∧ term r.1 r.2.1 % r.2.2 = 0 := by
  intro k hk plus hmiss
  have hhas := all_residues_have_row k hk plus hmiss
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp hhas
  have hh' : (((r.1 == k) = true ∧ (r.2.1 == plus) = true) ∧
      primePool.contains r.2.2 = true) ∧ rowDivOK r = true := by
    simpa [hasGoodRow, Bool.and_eq_true] using hh
  rcases hh' with ⟨⟨⟨hbk, hbs⟩, hmemb⟩, hdivb⟩
  have hrk : r.1 = k := beq_iff_eq.mp hbk
  have hrs : r.2.1 = plus := beq_iff_eq.mp hbs
  have hprimeMem : r.2.2 ∈ primePool := by simpa using hmemb
  have hprime := primePool_prime r.2.2 hprimeMem
  have hdiv : term r.1 r.2.1 % r.2.2 = 0 := beq_iff_eq.mp hdivb
  exact ⟨r, hr, hrk, hrs, hprime, hdiv⟩


theorem primePool_period : ∀ q ∈ primePool, (2 : ZMod q) ^ 144 = 1 := by
  intro q hq
  have hcases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨
      q = 37 ∨ q = 73 ∨ q = 97 ∨ q = 109 ∨ q = 257 := by
    simpa [primePool] using hq
  have hdvd : q ∣ 2 ^ 144 - 1 := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hmod : 1 ≡ 2 ^ 144 [MOD q] :=
    (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2 ^ 144)).2 hdvd
  have hcastNat : ((1 : ℕ) : ZMod q) = ((2 ^ 144 : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff 1 (2 ^ 144) q).2 hmod
  have hcast : (1 : ZMod q) = (2 : ZMod q) ^ 144 := by
    calc
      (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by norm_num
      _ = ((2 ^ 144 : ℕ) : ZMod q) := hcastNat
      _ = (2 : ZMod q) ^ 144 := map_pow (Nat.castRingHom (ZMod q)) 2 144
  calc
    (2 : ZMod q) ^ 144 = 1 := hcast.symm

lemma pow_eq_of_mod_eq {q d k r : ℕ} (hperiod : (2 : ZMod q) ^ d = 1)
    (hkr : k % d = r % d) : (2 : ZMod q) ^ k = (2 : ZMod q) ^ r := by
  calc
    (2 : ZMod q) ^ k = (2 : ZMod q) ^ (k % d + d * (k / d)) := by
      rw [Nat.mod_add_div]
    _ = (2 : ZMod q) ^ (k % d) * ((2 : ZMod q) ^ d) ^ (k / d) := by
      rw [pow_add, pow_mul]
    _ = (2 : ZMod q) ^ (k % d) := by simp [hperiod]
    _ = (2 : ZMod q) ^ (r % d) := by rw [hkr]
    _ = (2 : ZMod q) ^ r := by
      rw [← Nat.mod_add_div r d, pow_add, pow_mul]
      simp [hperiod]

lemma cast_term (q k : ℕ) (plus : Bool) :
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

theorem certRows_in_primePool :
    certRows.all (fun r => primePool.contains r.2.2) = true := by
  decide +kernel

lemma row_period {r : ℕ × Bool × ℕ} (hr : r ∈ certRows) :
    (2 : ZMod r.2.2) ^ 144 = 1 := by
  have hm := (List.all_eq_true.mp certRows_in_primePool) r hr
  have hmem : r.2.2 ∈ primePool := by simpa using hm
  exact primePool_period r.2.2 hmem

lemma row_dvd {r : ℕ × Bool × ℕ} (hr : r ∈ certRows) :
    r.2.2 ∣ term r.1 r.2.1 := by
  have hm := (List.all_eq_true.mp certRows_div) r hr
  have hz : term r.1 r.2.1 % r.2.2 = 0 := beq_iff_eq.mp hm
  exact Nat.dvd_iff_mod_eq_zero.mpr hz

theorem divisor_lifts_periodically {q k r : ℕ} (plus : Bool)
    (_hq : q.Prime) (hperiod : (2 : ZMod q) ^ 144 = 1)
    (hkr : k % 144 = r % 144) (hdiv : q ∣ term r plus) :
    q ∣ term k plus := by
  have hz : (term r plus : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (term r plus) q).2 hdiv
  have hpow := pow_eq_of_mod_eq hperiod hkr
  have hterm : (term k plus : ZMod q) = (term r plus : ZMod q) := by
    rw [cast_term, cast_term, hpow]
  have hz' : (term k plus : ZMod q) = 0 := hterm.trans hz
  exact (ZMod.natCast_eq_zero_iff (term k plus) q).1 hz'

theorem periodic_near_cover {k : ℕ} (_hk : 1 ≤ k) (plus : Bool)
    (hnot : ¬ (plus = true ∧ k % 144 = 38)) :
    ∃ q, q.Prime ∧ q ≤ 257 ∧ q ∣ term k plus := by
  let r := if k % 144 = 0 then 144 else k % 144
  have hrlo : 1 ≤ r := by dsimp [r]; split_ifs <;> omega
  have hrhi : r ≤ 144 := by dsimp [r]; split_ifs <;> omega
  have hrmod : r % 144 = k % 144 := by
    dsimp [r]
    split_ifs with hzero
    · simp [hzero]
    · exact Nat.mod_eq_of_lt (by omega : k % 144 < 144)
  have hclass : (r, plus) ≠ (38, true) := by
    intro heq
    have hr38 : r = 38 := congrArg Prod.fst heq
    have hplus : plus = true := congrArg Prod.snd heq
    have hrem : k % 144 = 38 := by
      rw [← hrmod, hr38]
    exact hnot ⟨hplus, hrem⟩
  obtain ⟨row, hrow, hrowr, hrows, hprime, hmod⟩ :=
    all_residues_except_one r (by simp [Finset.mem_Icc, hrlo, hrhi]) plus hclass
  have hdivr : term r plus % row.2.2 = 0 := by simpa [hrowr, hrows] using hmod
  have hdivr' : row.2.2 ∣ term r plus := Nat.dvd_iff_mod_eq_zero.mpr hdivr
  have hperiod := row_period hrow
  have hdivk := divisor_lifts_periodically plus hprime hperiod
    hrmod.symm hdivr'
  have hqbound : row.2.2 ≤ 257 := by
    have hm := (List.all_eq_true.mp certRows_in_primePool) row hrow
    have hmem : row.2.2 ∈ primePool := by simpa using hm
    simp [primePool] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> omega
  exact ⟨row.2.2, hprime, hqbound, hdivk⟩

theorem composite_near_cover {k : ℕ} (hk : 1 ≤ k) (plus : Bool)
    (hnot : ¬ (plus = true ∧ k % 144 = 38)) :
    compositeNat (term k plus) := by
  obtain ⟨q, hq, hqle, hdiv⟩ := periodic_near_cover hk plus hnot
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


end OMA.T86LunaNear

#print axioms OMA.T86LunaNear.certRows_div
#print axioms OMA.T86LunaNear.all_residues_except_one
#print axioms OMA.T86LunaNear.periodic_near_cover
#print axioms OMA.T86LunaNear.composite_near_cover
