import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Individual residue classes and persistent valuation for the two geometric quotients. The parent common-valuation argument is due to strantalis in PR 66538, with the dyadic base credited to defvs and unitary factorization to Progren. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H1_R1
open Finset Filter Topology Classical

/-- Concatenation of geometric sums. -/
theorem geo_add (b : ℤ) (r n : ℕ) :
    (∑ z ∈ range (r+n), (b)^z) = (∑ z ∈ range (r), (b)^z) + b^r * (∑ z ∈ range (n), (b)^z) := by
  rw [Finset.sum_range_add, Finset.mul_sum]
  simp [pow_add]

theorem geo_mul (b : ℤ) (r n : ℕ) :
    (∑ z ∈ range (r*n), (b)^z) = (∑ z ∈ range (r), (b)^z) * (∑ z ∈ range (n), (b^r)^z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, geo_add, ih, Finset.sum_range_succ, pow_mul]
    ring

/-- One full block has derivative one to one more digit of precision. -/
theorem geo_block {t : ℕ} (ho : Odd t) {b : ℤ} (hb : 1 ≡ b [ZMOD (t:ℤ)]) (k : ℕ) :
    (t:ℤ)^k ≡ (∑ z ∈ range (t^k), (b)^z) [ZMOD (t:ℤ)^(k+1)] := by
  induction k with
  | zero => simp
  | succ k ih =>
    have base : (1:ℤ) ≡ b^(t^k) [ZMOD (t:ℤ)] := by simpa using hb.pow (t^k)
    obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp base
    have sq := odd_sq_dvd_geom_sum₂_sub (R:=ℤ) 1 v ho
    have lift : (t:ℤ) ≡ (∑ z ∈ range (t), (b^(t^k))^z) [ZMOD (t:ℤ)^2] := by
      rw [Int.modEq_iff_dvd,hv]
      simpa using sq
    have diff := Int.modEq_iff_add_fac.mp ih
    obtain ⟨v,hv⟩ := diff
    obtain ⟨w,hw⟩ := Int.modEq_iff_add_fac.mp lift
    rw [Nat.pow_succ t k, geo_mul, hv, hw, Int.modEq_iff_add_fac]
    refine ⟨v + w + (t:ℤ)*v*w, ?_⟩
    ring

theorem geo_congr {m b c : ℤ} (h : b ≡ c [ZMOD m]) (n : ℕ) :
    (∑ z ∈ range (n), (b)^z) ≡ (∑ z ∈ range (n), (c)^z) [ZMOD m] := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (h.pow n)

/-- Moving the index by a multiple of t^k changes the first quotient
by that very same multiple modulo t^(k+1). -/
theorem linear_step {t : ℕ} (ho : Odd t) {b : ℤ} (hb : 1 ≡ b [ZMOD (t:ℤ)]) (k m r : ℕ) :
    (∑ z ∈ range (r+(t^k)*m), (b)^z) ≡ (∑ z ∈ range (r), (b)^z) + (t:ℤ)^k * m [ZMOD (t:ℤ)^(k+1)] := by
  have base : (1:ℤ) ≡ b^(t^k) [ZMOD (t:ℤ)] := by simpa using hb.pow (t^k)
  have gm : (m:ℤ) ≡ (∑ z ∈ range (m), (b^(t^k))^z) [ZMOD (t:ℤ)] := by simpa using geo_congr base m
  have br : (1:ℤ) ≡ b^r [ZMOD (t:ℤ)] := by simpa using hb.pow r
  obtain ⟨z,hz⟩ := Int.modEq_iff_add_fac.mp (geo_block ho hb k)
  obtain ⟨w,hw⟩ := Int.modEq_iff_add_fac.mp ((br.mul gm) : 1*(m:ℤ) ≡ _ [ZMOD (t:ℤ)])
  simp only [one_mul] at hw
  rw [geo_add, geo_mul]
  apply Int.ModEq.add_left
  apply Int.ModEq.symm
  rw [Int.modEq_iff_add_fac, hz]
  refine ⟨w + z * (b^r * (∑ z ∈ range (m), (b^(t^k))^z)), ?_⟩
  linear_combination (t:ℤ)^k * hw

/-- The changing base in the second quotient is constant to one extra digit. -/
theorem base_step {t : ℕ} (ho : Odd t) {b : ℤ} (hb : 1 ≡ b [ZMOD (t:ℤ)]) (k m r : ℕ) :
    b^(r+(t^k)*m) ≡ b^r [ZMOD (t:ℤ)^(k+1)] := by
  have gb := geo_block ho hb k
  obtain ⟨z,hz⟩ := Int.modEq_iff_add_fac.mp gb
  obtain ⟨w,hw⟩ := Int.modEq_iff_add_fac.mp hb
  have hgeom := geom_sum_mul b (t^k)
  rw [hz] at hgeom
  have step : (1:ℤ) ≡ b^(t^k) [ZMOD (t:ℤ)^(k+1)] := by
    rw [Int.modEq_iff_add_fac]
    refine ⟨w*(1+(t:ℤ)*z), ?_⟩
    linear_combination -hgeom + ((t:ℤ)^k+(t:ℤ)^(k+1)*z) * hw
  rw [pow_add b r _,pow_mul b (t^k) m]
  simpa using (step.symm.pow m).mul_left (b^r)

/-- The same digit is added to the moving-base quotient. -/
theorem nested_step {t : ℕ} (ho : Odd t) {b : ℤ} (hb : 1 ≡ b [ZMOD (t:ℤ)]) (k m r : ℕ) :
    (∑ z ∈ range (r+(t^k)*m), (b^(r+(t^k)*m))^z) ≡ (∑ z ∈ range (r), (b^r)^z) + (t:ℤ)^k*m [ZMOD (t:ℤ)^(k+1)] := by
  apply (geo_congr (base_step ho hb k m r) _).trans
  exact linear_step ho (by simpa using hb.pow r) k m r

/-- A map that adds the index increment to first order is an isometry at
every level. The proof works for any base t at least two. -/
theorem digit_isometry {F : ℕ → ℤ} {t : ℕ}
    (step : ∀ k m r : ℕ, F (r+t^k*m) ≡ F r+(t:ℤ)^k*m [ZMOD (t:ℤ)^(k+1)]) (k a b : ℕ) :
    F a ≡ F b [ZMOD (t:ℤ)^k] ↔ a ≡ b [MOD t^k] := by
  induction k generalizing a b with
  | zero => simp [Int.ModEq,Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    have ordered (a b : ℕ) (hab : a ≤ b) (low : a ≡ b [MOD t^k]) :
        F a ≡ F b [ZMOD (t:ℤ)^(k+1)] ↔ a ≡ b [MOD t^(k+1)] := by
      obtain ⟨m,rfl⟩ := (Nat.modEq_iff_exists_eq_add hab).mp low
      have h := step k m a
      have iw : (a : ℤ) ≡ ((a + t^k*m : ℕ) : ℤ) [ZMOD (t:ℤ)^(k+1)] ↔
          a ≡ a+t^k*m [MOD t^(k+1)] := by
        simpa only [← Nat.cast_pow] using (Int.natCast_modEq_iff (a := a) (b := a+t^k*m) (n := t^(k+1)))
      rw [← iw]
      have cancel : F a ≡ F a + (t:ℤ)^k*m [ZMOD (t:ℤ)^(k+1)] ↔
          (a:ℤ) ≡ ↑(a+t^k*m : ℕ) [ZMOD (t:ℤ)^(k+1)] := by
        simp only [Int.modEq_iff_dvd, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
        simp
      exact ⟨fun hh => cancel.mp (hh.trans h), fun hh => (cancel.mpr hh).trans h.symm⟩
    have mid (low : a ≡ b [MOD t^k]) :
        F a ≡ F b [ZMOD (t:ℤ)^(k+1)] ↔ a ≡ b [MOD t^(k+1)] := by
      rcases le_total a b with hab | hba
      · exact ordered a b hab low
      · have back := ordered b a hba low.symm
        exact ⟨fun h => (back.mp h.symm).symm, fun h => (back.mpr h.symm).symm⟩
    constructor
    · intro h
      exact (mid ((ih a b).mp (h.of_dvd (pow_dvd_pow _ (by omega))))).mp h
    · intro h
      exact (mid (h.of_dvd (pow_dvd_pow _ (by omega)))).mpr h

/-- The indices hitting any prescribed value occupy exactly one residue class. -/
theorem unique_digit_root {F : ℕ → ℤ} {t : ℕ} (ht : 0 < t)
    (step : ∀ k m r : ℕ, F (r+t^k*m) ≡ F r+(t:ℤ)^k*m [ZMOD (t:ℤ)^(k+1)])
    (k : ℕ) (v : ℤ) :
    ∃ r < t^k, ∀ s : ℕ, (F s ≡ v [ZMOD (t:ℤ)^k]) ↔ s ≡ r [MOD t^k] := by
  let M := t^k
  have hm : 0 < M := pow_pos ht _
  have : NeZero M := ⟨hm.ne'⟩
  let f (z : ZMod M) : ZMod M := (F z.val : ZMod M)
  have inj : Function.Injective f := by
    intro a b eq
    have h := (ZMod.intCast_eq_intCast_iff _ _ M).mp eq
    have hd := (digit_isometry step k a.val b.val).mp (by simpa [M] using h)
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ M).mpr hd
    simpa using hcast
  obtain ⟨z,hz⟩ := ((Finite.injective_iff_surjective.mp inj) (v : ZMod M))
  refine ⟨z.val, z.val_lt, fun s => ?_⟩
  have h : F z.val ≡ v [ZMOD (t:ℤ)^k] := by
    simpa [M] using (ZMod.intCast_eq_intCast_iff _ _ M).mp hz
  have iso := digit_isometry step k s z.val
  exact ⟨fun a => iso.mp (a.trans h.symm), fun a => (iso.mpr a).trans h⟩

/-- A signed geometric quotient agrees with the positive quotient at odd indices. -/
theorem odd_geom {x s Q : ℕ} (ho : Odd s) (eq : x^s+1=(x+1)*Q) :
    (Q:ℤ) = (∑ z ∈ range (s), (-(x:ℤ))^z) := by
  have e : (x:ℤ)^s+1=((x:ℤ)+1)*(Q:ℤ) := by exact_mod_cast eq
  have g := geom_sum_mul_neg (-(x:ℤ)) s
  rw [ho.neg_pow] at g
  apply mul_right_cancel₀ (show (x:ℤ)+1 ≠ 0 by positivity)
  linear_combination -e - g

/-- At every level the two marked successors have individual root classes.
At x=2 the first class is 2 at all levels. -/
theorem quotient_roots {t x : ℕ} (ht : 0 < t) (ho : Odd t) (hd : t ∣ x+1) (k : ℕ) :
    ∃ y < t^k, ∃ z < t^k,
      (x=2 → 2 ≡ y [MOD t^k]) ∧
      ∀ s Y Z : ℕ, Odd s → x^s+1=(x+1)*Y → (x^s)^s+1=(x^s+1)*Z →
        (t^k ∣ Y+1 ↔ s ≡ y [MOD t^k]) ∧ (t^k ∣ Z+1 ↔ s ≡ z [MOD t^k]) := by
  let b := -(x:ℤ)
  have hb : 1 ≡ b [ZMOD (t:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hh : (t:ℤ) ∣ (x:ℤ)+1 := by exact_mod_cast hd
    simpa [b, ← neg_add'] using (dvd_neg.mpr hh)
  obtain ⟨y,hy,cy⟩ := unique_digit_root (F := fun n => (∑ z ∈ range (n), (b)^z)) ht (linear_step ho hb) k (-1)
  obtain ⟨z,hz,cz⟩ := unique_digit_root (F := fun n => (∑ z ∈ range (n), (b^n)^z)) ht (nested_step ho hb) k (-1)
  refine ⟨y,hy,z,hz,?_,?_⟩
  · rintro rfl
    apply (cy 2).mp
    norm_num [b,Finset.sum_range_succ,Int.ModEq]
  · intro s Y Z os ey ez
    have gy := odd_geom os ey
    have gz := odd_geom os ez
    have gn : b^s = -((x^s:ℕ):ℤ) := by simp [b, os.neg_pow]
    have cv (Q : ℕ) : (Q:ℤ) ≡ -1 [ZMOD (t:ℤ)^k] ↔ t^k ∣ Q+1 := by
      rw [Int.modEq_iff_dvd, show -1-(Q:ℤ) = -((Q:ℤ)+1) by ring, dvd_neg]
      exact_mod_cast Iff.rfl
    constructor
    · rw [← cv, gy]
      exact cy s
    · rw [← cv, gz, ← gn]
      exact cz s
/-- Lift a known root by one digit using the quotient of the discrepancy.
Only one residue digit is needed for either of the two maps. -/
theorem next_root_digit {F : ℕ → ℤ} {t : ℕ} (ht : 0 < t)
    (step : ∀ k m r : ℕ, F (r+t^k*m) ≡ F r+(t:ℤ)^k*m [ZMOD (t:ℤ)^(k+1)])
    {k r : ℕ} {v E : ℤ} (root : v = F r + (t:ℤ)^k*E) (hr : r < t^k) :
    let d := (E % (t:ℤ)).toNat
    r + t^k*d < t^(k+1) ∧ F (r+t^k*d) ≡ v [ZMOD (t:ℤ)^(k+1)] := by
  intro d
  have pos : (0:ℤ) < t := by exact_mod_cast ht
  have hd : (d:ℤ) = E % (t:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have lt : d < t := by exact_mod_cast (hd.trans_lt (Int.emod_lt_of_pos _ pos))
  constructor
  · rw [pow_succ]
    have h := Nat.mul_le_mul_left (t^k) (show d+1 ≤ t by omega)
    nlinarith
  · have h : (d:ℤ) ≡ E [ZMOD (t:ℤ)] := by simp [Int.ModEq,hd]
    have scaled := (h.mul_left' (c := (t:ℤ)^k)).add_left (F r)
    rw [← pow_succ] at scaled
    exact (step k d r).trans (root ▸ scaled)

/-- For the first quotient at base two the entire valuation test reduces
to divisibility of s-2. -/
theorem base_two_first {s Y Z k : ℕ} (hs : 2 ≤ s) (ho : Odd s)
    (eq : 2^s+1=3*Y) (eq' : (2^s)^s+1=(2^s+1)*Z) :
    3^k ∣ Y+1 ↔ 3^k ∣ s-2 := by
  obtain ⟨y,_,z,_,two,h⟩ := quotient_roots (t:=3) (x:=2) (by decide) (by decide) (by decide) k
  have test := (h s Y Z ho eq eq').1
  have c := two rfl
  rw [test, ← Nat.modEq_iff_dvd' hs]
  exact ⟨fun hh => c.trans hh.symm,fun hh => hh.symm.trans c⟩

/- The unitary factorization at the binary block is from PR 66538, credited there to Progren. -/
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]


/-- The complete t-adic charge of the simple rows is constant: the two
geometric primes never supply t on the unshifted side. -/
theorem exact_charge {c a x t Y Z : ℕ} {S : Finset ℕ}
    (co : Odd c) (ha : 0 < a) (tp : t.Prime) (tc : t ∣ c) (nt : t ≠ 2)
    (seed : 2^a+1=(x+1)*Y*Z)
    (simple : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) (ym : Y ∈ S) (zm : Z ∈ S)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ c.primeFactors, (1+q^c.factorization q)).factorization t +
      (x+1).factorization t + ∑ q ∈ S, (q+1).factorization t = c.factorization t := by
  have zero {q} (hq : q ∈ S) : q.factorization t = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq tp (simple q hq).1).mp d
    exact (simple q hq).2 (dvd_mul_of_dvd_right (eq ▸ tc) _)
  have two : (2:ℕ).factorization t=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp h))
  have twopow : ((2:ℕ)^a).factorization t=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow h)))
  have pos : (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) ≠ 0 :=
    (Finset.prod_pos (fun q _ => by positivity)).ne'
  have sp : (∏ q ∈ S, (1+q)) ≠ 0 := (Finset.prod_pos (fun q _ => by omega)).ne'
  have pp : (∏ q ∈ S, q) ≠ 0 := (Finset.prod_pos (fun q h => (simple q h).1.pos)).ne'
  have sy := (simple Y ym).1.ne_zero
  have sz := (simple Z zm).1.ne_zero
  have ct := co.pos.ne'
  rw [sigma_power_two_times ha co, seed] at bal
  have v := congrArg (fun k : ℕ => k.factorization t) bal
  have mval {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
      (i*j).factorization t = i.factorization t+j.factorization t := by
    rw [Nat.factorization_mul hi hj,Finsupp.add_apply]
  have nn := Nat.succ_ne_zero x
  have tt : (2:ℕ)^a ≠ 0 := (Nat.two_pow_pos _).ne'
  have lhs := mul_ne_zero (mul_ne_zero (mul_ne_zero nn sy) sz) pos
  have rhs := mul_ne_zero (by decide : (2:ℕ) ≠ 0) (mul_ne_zero tt ct)
  rw [mval lhs sp, mval rhs pp, mval (mul_ne_zero (mul_ne_zero nn sy) sz) pos,
    mval (mul_ne_zero nn sy) sz, mval nn sy, mval (by decide : (2:ℕ) ≠ 0) (mul_ne_zero tt ct),
    mval tt ct, zero ym, zero zm, twopow, two,
    Nat.factorization_prod_apply (fun q (_ : q ∈ S) => show 1+q ≠ 0 by omega),
    Nat.factorization_prod_apply (fun q (hq : q ∈ S) => (simple q hq).1.ne_zero)] at v
  have us : ∑ q ∈ S, q.factorization t = 0 := Finset.sum_eq_zero (fun q hq => zero hq)
  rw [us] at v
  have sw : (∑ q ∈ S, (1+q).factorization t) = ∑ q ∈ S, (q+1).factorization t :=
    sum_congr rfl (fun q _ => by rw [Nat.add_comm 1 q])
  rw [sw, Nat.succ_eq_add_one] at v
  simp only [zero_add,add_zero] at v
  rw [Nat.add_comm ((x+1).factorization t) ((∏ q ∈ c.primeFactors, (1+q^c.factorization q)).factorization t)] at v
  exact v

/-- Only finitely many persistent rows can have positive charge. -/
theorem persistent_rows {w : ℕ → ℕ} {C : ℕ} {L : Set ℕ} {S : ℕ → Finset ℕ}
    (bd : ∀ n, ∑ q ∈ S n, w q ≤ C)
    (stable : ∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) :
    ∃ P : Finset ℕ, ∀ q, q ∈ P ↔ q ∈ L ∧ 0 < w q := by
  let A := {q | q ∈ L ∧ 0 < w q}
  have finite : A.Finite := by
    by_contra h
    obtain ⟨T, sub, fin, eq⟩ := Set.Infinite.exists_subset_ncard_eq h (C+1)
    let E := fin.toFinset
    have es := (eventually_all_finset E).mpr (fun q hq =>
      (stable q).mono (fun _ hs => hs.mpr (sub (fin.mem_toFinset.mp hq)).1))
    obtain ⟨n, hn⟩ := es.exists
    have card : E.card = C+1 := (Set.ncard_eq_toFinset_card T fin).symm.trans eq
    have low : ∑ q ∈ E, 1 ≤ ∑ q ∈ E, w q := Finset.sum_le_sum
      (fun q hq => (sub (fin.mem_toFinset.mp hq)).2)
    have high := (Finset.sum_le_sum_of_subset (show E ⊆ S n from fun q hq => hn q hq)).trans (bd n)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card] at low
    exact (Nat.not_succ_le_self C) (low.trans high)
  exact ⟨finite.toFinset, fun _ => finite.mem_toFinset⟩

/-- Every positive-charge row outside the persistent set eventually exceeds
any fixed threshold, uniformly over all such rows. -/
theorem escaping_rows {w : ℕ → ℕ} {L : Set ℕ} {S : ℕ → Finset ℕ} {P : Finset ℕ}
    (persistent : ∀ q, q ∈ P ↔ q ∈ L ∧ 0 < w q)
    (stable : ∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) (K : ℕ) :
    ∀ᶠ n in atTop, ∀ q ∈ S n, 0 < w q → q ∉ P → K < q := by
  have small := (eventually_all_finset (range (K+1))).mpr (fun q _ => stable q)
  filter_upwards [small] with n hn
  intro q hq pos out
  by_contra! bad
  exact out ((persistent q).mpr ⟨(hn q (mem_range.mpr (by omega))).mp hq,pos⟩)
/-- For exponents at least three the odd geometric quotient is at least the index. -/
theorem index_le_quotient {b n Q : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) (eq : b^n+1=(b+1)*Q) : n ≤ Q := by
  have bound (k : ℕ) (hk : 3 ≤ k) : k*(b+1) ≤ b^k+1 := by
    induction k, hk using Nat.le_induction with
    | base => nlinarith [Nat.mul_le_mul_right (b*b) hb, sq_nonneg (b-2:ℤ)]
    | succ k hk ih =>
      have mono := Nat.pow_le_pow_right (by omega : 0 < b) hk
      have strong : b+1 ≤ b^k := by nlinarith [Nat.mul_le_mul_right (b*b) hb, Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ k)]
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (b^k) hb]
  simpa [eq, Nat.mul_comm (b+1) Q] using bound n hn

/-- After fixing the index residue and the two marked weights, the entire
unused valuation is the sum on the complementary rows. Those rows escape
every finite interval when they have positive weight. -/
theorem select_rows {s Y Z : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ} {w : ℕ → ℕ}
    {D C M : ℕ} (mpos : 0 < M)
    (total : ∀ n, D + ∑ q ∈ S n, w q = C)
    (stable : ∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L)
    (marks : ∀ n, Y n ∈ S n ∧ Z n ∈ S n ∧ Y n ≠ Z n)
    (gy : Tendsto Y atTop atTop) (gz : Tendsto Z atTop atTop) :
    ∃ (P : Finset ℕ) (r A B : ℕ) (f : ℕ → ℕ), StrictMono f ∧ r < M ∧
      (∀ q, q ∈ P ↔ q ∈ L ∧ 0 < w q) ∧
      (∀ n, s (f n) % M = r ∧ w (Y (f n)) = A ∧ w (Z (f n)) = B ∧
        P ⊆ S (f n) ∧ Y (f n) ∉ P ∧ Z (f n) ∉ P) ∧
      ((D + ∑ q ∈ P, w q) + A + B = C ∧
        (∀ n q, q ∈ S (f n) → 0 < w q → q ∈ P ∨ q = Y (f n) ∨ q = Z (f n)) ∨
       (D + ∑ q ∈ P, w q) + A + B < C ∧
        ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧
          ∀ n, W n ∈ S (f n) ∧ 0 < w (W n) ∧ W n ∉ P ∧ W n ≠ Y (f n) ∧ W n ≠ Z (f n)) := by
  have cap (n : ℕ) : ∑ q ∈ S n, w q ≤ C := by have := total n; omega
  obtain ⟨P,pers⟩ := persistent_rows cap stable
  have wp (n q : ℕ) (hq : q ∈ S n) : w q ≤ C :=
    (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hq).trans (cap n)
  let col (n : ℕ) : Fin M × Fin (C+1) × Fin (C+1) :=
    (⟨s n % M,Nat.mod_lt _ mpos⟩,⟨w (Y n),by have := wp n _ (marks n).1; omega⟩,
      ⟨w (Z n),by have := wp n _ (marks n).2.1; omega⟩)
  obtain ⟨v, _, freq⟩ := (frequently_exists_finset (l := (atTop : Filter ℕ))
    (univ : Finset (Fin M × Fin (C+1) × Fin (C+1)))).mp
      ((Eventually.of_forall (fun n => show ∃ v ∈ univ, col n = v from ⟨col n,mem_univ _,rfl⟩)).frequently)
  have incl := (eventually_all_finset P).mpr (fun q hq =>
    (stable q).mono (fun _ hs => hs.mpr ((pers q).mp hq).1))
  have avoid {g : ℕ → ℕ} (h : Tendsto g atTop atTop) : ∀ᶠ n in atTop, g n ∉ P := by
    filter_upwards [h.eventually_ge_atTop (P.sup id+1)] with n hn
    intro hit
    have hh := Finset.le_sup (f := id) hit
    change g n ≤ P.sup id at hh
    omega
  obtain ⟨f,mono,good⟩ := extraction_of_frequently_atTop (freq.and_eventually (incl.and ((avoid gy).and (avoid gz))))
  obtain ⟨r,A,B⟩ := v
  have rows (n : ℕ) : s (f n)%M=r.val ∧ w (Y (f n))=A.val ∧ w (Z (f n))=B.val ∧
      P ⊆ S (f n) ∧ Y (f n) ∉ P ∧ Z (f n) ∉ P := by
    obtain ⟨eq,inc,py,pz⟩ := good n
    exact ⟨congrArg (fun z => z.1.val) eq, congrArg (fun z => z.2.1.val) eq,
      congrArg (fun z => z.2.2.val) eq, fun _ hq => inc _ hq, py,pz⟩
  refine ⟨P,r,A,B,f,mono,r.isLt,pers,rows,?_⟩
  let T n := insert (Y (f n)) (insert (Z (f n)) P)
  have rem (n : ℕ) :
      ((D + ∑ q ∈ P, w q) + A.val+B.val) + (∑ q ∈ S (f n) \ T n, w q) = C := by
    obtain ⟨_,hy,hz,inc,py,pz⟩ := rows n
    obtain ⟨ym,zm,ne⟩ := marks (f n)
    have sub : T n ⊆ S (f n) := insert_subset ym (insert_subset zm inc)
    have decomp := Finset.sum_sdiff (f := w) sub
    have yy : Y (f n) ∉ insert (Z (f n)) P := by simp [py,ne]
    change (∑ q ∈ S (f n) \ T n, w q) + (∑ q ∈ insert (Y (f n)) (insert (Z (f n)) P), w q) = _ at decomp
    rw [sum_insert yy,sum_insert pz,hy,hz] at decomp
    have := total (f n)
    omega
  by_cases exhausted : (D + ∑ q ∈ P, w q) + A.val + B.val = C
  · refine Or.inl ⟨exhausted,?_⟩
    intro n q hq pos
    by_contra! miss
    have ht : q ∉ T n := by simp [T,miss.1, miss.2.1, miss.2.2]
    have hh := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_sdiff.mpr ⟨hq,ht⟩)
    have h := rem n
    omega
  · have deficit : (D + ∑ q ∈ P, w q) + A.val + B.val < C := by have := rem 0; omega
    have more (n : ℕ) : ∃ q, q ∈ S (f n) ∧ 0 < w q ∧ q ∉ P ∧ q ≠ Y (f n) ∧ q ≠ Z (f n) := by
      have pos : 0 < ∑ q ∈ S (f n) \ T n, w q := by have := rem n; omega
      obtain ⟨q,hq,hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
      obtain ⟨hs,ht⟩ := mem_sdiff.mp hq
      simp only [T,mem_insert,not_or] at ht
      exact ⟨q,hs,hpos,ht.2.2,ht.1,ht.2.1⟩
    choose W hw using more
    refine Or.inr ⟨deficit,W,?_,hw⟩
    apply tendsto_atTop.mpr
    intro K
    filter_upwards [mono.tendsto_atTop.eventually (escaping_rows pers stable K)] with n hn
    exact (hn _ (hw n).1 (hw n).2.1 (hw n).2.2.1).le

/-- When the two marked quotients exhaust the moving charge, exclude a divergent index in its fixed residue class. -/
def H1 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    let x := 2^(2^u)
    let σ (v : ℕ) := ∏q∈v.primeFactors,(1+q^v.factorization q)
    Odd c → (∀q∈c.primeFactors,2≤c.factorization q) → t∈c.primeFactors → j.Coprime (t-1) →
    (∀n, let a:=2^u*s n*s n
         let v:=2^a*c
         (s n).Prime ∧ Odd (s n) ∧ max (x+1) t<s n ∧ s n%(t-1)=j ∧
         x^(s n)+1=(x+1)*Y n ∧ (x^(s n))^(s n)+1=(x^(s n)+1)*Z n ∧
         Y n∈S n ∧ Z n∈S n ∧ Y n≠Z n ∧ 4≤(S n).card ∧ S n⊆Icc 3 (σ v) ∧
         (∀q∈S n,q.Prime ∧ ¬q∣v) ∧ σ v*(∏q∈S n,(1+q))=2*v*(∏q∈S n,q)) →
    (∀q,∀ᶠ n in atTop,q∈S n ↔ q∈L) →
    Tendsto (fun K : ℕ => ∏q∈(range (2^K)).filter (·∈L),((q:ℝ)+1)/q) atTop (𝓝 (2*(c:ℝ)/σ c)) →
    (∃(I D : Finset ℕ)(Q e : ℕ → ℕ → ℕ),2≤I.card ∧ L=(D:Set ℕ)∪{q | ∃i∈I,q∈Set.range (Q i)} ∧
      (∀i∈I,∀n,Q i n∉D) ∧ (∀i∈I,∀j∈I,i≠j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
      ∀i∈I,∀n,0<e i n ∧ Q i (n+1)+1=2^(e i n)*Q i n) →
    t∣x+1 → (t∈([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ) → t=x+1 ∧ t∈([3,5,17,257] : List ℕ)) → (∀n,t∣s n+1 ∧ ∀k : ℕ,(t^k∣Y n+1 ∧ t^k∣Z n+1) ↔ t^k∣x+1 ∧ t^k∣s n+1) →
    let w := fun q : ℕ => (q+1).factorization t
    let C := c.factorization t
    let D := (σ c).factorization t + (x+1).factorization t
    let b := -(x:ℤ)
    ∀ (P : Finset ℕ) (r A B : ℕ), r < t^(C+1) →
      (∀ q, q ∈ P ↔ q ∈ L ∧ 0 < w q) →
      (∀ n, s n % (t^(C+1)) = r ∧ w (Y n) = A ∧ w (Z n) = B ∧
        P ⊆ S n ∧ Y n ∉ P ∧ Z n ∉ P) →
      (∀ k ≤ C+1,
        (k ≤ A ↔ (∑ z ∈ range (r), (b)^z) ≡ -1 [ZMOD (t:ℤ)^k]) ∧
        (k ≤ B ↔ (∑ z ∈ range (r), (b^r)^z) ≡ -1 [ZMOD (t:ℤ)^k])) →
      (D + ∑ q ∈ P, w q) + A + B = C →
      (∀ n q, q ∈ S n → 0 < w q → q ∈ P ∨ q = Y n ∨ q = Z n) →
      ¬Tendsto s atTop atTop

/-- With positive remaining charge, exclude a divergent index in the presence
of a third prime tending to infinity whose successor is divisible by t. -/
def H2 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    let x := 2^(2^u)
    let σ (v : ℕ) := ∏q∈v.primeFactors,(1+q^v.factorization q)
    Odd c → (∀q∈c.primeFactors,2≤c.factorization q) → t∈c.primeFactors → j.Coprime (t-1) →
    (∀n, let a:=2^u*s n*s n
         let v:=2^a*c
         (s n).Prime ∧ Odd (s n) ∧ max (x+1) t<s n ∧ s n%(t-1)=j ∧
         x^(s n)+1=(x+1)*Y n ∧ (x^(s n))^(s n)+1=(x^(s n)+1)*Z n ∧
         Y n∈S n ∧ Z n∈S n ∧ Y n≠Z n ∧ 4≤(S n).card ∧ S n⊆Icc 3 (σ v) ∧
         (∀q∈S n,q.Prime ∧ ¬q∣v) ∧ σ v*(∏q∈S n,(1+q))=2*v*(∏q∈S n,q)) →
    (∀q,∀ᶠ n in atTop,q∈S n ↔ q∈L) →
    Tendsto (fun K : ℕ => ∏q∈(range (2^K)).filter (·∈L),((q:ℝ)+1)/q) atTop (𝓝 (2*(c:ℝ)/σ c)) →
    (∃(I D : Finset ℕ)(Q e : ℕ → ℕ → ℕ),2≤I.card ∧ L=(D:Set ℕ)∪{q | ∃i∈I,q∈Set.range (Q i)} ∧
      (∀i∈I,∀n,Q i n∉D) ∧ (∀i∈I,∀j∈I,i≠j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
      ∀i∈I,∀n,0<e i n ∧ Q i (n+1)+1=2^(e i n)*Q i n) →
    t∣x+1 → (t∈([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ) → t=x+1 ∧ t∈([3,5,17,257] : List ℕ)) → (∀n,t∣s n+1 ∧ ∀k : ℕ,(t^k∣Y n+1 ∧ t^k∣Z n+1) ↔ t^k∣x+1 ∧ t^k∣s n+1) →
    let w := fun q : ℕ => (q+1).factorization t
    let C := c.factorization t
    let D := (σ c).factorization t + (x+1).factorization t
    let b := -(x:ℤ)
    ∀ (P : Finset ℕ) (r A B : ℕ), r < t^(C+1) →
      (∀ q, q ∈ P ↔ q ∈ L ∧ 0 < w q) →
      (∀ n, s n % (t^(C+1)) = r ∧ w (Y n) = A ∧ w (Z n) = B ∧
        P ⊆ S n ∧ Y n ∉ P ∧ Z n ∉ P) →
      (∀ k ≤ C+1,
        (k ≤ A ↔ (∑ z ∈ range (r), (b)^z) ≡ -1 [ZMOD (t:ℤ)^k]) ∧
        (k ≤ B ↔ (∑ z ∈ range (r), (b^r)^z) ≡ -1 [ZMOD (t:ℤ)^k])) →
      (D + ∑ q ∈ P, w q) + A + B < C →
      (∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧
        ∀ n, W n ∈ S n ∧ 0 < w (W n) ∧ W n ∉ P ∧ W n ≠ Y n ∧ W n ≠ Z n) →
      ¬Tendsto s atTop atTop

/-- The exact persistent budget recovers the parent's bound for every
finite subset of the limit support. -/
theorem prefix_bound {t x K C A B : ℕ} {P : Finset ℕ} {L : Set ℕ}
    (kpos : K ≠ 0) (ha : 0 < A) (hb : 0 < B)
    (pers : ∀ q, q ∈ P ↔ q ∈ L ∧ 0 < (q+1).factorization t)
    (budget : ((K.factorization t + (x+1).factorization t) +
      ∑ q ∈ P, (q+1).factorization t) + A + B ≤ C) :
    ∀ E : Finset ℕ, (E:Set ℕ) ⊆ L →
      (K*(∏ q ∈ E, (1+q))).factorization t + ((x+1).factorization t+2) ≤ C := by
  intro E incl
  let w (q : ℕ) := (q+1).factorization t
  have sub : E.filter (fun q => w q ≠ 0) ⊆ P := by
    intro q h
    obtain ⟨hq,pos⟩ := mem_filter.mp h
    exact (pers q).mpr ⟨incl hq,Nat.pos_of_ne_zero pos⟩
  have le : ∑ q ∈ E, w q ≤ ∑ q ∈ P, w q := by
    rw [← Finset.sum_filter_ne_zero (f := w) E]
    exact Finset.sum_le_sum_of_subset sub
  have ep : (∏ q ∈ E, (1+q)) ≠ 0 := (Finset.prod_pos (fun q _ => by omega)).ne'
  rw [Nat.factorization_mul kpos ep,Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q (_ : q ∈ E) => show 1+q ≠ 0 by omega)]
  have swap : (∑ q ∈ E, (1+q).factorization t) = ∑ q ∈ E, w q :=
    sum_congr rfl (fun q _ => by dsimp [w]; rw [Nat.add_comm 1 q])
  rw [swap]
  change ((K.factorization t + (x+1).factorization t) + ∑ q ∈ P, w q) + A + B ≤ C at budget
  omega

theorem converse (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1.H1) : H1 ∧ H2 := by
  constructor <;>
    intro c u t j s Y Z S L x σ co kernel tm jc sample stable gain rays tx small both w C D b P r A B hr pers rows tests budget rest
  all_goals
    apply parent c u t j s Y Z S L co kernel tm jc sample stable gain rays tx small both
    have tp := Nat.prime_of_mem_primeFactors tm
    have h := ((both 0).2 1).mpr (by simpa using And.intro tx (both 0).1)
    simp only [pow_one] at h
    have ay := tp.factorization_pos_of_dvd (Nat.succ_ne_zero _) h.1
    have bz := tp.factorization_pos_of_dvd (Nat.succ_ne_zero _) h.2
    have ah := (rows 0).2.1
    have bh := (rows 0).2.2.1
    change (Y 0+1).factorization t = A at ah
    change (Z 0+1).factorization t = B at bh
    have kp : σ c ≠ 0 := (Finset.prod_pos (fun q (_ : q ∈ c.primeFactors) =>
      show 0 < 1+q^c.factorization q by positivity)).ne'
    apply prefix_bound kp (ah ▸ ay : 0<A) (bh ▸ bz : 0<B) pers
    exact budget.le

/-- A single index residue computes both marked valuations through the
entire precision available in the core. -/
theorem local_tests {x t C r s Y Z A B : ℕ} (to' : Odd t) (tx : t ∣ x+1) (tp : t.Prime)
    (res : s % (t^(C+1)) = r) (ho : Odd s) (eq : x^s+1=(x+1)*Y) (eq' : (x^s)^s+1=(x^s+1)*Z)
    (wy : (Y+1).factorization t=A) (wz : (Z+1).factorization t=B) :
    ∀ k ≤ C+1, (k ≤ A ↔ (∑ z ∈ range (r), (-(x:ℤ))^z) ≡ -1 [ZMOD (t:ℤ)^k]) ∧
      (k ≤ B ↔ (∑ z ∈ range (r), ((-(x:ℤ))^r)^z) ≡ -1 [ZMOD (t:ℤ)^k]) := by
  let b := -(x:ℤ)
  have hb : 1 ≡ b [ZMOD (t:ℤ)] := by
    have hh : (t:ℤ) ∣ (x:ℤ)+1 := by exact_mod_cast tx
    simpa [Int.modEq_iff_dvd,b,← neg_add'] using (dvd_neg.mpr hh)
  intro k hk
  have rr : s ≡ r [MOD t^k] := by
    apply Nat.ModEq.of_dvd (pow_dvd_pow t hk)
    change s % _ = r % _
    rw [← res, Nat.mod_mod]
  have hY := (digit_isometry (F := fun v => (∑ z ∈ range (v), (b)^z)) (linear_step to' hb) k s r).mpr rr
  have hZ := (digit_isometry (F := fun v => (∑ z ∈ range (v), (b^v)^z)) (nested_step to' hb) k s r).mpr rr
  have gy : (Y:ℤ)=(∑ z ∈ range (s), (b)^z) := odd_geom ho eq
  have gz : (Z:ℤ)=(∑ z ∈ range (s), (b^s)^z) := by
    rw [show b^s = -((x^s:ℕ):ℤ) by simp [b,ho.neg_pow]]
    exact odd_geom ho eq'
  rw [← gy] at hY
  rw [← gz] at hZ
  have criterion (Q : ℕ) : k ≤ (Q+1).factorization t ↔ (Q:ℤ) ≡ -1 [ZMOD (t:ℤ)^k] := by
    rw [← tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero Q), Int.modEq_iff_dvd,
      show -1-(Q:ℤ) = -((Q:ℤ)+1) by ring, dvd_neg]
    exact_mod_cast Iff.rfl
  rw [← wy, ← wz, criterion Y, criterion Z]
  exact ⟨⟨fun h => hY.symm.trans h,fun h => hY.trans h⟩,
    ⟨fun h => hZ.symm.trans h,fun h => hZ.trans h⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1.H1 := by
  intro full extra c u t j s Y Z S L x σ co kernel tm jc sample stable gain rays tx small both _ grow
  let w := fun q : ℕ => (q+1).factorization t
  let C := c.factorization t
  let D := (σ c).factorization t + (x+1).factorization t
  let M := t^(C+1)
  have tp := Nat.prime_of_mem_primeFactors tm
  have tc := Nat.dvd_of_mem_primeFactors tm
  have nt : t ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr co) (even_iff_two_dvd.mpr tc)
  have to' := tp.odd_of_ne_two nt
  have xpos : 2 ≤ x := Nat.le_pow (by positivity)
  have total (n : ℕ) : D + ∑ q ∈ S n, w q = C := by
    obtain ⟨sp,odd,high,_,ey,ez,ym,zm,ne,_,_,simple,bal⟩ := sample n
    let a := 2^u*s n*s n
    have aa : 0 < a := by dsimp [a]; exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) sp.pos) sp.pos
    have bin : 2^a+1=(x+1)*Y n*Z n := by
      change 2^(2^u*s n*s n)+1=_
      rw [pow_mul 2 (2^u*s n) (s n), pow_mul 2 (2^u) (s n)]
      change (x^(s n))^(s n)+1=_
      rw [ez,ey]
    exact exact_charge co aa tp tc nt bin simple ym zm bal
  have members (n : ℕ) : Y n ∈ S n ∧ Z n ∈ S n ∧ Y n ≠ Z n := by
    obtain ⟨_,_,_,_,_,_,ym,zm,ne,_⟩ := sample n
    exact ⟨ym,zm,ne⟩
  have bounds (n : ℕ) : s n ≤ Y n ∧ s n ≤ Z n := by
    obtain ⟨sp,ho,high,_,ey,ez,_⟩ := sample n
    have sx : x+1 < s n := (le_max_left _ _).trans_lt high
    have bx : 2 ≤ x^(s n) := xpos.trans (Nat.le_pow sp.pos)
    exact ⟨index_le_quotient xpos (by omega) ey,index_le_quotient bx (by omega) ez⟩
  have gy := tendsto_atTop_mono (fun n => (bounds n).1) grow
  have gz := tendsto_atTop_mono (fun n => (bounds n).2) grow
  obtain ⟨P,r,A,B,f,mono,hr,pers,row,split⟩ := select_rows (s:=s) (M:=M)
    (pow_pos tp.pos _) total stable members gy gz
  have pass (n : ℕ) := sample (f n)
  have stab (q : ℕ) := mono.tendsto_atTop.eventually (stable q)
  have tests := local_tests (C:=C) to' tx tp (row 0).1 (pass 0).2.1
    (pass 0).2.2.2.2.1 (pass 0).2.2.2.2.2.1 (row 0).2.1 (row 0).2.2.1
  rcases split with ⟨eq, only⟩ | ⟨lt, more⟩
  · exact full c u t j (s ∘ f) (Y ∘ f) (Z ∘ f) (S ∘ f) L co kernel tm jc pass stab
      gain rays tx small (fun n => both (f n)) P r A B hr pers row tests eq only
      (grow.comp mono.tendsto_atTop)
  · exact extra c u t j (s ∘ f) (Y ∘ f) (Z ∘ f) (S ∘ f) L co kernel tm jc pass stab
      gain rays tx small (fun n => both (f n)) P r A B hr pers row tests lt more
      (grow.comp mono.tendsto_atTop)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H1_R1
