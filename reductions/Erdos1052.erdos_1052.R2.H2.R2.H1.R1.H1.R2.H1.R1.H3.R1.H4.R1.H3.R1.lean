import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Exact simultaneous lifting of both geometric-quotient marks. Parent setup and finite-prefix inequality by strantalis (PR 66538), with the underlying unitary product credited to Progren and the dyadic base to defvs. -/

-- uses note #347043
/-- Base-two obstruction from perturbedmuffin, desk note 347043. -/
lemma OMA.baseTwoDoubleDivisibility (s t Y Z : ℕ) (hs : Odd s)
    (hY : 2^s + 1 = 3*Y) (hZ : (2^s)^s + 1 = (2^s+1)*Z)
    (htY : t ∣ Y+1) (htZ : t ∣ Z+1) : t ∣ 18 := by
  have hy : (Y : ZMod t) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (Y+1) t).2 htY
  have hz : (Z : ZMod t) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (Z+1) t).2 htZ
  have h1 : (2 : ZMod t)^s + 1 = 3*Y := by
    simpa using congrArg (Nat.cast : ℕ → ZMod t) hY
  have h2 : ((2 : ZMod t)^s)^s + 1 = ((2 : ZMod t)^s+1)*Z := by
    simpa using congrArg (Nat.cast : ℕ → ZMod t) hZ
  have hp : (2 : ZMod t)^s = -4 := by linear_combination h1 + 3*hy
  have hpp : ((2 : ZMod t)^s)^s = 2 := by
    linear_combination h2 + ((2 : ZMod t)^s + 1)*hz - hp
  have hn : ((2 : ZMod t)^s)^s = -16 := calc
    _ = (-(2 : ZMod t)^2)^s := congrArg (· ^ s) (hp.trans (by norm_num))
    _ = -(((2 : ZMod t)^s)^2) := by
      rw [hs.neg_pow, ←pow_mul, Nat.mul_comm 2 s, pow_mul]
    _ = -16 := by rw [hp]; norm_num
  apply (ZMod.natCast_eq_zero_iff 18 t).mp
  change (18 : ZMod t) = 0
  linear_combination hn - hpp

/-- Base-four quotient factorization from the same note. -/
lemma OMA.baseFourQuotientNotPrime (s Y : ℕ) (hs : Odd s) (hlarge : 5 < s)
    (hY : 4^s + 1 = 5*Y) : ¬ Y.Prime := by
  rintro hprime
  obtain ⟨k, rfl⟩ := hs
  let a := 2^k
  have ha : 4 ≤ a := by
    change 2^2 ≤ 2^k
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 4^(2*k+1) = 4*a^4 := by
    dsimp [a]
    rw [pow_succ, show (4 : ℕ) = 2^2 by decide, ←pow_mul, ←pow_mul]
    ring_nf
  let small := 2*a^2 + 1 - 2*a
  let large := 2*a^2 + 1 + 2*a
  have ha2 : a*4 ≤ a^2 := by nlinarith [Nat.mul_le_mul_left a ha]
  have hsmall : 5 < small := by dsimp [small]; omega
  have hlarge' : 5 < large := by dsimp [large]; omega
  have hsub : small + 2*a = 2*a^2 + 1 := by dsimp [small]; omega
  have hfac : small * large = 5*Y := by
    rw [← hY, hpow]
    dsimp [large]
    nlinarith [congrArg (fun z : ℕ => z * (2*a^2+1+2*a)) hsub]
  have hd : Y ∣ small*large := hfac.symm ▸ dvd_mul_left Y 5
  rcases hprime.dvd_mul.mp hd with hd | hd
  · have hy := Nat.le_of_dvd (by omega : 0 < small) hd
    nlinarith [Nat.mul_le_mul_right large hy, Nat.mul_le_mul_left Y hlarge', hprime.pos]
  · have hy := Nat.le_of_dvd (by omega : 0 < large) hd
    nlinarith [Nat.mul_le_mul_left small hy, Nat.mul_le_mul_right Y hsmall, hprime.pos]

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H3_R1
open Finset Filter Topology Classical

/-- On a fixed nonzero residue class, raising to a power prime to t
preserves congruence at every higher power of t. -/
theorem lift_cancel {t : ℕ} (tp : t.Prime) (to' : Odd t) {a b : ℤ} {h : ℕ}
    (res : (t:ℤ) ∣ a-b) (unit : ¬(t:ℤ) ∣ a) (nh : ¬t∣h) (k : ℕ) :
    (t:ℤ)^k ∣ a^h-b^h ↔ (t:ℤ)^k ∣ a-b := by
  rw [pow_dvd_iff_le_emultiplicity,pow_dvd_iff_le_emultiplicity,
    Int.emultiplicity_pow_sub_pow tp to' res unit h,emultiplicity_eq_zero.mpr nh,add_zero]

/-- A congruence between two given residues can be checked on their powers
in the finite ring, including when k is zero. -/
theorem lift_cast {t : ℕ} (tp : t.Prime) (to' : Odd t) {a b : ℤ} {h : ℕ}
    (res : (a : ZMod t)=(b : ZMod t)) (unit : (a : ZMod t)≠0) (nh : ¬t∣h) (k : ℕ) :
    (a : ZMod (t^k))^h=(b : ZMod (t^k))^h ↔ (a : ZMod (t^k))=(b : ZMod (t^k)) := by
  have iff_cast (A B : ℤ) (m : ℕ) : (A : ZMod m)=(B : ZMod m) ↔ (m:ℤ) ∣ A-B := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.symm
  have h1 := lift_cancel tp to' ((iff_cast a b t).mp res)
    (fun hit => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hit)) nh k
  simpa only [← Int.cast_pow,iff_cast,Nat.cast_pow] using
    (show (((a^h:ℤ):ZMod (t^k))=((b^h:ℤ):ZMod (t^k))) ↔
       ((a:ZMod (t^k))=(b:ZMod (t^k))) from by
        rw [iff_cast,iff_cast,Nat.cast_pow];exact h1)

/-- Raising a unit congruent to one to an exponent prime to t
does not create any additional digits equal to one. -/
theorem lift_one {t h A : ℕ} (tp : t.Prime) (to' : Odd t)
    (res : (A:ZMod t)=1) (nh : ¬t∣h) (k : ℕ) :
    (A:ZMod (t^k))^h=1 ↔ (A:ZMod (t^k))=1 := by
  simpa using lift_cast (a:=(A:ℤ)) (b:=1) tp to' (by simpa using res)
    (by simpa [res] using (show (1:ZMod t)≠0 from by
      let : Fact t.Prime := ⟨tp⟩
      exact one_ne_zero)) nh k

/-- The exact cost of the exponent in a principal unit. -/
theorem return_depth {t A h : ℕ} (tp : t.Prime) (to' : Odd t) (large : 1<A)
    (res : (A:ZMod t)=1) (hh : h≠0) (k : ℕ) :
    (A:ZMod (t^k))^h=1 ↔ k≤(A-1).factorization t+h.factorization t := by
  let : Fact t.Prime := ⟨tp⟩
  have to_div (a m : ℕ) (ha : 1≤a) : (a:ZMod m)=1 ↔ m∣a-1 := by
    rw [←ZMod.natCast_eq_zero_iff, Nat.cast_sub ha,Nat.cast_one,sub_eq_zero]
  have lt : 1 < A^h := Nat.one_lt_pow hh large
  have val := padicValNat.pow_sub_pow to' large ((to_div A t (by omega)).mp res)
    (fun hit => one_ne_zero (res ▸ (ZMod.natCast_eq_zero_iff _ _).mpr hit)) hh
  rw [one_pow] at val
  rw [←Nat.cast_pow,to_div _ _ lt.le,tp.pow_dvd_iff_le_factorization (by omega)]
  simpa only [Nat.factorization_def _ tp] using (Iff.of_eq (congrArg (k ≤ ·) val))

/-- The base 2 and all its dyadic iterates have the same Fermat valuation
at an odd prime. -/
theorem fermat_depth {t : ℕ} (tp : t.Prime) (nt : t≠2) (u : ℕ) :
    ((2^(2^u))^(t-1)-1).factorization t=(2^(t-1)-1).factorization t := by
  let : Fact t.Prime := ⟨tp⟩
  have nz : (2:ZMod t)≠0 := by
    change ((2:ℕ):ZMod t)≠0
    exact fun h => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have res := ZMod.pow_card_sub_one_eq_one nz
  have ll := tp.two_le
  have large : 1<(2:ℕ)^(t-1) := Nat.one_lt_pow (by omega) (by decide)
  have nd : ¬t∣2^(t-1) := fun h => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow h))
  have dv : t∣2^(t-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub large.le];push_cast;rw [res];ring
  have val := padicValNat.pow_sub_pow (tp.odd_of_ne_two nt) large dv nd (Nat.two_pow_pos u).ne'
  have zero := Nat.factorization_eq_zero_of_not_dvd (fun h : t∣2^u => nt
    ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow h)))
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  simpa only [one_pow,←Nat.factorization_def _ tp,zero,add_zero] using val

/-- The external denominators may be cancelled at every prime-power precision. -/
theorem each_numerator {t x s Y Z : ℕ} (tp : t.Prime) (ext : ¬t∣x+1)
    (ey : x^s+1=(x+1)*Y) (ez : (x^s)^s+1=(x^s+1)*Z) (first : t∣Y+1) (k : ℕ) :
    let v : ZMod (t^k) := x
    (t^k∣Y+1 ↔ v^s+v+2=0) ∧ (t^k∣Z+1 ↔ (v^s)^s+v^s+2=0) := by
  intro v
  have e1 : (x+1)*(Y+1)=x^s+x+2 := by nlinarith only [ey]
  have e2 : (x^s+1)*(Z+1)=(x^s)^s+x^s+2 := by nlinarith only [ez]
  have res : t∣x^s+x+2 := e1 ▸ dvd_mul_of_dvd_right first _
  have ext' : ¬t∣x^s+1 := by
    intro hit
    apply ext
    have h : t∣(x^s+1)+(x+1) := by convert res using 1; omega
    exact (Nat.dvd_add_right hit).mp h
  have test {D T V : ℕ} (unit : ¬t∣D) (eq : D*(T+1)=V) :
      t^k∣T+1 ↔ (V:ZMod (t^k))=0 := by
    rw [ZMod.natCast_eq_zero_iff,←eq]
    exact ⟨fun h => dvd_mul_of_dvd_right h _, fun h =>
      ((tp.coprime_iff_not_dvd.mpr unit).pow_left k).dvd_of_dvd_mul_left h⟩
  exact ⟨by simpa [v] using test ext e1,by simpa [v] using test ext' e2⟩

/-- At any precision, the two marked quotients give a reflected power
and a return to the initial residue. The units in the denominators are essential. -/
theorem marks_return {t x s Y Z : ℕ} (tp : t.Prime) (ext : ¬t∣x+1)
    (ey : x^s+1=(x+1)*Y) (ez : (x^s)^s+1=(x^s+1)*Z) (first : t∣Y+1) (k : ℕ) :
    let v : ZMod (t^k) := x
    (t^k∣Y+1 ∧ t^k∣Z+1) ↔ v^s=-(v+2) ∧ (v^s)^s=v := by
  intro v
  obtain ⟨l,r⟩ := each_numerator tp ext ey ez first k
  rw [l,r]
  change (_:Prop) ↔ (x:ZMod (t^k))^s = -((x:ZMod (t^k))+2) ∧ _
  constructor
  · rintro ⟨hy,hz⟩
    exact ⟨by linear_combination hy,by dsimp [v];linear_combination hz-hy⟩
  · rintro ⟨hy,hz⟩
    dsimp [v] at hz
    exact ⟨by linear_combination hy,by linear_combination hy+hz⟩

/-- Simultaneous lifting can be tested on positive natural bases by raising
the reflected pair to the even power t−1. On their known residue classes
this discards no t-adic precision. -/
theorem two_power_tests {t x s Y Z : ℕ} (tp : t.Prime) (to' : Odd t) (nx : ¬t∣x)
    (ext : ¬t∣x+1) (ey : x^s+1=(x+1)*Y) (ez : (x^s)^s+1=(x^s+1)*Z)
    (first : t∣Y+1) (second : t∣Z+1) (k : ℕ) :
    let A : ZMod (t^k) := (x:ZMod (t^k))^(t-1)
    let C : ZMod (t^k) := ((x:ZMod (t^k))+2)^(t-1)
    (t^k∣Y+1 ∧ t^k∣Z+1) ↔ A^s=C ∧ A^(s*s)=A := by
  intro A C
  let : Fact t.Prime := ⟨tp⟩
  have low := tp.two_le
  have nh : ¬ t∣t-1 := fun h => (Nat.le_of_dvd (by omega : 0<t-1) h).not_gt (by omega)
  have par : Even (t-1) := by obtain ⟨z,hz⟩ := to'; exact ⟨z,by omega⟩
  have nz : (x:ZMod t)≠0 := fun h => nx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let raw (m : ℕ) := (x:ZMod m)^s = -((x:ZMod m)+2) ∧ ((x:ZMod m)^s)^s=x
  have h0 : raw (t^1) := (marks_return tp ext ey ez first 1).mp (by simpa using And.intro first second)
  rw [pow_one] at h0
  have a1 := lift_cast (a:=(x:ℤ)^s) (b:=-((x:ℤ)+2)) tp to' (by push_cast; exact h0.1)
    (by push_cast; exact pow_ne_zero _ nz) nh k
  have a2 := lift_cast (a:=((x:ℤ)^s)^s) (b:=(x:ℤ)) tp to' (by push_cast; exact h0.2)
    (by push_cast; exact pow_ne_zero _ (pow_ne_zero _ nz)) nh k
  push_cast at a1 a2
  rw [par.neg_pow] at a1
  have swap (r : ZMod (t^k)) (i j : ℕ) : (r^i)^j=(r^j)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have rr := marks_return tp ext ey ez first k
  change (_ ↔ (x:ZMod (t^k))^s = -((x:ZMod (t^k))+2) ∧ ((x:ZMod (t^k))^s)^s=x) at rr
  rw [rr,←a1,←a2]
  dsimp [A,C]
  rw [swap _ s (t-1),swap _ s (t-1),swap _ s (t-1),pow_mul]

/-- The multiplicative return breaks into two coprime directions. On the
chosen direction the exponent not divisible by t can be cancelled. -/
theorem direction_return {t A s : ℕ} (tp : t.Prime) (to' : Odd t)
    (large : 1<s) (res : (A:ZMod t)=1) (k : ℕ) (minus : Bool)
    (other : ¬t∣(if minus then s-1 else s+1)) :
    let a : ZMod (t^k) := A
    let n := if minus then s+1 else s-1
    a^(s*s)=a ↔ a^n=1 := by
  intro a n
  have na : ¬t∣A := by
    intro hit
    have : Fact t.Prime := ⟨tp⟩
    exact one_ne_zero (res ▸ (ZMod.natCast_eq_zero_iff _ _).mpr hit)
  have unit : IsUnit a := (ZMod.isUnit_iff_coprime A _).mpr ((tp.coprime_iff_not_dvd.mpr na).symm.pow_right k)
  have idn : (s-1)*(s+1)+1=s*s := by
    have e : s-1+1=s := by omega
    nlinarith [congrArg (· * (s+1)) e]
  have cut : a^(s*s)=a ↔ a^((s-1)*(s+1))=1 := by
    rw [←idn,pow_succ]
    simpa only [one_mul] using (unit.mul_left_inj (b:=a^((s-1)*(s+1))) (c:=1))
  rw [cut]
  cases minus with
  | false =>
    rw [pow_mul]
    simpa [n,a] using lift_one (A:=A^(s-1)) tp to' (by push_cast;rw [res,one_pow]) other k
  | true =>
    rw [Nat.mul_comm (s-1),pow_mul]
    simpa [n,a] using lift_one (A:=A^(s+1)) tp to' (by push_cast;rw [res,one_pow]) other k

/-- A fixed nonzero natural difference supplies a finite ceiling. -/
theorem difference_depth {t X B : ℕ} (tp : t.Prime) (lt : B<X) (k : ℕ) :
    (X:ZMod (t^k))=B ↔ k≤(X-B).factorization t := by
  rw [←tp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt lt),←ZMod.natCast_eq_zero_iff,
    Nat.cast_sub lt.le,sub_eq_zero]

/-- Closed formula for the whole common depth in either sign. The two
Fermat-power differences in the ceiling are independent of s. -/
theorem shared_depth {t x s Y Z : ℕ} (tp : t.Prime) (to' : Odd t) (nx : ¬t∣x)
    (ext : ¬t∣x+1) (hx : 2≤x) (hs : 1<s)
    (ey : x^s+1=(x+1)*Y) (ez : (x^s)^s+1=(x^s+1)*Z)
    (first : t∣Y+1) (second : t∣Z+1) (minus : Bool)
    (other : ¬t∣(if minus then s-1 else s+1)) (k : ℕ) :
    let A := x^(t-1)
    let C := (x+2)^(t-1)
    let B := if minus then A*C-1 else C-A
    let n := if minus then s+1 else s-1
    (t^k∣Y+1 ∧ t^k∣Z+1) ↔ k≤B.factorization t ∧ k≤(A-1).factorization t+n.factorization t := by
  intro A C B n
  let : Fact t.Prime := ⟨tp⟩
  have lo := tp.two_le
  have ep : t-1≠0 := by omega
  have apos : 1<A := Nat.one_lt_pow ep hx
  have gt : A<C := Nat.pow_lt_pow_left (by omega) ep
  have prodpos : 1<A*C := by nlinarith
  have nz : (x:ZMod t)≠0 := fun h => nx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have res : (A:ZMod t)=1 := by dsimp [A];push_cast;exact ZMod.pow_card_sub_one_eq_one nz
  have ret := direction_return tp to' hs res k minus other
  have hn : n≠0 := by cases minus <;> simp [n]; omega
  have vr := return_depth tp to' apos res hn k
  have start := two_power_tests tp to' nx ext ey ez first second k
  let a : ZMod (t^k) := A
  let c : ZMod (t^k) := C
  have eq : (t^k∣Y+1 ∧ t^k∣Z+1) ↔ a^s=c ∧ a^n=1 := by
    dsimp only at start ret
    change (t^k∣Y+1 ∧ t^k∣Z+1) ↔ (A:ZMod (t^k))^s=(C:ZMod (t^k)) ∧ (A:ZMod (t^k))^n=1
    rw [←ret]; simpa [A,C] using start
  rw [eq,←vr]
  cases minus with
  | false =>
    change (a^s=c ∧ a^(s-1)=1) ↔ k≤(C-A).factorization t ∧ a^(s-1)=1
    rw [←difference_depth tp gt]
    have fix (ret : a^(s-1)=1) : a^s=a := calc
      _ = a^(s-1+1) := by rw [Nat.sub_add_cancel hs.le]
      _ = a := by rw [pow_succ,ret,one_mul]
    exact ⟨fun h => ⟨h.1.symm.trans (fix h.2),h.2⟩,fun h => ⟨(fix h.2).trans h.1.symm,h.2⟩⟩
  | true =>
    change (a^s=c ∧ a^(s+1)=1) ↔ k≤(A*C-1).factorization t ∧ a^(s+1)=1
    rw [←difference_depth tp prodpos,Nat.cast_mul,Nat.cast_one]
    have fix (ret : a^(s+1)=1) : a^s*a=1 := by simpa only [pow_succ] using ret
    constructor
    · rintro ⟨h,g⟩
      exact ⟨by change a*c=1;rw [mul_comm,←h,fix g],g⟩
    · rintro ⟨h,g⟩
      change a*c=1 at h
      exact ⟨by calc
        a^s = a^s*(a*c) := by rw [h,mul_one]
        _ = c := by rw [←mul_assoc,fix g,one_mul],g⟩

/-- Below the depth of the multiplicative return the two numerator tests
agree individually. This pins down both valuations when the fixed ceiling
is reached strictly before the return depth. -/
theorem agreement {t x s Y Z : ℕ} (tp : t.Prime) (to' : Odd t) (nx : ¬t∣x)
    (ext : ¬t∣x+1) (hx : 2≤x) (hs : 1<s)
    (ey : x^s+1=(x+1)*Y) (ez : (x^s)^s+1=(x^s+1)*Z)
    (first : t∣Y+1) (second : t∣Z+1) (minus : Bool)
    (other : ¬t∣(if minus then s-1 else s+1)) (k : ℕ)
    (bound : k≤(x^(t-1)-1).factorization t+(if minus then s+1 else s-1).factorization t) :
    t^k∣Y+1 ↔ t^k∣Z+1 := by
  let : Fact t.Prime := ⟨tp⟩
  have lo := tp.two_le
  have ep : t-1≠0 := by omega
  have nh : ¬ t∣t-1 := fun h => (Nat.le_of_dvd (by omega : 0<t-1) h).not_gt (by omega)
  have nz : (x:ZMod t)≠0 := fun h => nx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let A := x^(t-1)
  let n := if minus then s+1 else s-1
  have apos : 1<A := Nat.one_lt_pow ep hx
  have res : (A:ZMod t)=1 := by dsimp [A];push_cast;exact ZMod.pow_card_sub_one_eq_one nz
  have hn : n≠0 := by cases minus <;> simp [n]; omega
  have back := (direction_return tp to' hs res k minus other).mpr ((return_depth tp to' apos res hn k).mpr bound)
  let raw (m : ℕ) := ((x:ZMod m)^s)^s=x
  have low : raw (t^1) := ((marks_return tp ext ey ez first 1).mp (by simpa using And.intro first second)).2
  rw [pow_one] at low
  have a2 := lift_cast (a:=((x:ℤ)^s)^s) (b:=(x:ℤ)) tp to' (by push_cast;exact low)
    (by push_cast; exact pow_ne_zero _ (pow_ne_zero _ nz)) nh k
  push_cast at a2
  have r := a2.mp (by
    have ee : s*(s*(t-1))=(t-1)*(s*s) := by ring
    rw [←pow_mul,←pow_mul,ee,pow_mul]
    simpa [A] using back)
  obtain ⟨l,h⟩ := each_numerator tp ext ey ez first k
  rw [l,h,r,add_comm ((x:ZMod (t^k))^s)]

/-- In the last digit of precision r+1 a discrepancy of exact depth r
vanishes after multiplication exactly for coefficients divisible by t. -/
theorem last_digit {t r : ℕ} (tp : t.Prime) (B E : ℤ) (dv : (t:ℤ)^r∣B)
    (stop : ¬(t:ℤ)^(r+1)∣B) :
    ((B*E:ℤ):ZMod (t^(r+1)))=0 ↔ (E:ZMod t)=0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,pow_succ]
  obtain ⟨z,rfl⟩ := dv
  have nz : (t:ℤ)^r≠0 := pow_ne_zero _ (by exact_mod_cast tp.ne_zero)
  have no : ¬(t:ℤ)∣z := by
    intro h
    exact stop (by rw [pow_succ];exact mul_dvd_mul_left _ h)
  rw [mul_assoc,mul_dvd_mul_iff_left nz]
  exact ⟨fun h => ((Nat.prime_iff_prime_int.mp tp).dvd_mul.mp h).resolve_left no,fun h => dvd_mul_of_dvd_right h _⟩

/-- Linearization of a positive integral power about a square-zero increment. -/
theorem first_order {R : Type*} [CommRing R] (y d : R) (sq : d^2=0) (n : ℕ) :
    (y+d)^(n+1)=y^(n+1)+((n: R)+1)*y^n*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (y+d) (n+1),ih,Nat.cast_succ,pow_succ y (n+1),pow_succ y n]
    linear_combination ((n:R)+1)*y^n*sq

/-- The cleared multiplicative relation gives the linear relation between
the first discrepancy and the second numerator. -/
theorem tangent_relation {R : Type*} [CommRing R] (x y u v : R) (uy : IsUnit y)
    (sq : (u-y)^2=0) {h : ℕ} (hp : h≠0) (sync : v*y^h=x*u^h) :
    y*((v-x)+(u-y))=(y+x*(h:R))*(u-y) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have step := first_order y (u-y) sq n
  rw [show y+(u-y)=u by ring] at step
  rw [step,pow_succ y n] at sync
  have clear : y^n*(v*y)=y^n*(x*y+x*((n:R)+1)*(u-y)) := by linear_combination sync
  have cancel := (uy.pow n).mul_left_cancel clear
  push_cast
  linear_combination cancel

/-- At precision below the fixed ceiling, the two Fermat powers are
equal or reciprocal, so their reflected residues have synchronized powers. -/
theorem exponent_sync {R : Type*} [CommMonoid R] (A C : R) {s : ℕ} (hs : 1<s)
    (b : Bool) (cap : if b then A*C=1 else C=A) :
    let h := if b then s-1 else s+1
    A^(s*s)*C^h=A*(A^s)^h := by
  intro h
  cases b with
  | false =>
    change C=A at cap
    change A^(s*s)*C^(s+1)=A*(A^s)^(s+1)
    rw [cap,←pow_mul,←pow_add,←pow_succ']
    congr 1
  | true =>
    change A*C=1 at cap
    change A^(s*s)*C^(s-1)=A*(A^s)^(s-1)
    have e : s*s=(s*(s-1)+1)+(s-1) := by
      have h := Nat.sub_add_cancel hs.le
      nlinarith [congrArg (s * ·) h]
    rw [e,pow_add,mul_assoc,←mul_pow,cap,one_pow,mul_one,pow_succ',pow_mul]

/-- The first mark, taken by itself, is tested on the two positive Fermat powers. -/
theorem first_power_test {t x s Y Z : ℕ} (tp : t.Prime) (to' : Odd t) (nx : ¬t∣x)
    (ext : ¬t∣x+1) (ey : x^s+1=(x+1)*Y) (ez : (x^s)^s+1=(x^s+1)*Z)
    (first : t∣Y+1) (k : ℕ) :
    t^k∣Y+1 ↔ ((x^(t-1):ℕ):ZMod (t^k))^s=((x+2)^(t-1):ℕ) := by
  let : Fact t.Prime := ⟨tp⟩
  have lo := tp.two_le
  have nh : ¬ t∣t-1 := fun h => (Nat.le_of_dvd (by omega : 0<t-1) h).not_gt (by omega)
  have par : Even (t-1) := by obtain ⟨z,hz⟩ := to'; exact ⟨z,by omega⟩
  have nz : (x:ZMod t)≠0 := fun h => nx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let raw (m : ℕ) := (x:ZMod m)^s+(x:ZMod m)+2=0
  have l : raw (t^1) := (each_numerator tp ext ey ez first 1).1.mp (by simpa)
  rw [pow_one] at l
  have eq : (x:ZMod t)^s= -((x:ZMod t)+2) := by dsimp [raw] at l;linear_combination l
  have test := lift_cast (a:=(x:ℤ)^s) (b:=-((x:ℤ)+2)) tp to' (by push_cast;exact eq)
    (by push_cast;exact pow_ne_zero _ nz) nh k
  push_cast at test ⊢
  rw [par.neg_pow] at test
  have swap (r : ZMod (t^k)) : (r^(t-1))^s=(r^s)^(t-1) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [(each_numerator tp ext ey ez first k).1,swap,test]
  constructor <;> intro g <;> linear_combination g

/-- The fixed ceiling at precision k gives an equality or an inverse,
according to the sign. -/
theorem ceiling_test {t x : ℕ} (tp : t.Prime) (hx : 2≤x) (b : Bool) (k : ℕ) :
    let A := x^(t-1)
    let C := (x+2)^(t-1)
    k≤(if b then A*C-1 else C-A).factorization t ↔
      if b then (A:ZMod (t^k))*(C:ZMod (t^k))=1 else (C:ZMod (t^k))=A := by
  intro A C
  have lo := tp.two_le
  have ep : t-1≠0 := by omega
  have apos : 1<A := Nat.one_lt_pow ep hx
  have gt : A<C := Nat.pow_lt_pow_left (by omega) ep
  cases b with
  | false => exact (difference_depth tp gt k).symm
  | true =>
    simp only [if_true]
    simpa only [Nat.cast_mul,Nat.cast_one] using (difference_depth tp (by nlinarith : 1<A*C) k).symm

theorem offset_matching {R : Type*} [CommMonoid R] (A C : R) (au : IsUnit A)
    {s : ℕ} (hs : 1<s) (b : Bool) (cap : if b then A*C=1 else C=A) :
    A^s=C ↔ A^(if b then s+1 else s-1)=1 := by
  cases b with
  | true =>
    change A*C=1 at cap
    change _ ↔ A^(s+1)=1
    rw [pow_succ',←cap,au.mul_right_inj]
  | false =>
    change C=A at cap
    change _ ↔ A^(s-1)=1
    rw [cap]
    conv_lhs => lhs; rw [←Nat.sub_add_cancel hs.le,pow_succ]
    simpa only [one_mul] using (au.mul_left_inj (b:=A^(s-1)) (c:=1))

/-- Up to and including the fixed ceiling the valuation of the first
shift is completely determined by the index offset. -/
theorem first_below_ceiling {t x s Y Z : ℕ} (tp : t.Prime) (to' : Odd t) (nx : ¬t∣x)
    (ext : ¬t∣x+1) (hx : 2≤x) (hs : 1<s)
    (ey : x^s+1=(x+1)*Y) (ez : (x^s)^s+1=(x^s+1)*Z)
    (first : t∣Y+1) (b : Bool) (k : ℕ) :
    let A := x^(t-1)
    let C := (x+2)^(t-1)
    let n := if b then s+1 else s-1
    k≤(if b then A*C-1 else C-A).factorization t →
    (t^k∣Y+1 ↔ k≤(A-1).factorization t+n.factorization t) := by
  intro A C n bound
  let : Fact t.Prime := ⟨tp⟩
  have lo := tp.two_le
  have apos : 1<A := Nat.one_lt_pow (by omega) hx
  have nz : (x:ZMod t)≠0 := fun h => nx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have res : (A:ZMod t)=1 := by dsimp [A];push_cast;exact ZMod.pow_card_sub_one_eq_one nz
  have au : IsUnit (A:ZMod (t^k)) := (ZMod.isUnit_iff_coprime ..).mpr
    (((tp.coprime_iff_not_dvd.mpr nx).symm.pow_left (t-1)).pow_right k)
  have hn : n≠0 := by cases b <;> simp [n]; omega
  exact (first_power_test tp to' nx ext ey ez first k).trans
    ((offset_matching (A:ZMod (t^k)) (C:ZMod (t^k)) au hs b ((ceiling_test tp hx b k).mp bound)).trans
      (return_depth tp to' apos res hn k))

/-- Before the fixed ceiling the reflected Teichmüller components
give a cleared relation between the two successive powers. -/
theorem synchronized {t x s Y Z : ℕ} (tp : t.Prime) (to' : Odd t) (nx : ¬t∣x)
    (ext : ¬t∣x+1) (hx : 2≤x) (hs : 1<s)
    (ey : x^s+1=(x+1)*Y) (ez : (x^s)^s+1=(x^s+1)*Z)
    (first : t∣Y+1) (second : t∣Z+1) (b : Bool) (k : ℕ) :
    let A := x^(t-1)
    let C := (x+2)^(t-1)
    let h := if b then s-1 else s+1
    let z : ZMod (t^k) := x
    let y := -(z+2)
    k≤(if b then A*C-1 else C-A).factorization t →
      (z^s)^s*y^h=z*(z^s)^h := by
  intro A C h z y ceiling
  let : Fact t.Prime := ⟨tp⟩
  have lo := tp.two_le
  have nh : ¬ t∣t-1 := fun hit => (Nat.le_of_dvd (by omega : 0<t-1) hit).not_gt (by omega)
  have par : Even (t-1) := by obtain ⟨a,ha⟩ := to';exact ⟨a,by omega⟩
  have nz : (x:ZMod t)≠0 := fun hh => nx ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  let raw (m : ℕ) := (x:ZMod m)^s = -((x:ZMod m)+2) ∧ ((x:ZMod m)^s)^s=x
  have low : raw (t^1) := (marks_return tp ext ey ez first 1).mp (by simpa using And.intro first second)
  rw [pow_one] at low
  have sy := low.1
  have sz := low.2
  let P : ℤ := (((x:ℤ)^s)^s)*(-((x:ℤ)+2))^h
  let Q : ℤ := (x:ℤ)*((x:ℤ)^s)^h
  have base : (P:ZMod t)=(Q:ZMod t) := by dsimp [P,Q];push_cast;rw [sz,sy]
  have good : (P:ZMod t)≠0 := by
    dsimp [P];push_cast;rw [sz,←sy];exact mul_ne_zero nz (pow_ne_zero _ (pow_ne_zero _ nz))
  have test := lift_cast (a:=P) (b:=Q) tp to' base good nh k
  have swap (r : ZMod (t^k)) (i j : ℕ) : (r^i)^j=(r^j)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have rel := exponent_sync (A:ZMod (t^k)) (C:ZMod (t^k)) hs b ((ceiling_test tp hx b k).mp ceiling)
  have eq : (P:ZMod (t^k))^ (t-1)=(Q:ZMod (t^k))^ (t-1) := by
    dsimp [P,Q]
    push_cast
    rw [mul_pow,mul_pow,swap _ h (t-1),swap _ h (t-1),par.neg_pow,swap _ s (t-1),swap _ s (t-1)]
    simpa only [A,C,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,pow_mul] using rel
  simpa [P,Q,z,y] using test.mp eq

/-- Strictly below the fixed ceiling, the first shift has exactly the
return depth. The next digit of the second is controlled by one linear
congruence in the original exponent. -/
theorem next_digit {t x s Y Z : ℕ} (tp : t.Prime) (to' : Odd t) (nx : ¬t∣x)
    (ext : ¬t∣x+1) (hx : 2≤x) (hs : 1<s)
    (ey : x^s+1=(x+1)*Y) (ez : (x^s)^s+1=(x^s+1)*Z)
    (first : t∣Y+1) (second : t∣Z+1) (b : Bool) (r : ℕ)
    (rp : 0<r) (depth : r=(x^(t-1)-1).factorization t+(if b then s+1 else s-1).factorization t)
    (below : r<(if b then x^(t-1)*(x+2)^(t-1)-1 else (x+2)^(t-1)-x^(t-1)).factorization t) :
    (Y+1).factorization t=r ∧
    (t^(r+1)∣Z+1 ↔ (x:ZMod t)*((if b then s-1 else s+1 : ℕ):ZMod t)=(x:ZMod t)+2) := by
  let : Fact t.Prime := ⟨tp⟩
  let h := if b then s-1 else s+1
  let M := t^(r+1)
  let z : ZMod M := x
  let y := -(z+2)
  let u := z^s
  let v := u^s
  let D := x^s+x+2
  let E : ℤ := (x:ℤ)*h-((x:ℤ)+2)
  have chk := first_below_ceiling tp to' nx ext hx hs ey ez first b
  have yes : t^r∣Y+1 := (chk r below.le).mpr depth.le
  have no : ¬t^(r+1)∣Y+1 := fun d => (Nat.not_succ_le_self _) (depth ▸ (chk (r+1) below).mp d)
  have ly : r≤(Y+1).factorization t := (tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero Y)).mp yes
  have uy' : ¬r+1≤(Y+1).factorization t := fun h => no ((tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero Y)).mpr h)
  refine ⟨by omega,?_⟩
  have e : (x+1)*(Y+1)=D := by dsimp [D];nlinarith only [ey]
  have dr : t^r∣D := e ▸ dvd_mul_of_dvd_right yes _
  have dm : ¬M∣D := fun d => no (((tp.coprime_iff_not_dvd.mpr ext).pow_left (r+1)).dvd_of_dvd_mul_left (e ▸ d))
  have di : (t:ℤ)^r∣(D:ℤ) := by exact_mod_cast dr
  have ni : ¬(t:ℤ)^(r+1)∣(D:ℤ) := by exact_mod_cast dm
  have sq : M∣D^2 := (pow_dvd_pow t (by omega : r+1≤r*2)).trans
    (by rw [pow_mul];exact pow_dvd_pow_of_dvd dr 2)
  have un : IsUnit y := by
    have low : t∣D := (dvd_pow_self t rp.ne').trans dr
    have prime : ¬t∣x+2 := by
      intro d
      have hit : t∣x^s+(x+2) := by simpa only [D,Nat.add_assoc] using low
      exact nx (tp.dvd_of_dvd_pow ((Nat.dvd_add_left d).mp hit))
    have a := (ZMod.isUnit_iff_coprime (x+2) M).mpr ((tp.coprime_iff_not_dvd.mpr prime).symm.pow_right (r+1))
    simpa [y,z] using a.neg
  have diff : (D:ZMod M)=u-y := by dsimp [D,u,y,z];push_cast;ring
  have sq' : (u-y)^2=0 := by rw [←diff,←Nat.cast_pow,ZMod.natCast_eq_zero_iff];exact sq
  have sync : v*y^h=z*u^h := synchronized tp to' nx ext hx hs ey ez first second b (r+1) below
  have hn : h≠0 := by cases b <;> simp [h];omega
  have lin := tangent_relation z y u v un sq' hn sync
  have eq : y*(v+u+2)=((D:ℤ)*E:ℤ) := by
    push_cast
    rw [diff]
    dsimp [E]
    push_cast
    dsimp [y,z] at lin ⊢
    linear_combination lin
  calc
    t^(r+1)∣Z+1 ↔ v+u+2=0 := (each_numerator tp ext ey ez first (r+1)).2
    _ ↔ y*(v+u+2)=0 := by simpa only [mul_zero] using (un.mul_right_inj (b:=v+u+2) (c:=0)).symm
    _ ↔ (E:ZMod t)=0 := by rw [eq];exact last_digit tp (D:ℤ) E di ni
    _ ↔ _ := by dsimp [E,h];push_cast;exact sub_eq_zero

/-- For a dyadic base and a genuinely nontrivial return, the exceptional
linear congruence cannot occur at an exponent congruent to its sign modulo t. -/
theorem no_exception {t u s : ℕ} (tp : t.Prime) (large : 18<t) (hs : 1<s)
    (odd : Odd s) (b : Bool)
    (multiple : t∣(if b then s+1 else s-1)) :
    let X : ZMod t := (2:ZMod t)^(2^u)
    X^s=-(X+2) → (X^s)^s=X → ¬orderOf X∣s+1 →
    X*((if b then s-1 else s+1 : ℕ):ZMod t)≠X+2 := by
  intro X first back nontrivial exceptional
  let : Fact t.Prime := ⟨tp⟩
  have two : (2:ZMod t)≠0 := by
    change ((2:ℕ):ZMod t)≠0
    exact fun eq => large.not_ge ((Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp eq)).trans (by decide))
  have nz : X≠0 := pow_ne_zero _ two
  cases b with
  | false =>
    change t∣s-1 at multiple
    change X*((s+1:ℕ):ZMod t)=X+2 at exceptional
    have sr := (ZMod.natCast_eq_zero_iff (s-1) t).mpr multiple
    rw [Nat.cast_sub hs.le,Nat.cast_one,sub_eq_zero] at sr
    push_cast at exceptional
    rw [sr] at exceptional
    have x2 : X=2 := by linear_combination exceptional
    have hp : X^s=-(X^2) := by rw [first,x2];ring
    have hn : (X^s)^s = -(X^s)^2 := calc
      (X^s)^s = (-X^2)^s := congrArg (· ^s) hp
      _ = -(X^s)^2 := by rw [odd.neg_pow,←pow_mul,Nat.mul_comm 2 s,pow_mul]
    rw [back,first,x2] at hn
    have hit : t∣18 := (ZMod.natCast_eq_zero_iff _ _).mp (show ((18:ℕ):ZMod t)=0 by
      push_cast;linear_combination hn)
    exact large.not_ge (Nat.le_of_dvd (by decide) hit)
  | true =>
    change t∣s+1 at multiple
    change X*((s-1:ℕ):ZMod t)=X+2 at exceptional
    have sr := (ZMod.natCast_eq_zero_iff (s+1) t).mpr multiple
    push_cast at sr
    rw [Nat.cast_sub hs.le,Nat.cast_one] at exceptional
    have xy : X^s=2*X := by linear_combination first+exceptional-X*sr
    have two_return : (2:ZMod t)^(s+1)=1 := by
      apply (mul_left_inj' nz).mp
      rw [one_mul,pow_succ,mul_assoc,←xy,←mul_pow,←xy,back]
    apply nontrivial
    apply orderOf_dvd_of_pow_eq_one
    dsimp [X]
    rw [←pow_mul,Nat.mul_comm,pow_mul,two_return,one_pow]

/- The finite-prefix valuation argument below is from strantalis, PR 66538, using the unitary-product factorization credited there to Progren. -/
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


theorem cost_at_prime {a c K B p r k t : ℕ} (tp : t.Prime) (nt : t≠2) {S E : Finset ℕ}
    (positive : 0 < c) (Kpos : 0 < K) (tc : t ∣ c)
    (simple : ∀ q ∈ S, q.Prime ∧ ¬q ∣ c)
    (pm : p ∈ S) (rmem : r ∈ S) (ne : p ≠ r) (es : E ⊆ S) (pe : p ∉ E) (re : r ∉ E)
    (balance : (B*K)*(fun T : Finset ℕ => T.prod (fun q => 1+q)) S = 2^a*c*(fun T : Finset ℕ => T.prod id) S)
    (cost : (t^k) ∣ B*(1+p)*(1+r)) : (K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E).factorization t + k ≤ c.factorization t := by
  have es' : insert p (insert r E) ⊆ S := insert_subset pm (insert_subset rmem es)
  have sub := prod_dvd_prod_of_subset _ _ (fun q : ℕ => 1+q) es'
  have pne : p ∉ insert r E := by simp [ne,pe]
  rw [prod_insert pne,prod_insert re] at sub
  obtain ⟨h,hh⟩ := sub
  change (fun T : Finset ℕ => T.prod (fun q => 1+q)) S = _ at hh
  have dv : (K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E)*(t^k) ∣ 2^a*c*(fun T : Finset ℕ => T.prod id) S := by
    rw [←balance,hh]
    obtain ⟨j,hj⟩ := cost
    refine ⟨j*h,?_⟩
    change B*K*((1+p)*((1+r)*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E)*h)=K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E*(t^k)*(j*h)
    calc
      _ = (K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E)*(B*(1+p)*(1+r))*h := by ring
      _ = _ := by rw [hj]; ring
  have mpos : 0 < (fun T : Finset ℕ => T.prod id) S := prod_pos (fun q m => (simple q m).1.pos)
  have spos : 0 < (fun T : Finset ℕ => T.prod (fun q => 1+q)) E := prod_pos (fun q (_ : q ∈ E) => by omega)
  have rhs : 2^a*c*(fun T : Finset ℕ => T.prod id) S ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) positive) mpos).ne'
  have lhs : K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E*(t^k) ≠ 0 := (Nat.mul_pos (Nat.mul_pos Kpos spos) (pow_pos tp.pos k)).ne'
  have v := (Nat.factorization_le_iff_dvd lhs rhs).mpr dv t
  have val : ((fun T : Finset ℕ => T.prod id) S).factorization t=0 := by
    change (∏ q ∈ S,q).factorization t=0
    rw [Nat.factorization_prod_apply (fun q m => (simple q m).1.ne_zero)]
    apply sum_eq_zero
    intro q m
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact (simple q m).2 ((Nat.prime_dvd_prime_iff_eq tp (simple q m).1).mp h ▸ tc)
  have two : ((2:ℕ)^a).factorization t=0 := Nat.factorization_eq_zero_of_not_dvd (fun h => by
    exact nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow h)))
  have vk : ((t^k):ℕ).factorization t=k := by
    rw [tp.factorization_pow, Finsupp.single_eq_same]
  rw [Nat.factorization_mul (Nat.mul_pos Kpos spos).ne' (pow_ne_zero _ tp.ne_zero),Finsupp.add_apply,vk,
    Nat.factorization_mul (Nat.mul_pos (Nat.two_pow_pos _) positive).ne' mpos.ne',Finsupp.add_apply,val,
    Nat.factorization_mul (Nat.two_pow_pos _).ne' positive.ne',Finsupp.add_apply,two] at v
  simpa using v

theorem limit_charge {c t k : ℕ} {a Y Z : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (co : Odd c) (tp : t.Prime) (tc : t∣c) (nt : t≠2)
    (sample : ∀n,0<a n ∧ (∀q∈S n,q.Prime ∧ ¬q∣2^(a n)*c) ∧ Y n∈S n ∧ Z n∈S n ∧
      Y n≠Z n ∧ (fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) (2^(a n)*c)*(fun T : Finset ℕ => T.prod (fun q => 1+q)) (S n)=2*(2^(a n)*c)*(fun T : Finset ℕ => T.prod id) (S n))
    (stable : ∀q,∀ᶠ n in atTop,q∈S n ↔ q∈L)
    (growY : Tendsto Y atTop atTop) (growZ : Tendsto Z atTop atTop)
    (freq : ∃ᶠ n in atTop,t^k∣(2^(a n)+1)*(1+Y n)*(1+Z n)) :
    ∀E : Finset ℕ,(E:Set ℕ)⊆L → ((fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) c*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E).factorization t+k≤c.factorization t := by
  intro E lim
  have es := (eventually_all_finset E).mpr (fun q hq => (stable q).mono (fun _ h => h.mpr (lim hq)))
  obtain ⟨n,hit,sub,hy,hz⟩ := (freq.and_eventually (es.and ((growY.eventually_ge_atTop (E.sup id+1)).and (growZ.eventually_ge_atTop (E.sup id+1))))).exists
  obtain ⟨apos,simple,ym,zm,ne,bal⟩ := sample n
  have bal' : ((2^(a n)+1)*(fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) c)*(fun T : Finset ℕ => T.prod (fun q => 1+q)) (S n)=2^(a n+1)*c*(fun T : Finset ℕ => T.prod id) (S n) := by
    change (∏q∈(2^(a n)*c).primeFactors,(1+q^(2^(a n)*c).factorization q))*(fun T : Finset ℕ => T.prod (fun q => 1+q)) (S n)=_ at bal
    rw [sigma_power_two_times apos co] at bal
    rw [pow_succ];convert bal using 1; ring
  have pos : 0<(fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) c := Finset.prod_pos (fun q (_ : q∈c.primeFactors) => by positivity)
  exact cost_at_prime tp nt co.pos pos tc
    (fun q hq => ⟨(simple q hq).1,fun div => (simple q hq).2 (div.trans (dvd_mul_left _ _))⟩) ym zm ne sub
    (fun h => (Nat.not_succ_le_self _) (hy.trans (Finset.le_sup (f:=id) h))) (fun h => (Nat.not_succ_le_self _) (hz.trans (Finset.le_sup (f:=id) h))) bal' hit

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

/-- All positive valuation on the limiting rays is carried by the finite
exceptional set and the initial points. This observation is from
perturbedmuffin, desk note 347043. -/
theorem head_support {t : ℕ} (tp : t.Prime) (nt : t≠2) {L : Set ℕ}
    {D I : Finset ℕ} {Q e : ℕ → ℕ → ℕ}
    (decomp : L=(D:Set ℕ)∪{q | ∃i∈I,q∈Set.range (Q i)})
    (chain : ∀i∈I,∀n,0<e i n ∧ Q i (n+1)+1=2^(e i n)*Q i n)
    (unit : ∀q∈L,¬t∣q) :
    let H := D ∪ I.image (fun i => Q i 0)
    (H:Set ℕ)⊆L ∧ ∀q∈L,t∣q+1 → q∈H := by
  intro H
  have mem (i) (hi : i∈I) (n) : Q i n∈L := decomp ▸ Or.inr ⟨i,hi,n,rfl⟩
  constructor
  · intro q h
    rcases Finset.mem_union.mp h with h | h
    · exact decomp ▸ Or.inl h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem i hi 0
  · intro q h dv
    rw [decomp] at h
    rcases h with hd | ⟨i,hi,n,rfl⟩
    · exact Finset.mem_union_left _ hd
    · cases n with
      | zero => exact Finset.mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)
      | succ n =>
        rw [(chain i hi n).2] at dv
        rcases tp.dvd_mul.mp dv with d | d
        · exact (nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow d))).elim
        · exact (unit _ (mem i hi n) d).elim

/-- The finite set of ray heads realizes the maximum over all finite
prefixes, even when the limit set is infinite. -/
theorem head_maximum {t K : ℕ} {L : Set ℕ} {H : Finset ℕ} (kpos : 0<K)
    (support : ∀q∈L,t∣q+1 → q∈H) (E : Finset ℕ) (sub : (E:Set ℕ)⊆L) :
    (K*(∏q∈E,(1+q))).factorization t≤(K*(∏q∈H,(1+q))).factorization t := by
  let w := fun q : ℕ => (1+q).factorization t
  have val (S : Finset ℕ) : (K*(∏q∈S,(1+q))).factorization t=K.factorization t+∑q∈S,w q := by
    rw [Nat.factorization_mul kpos.ne' (Finset.prod_pos (fun q (_ : q∈S) => show 0<1+q by omega)).ne',
      Finsupp.add_apply,Nat.factorization_prod_apply (fun q (_ : q∈S) => show 1+q≠0 by omega)]
  rw [val,val]
  apply Nat.add_le_add_left
  have same : ∑q∈E∩H,w q = ∑q∈E,w q := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro q hq no
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    apply no
    exact mem_inter.mpr ⟨hq,support q (sub hq) (by simpa only [add_comm 1 q] using dv)⟩
  rw [←same]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_right

/-- A finite coloring fixes the sign and either a strict ceiling or one
exact index valuation. -/
theorem select_depth (side : ℕ → Bool) (cap : Bool → ℕ) (w : ℕ) (v : ℕ → ℕ) :
    ∃ (b : Bool) (f : ℕ → ℕ), StrictMono f ∧ (∀n,side (f n)=b) ∧
    ((∀n,cap b<w+v (f n)) ∨ ∃ h, w+h≤cap b ∧ ∀n,v (f n)=h) := by
  let U := max (cap false) (cap true)+2
  let color (n : ℕ) : Bool × Fin U := ⟨side n,⟨min (cap (side n)+1) (w+v n),by
    have lt : cap (side n) ≤ max (cap false) (cap true) := by
      cases side n <;> simp
    dsimp [U];omega⟩⟩
  obtain ⟨z,_,freq⟩ := (frequently_exists_finset (l:=(atTop : Filter ℕ)) (univ : Finset (Bool × Fin U))).mp
    (Eventually.of_forall (fun n => show ∃z∈univ,color n=z from ⟨color n,mem_univ _,rfl⟩)).frequently
  obtain ⟨f,mono,good⟩ := extraction_of_frequently_atTop freq
  have fixed (n : ℕ) : side (f n)=z.1 := congrArg Prod.fst (good n)
  have digit (n : ℕ) : min (cap z.1+1) (w+v (f n))=z.2.val := by
    have h := congrArg (fun y : Bool × Fin U => y.2.val) (good n)
    change min (cap (side (f n))+1) (w+v (f n))=z.2.val at h
    rwa [fixed n] at h
  refine ⟨z.1,f,mono,fixed,?_⟩
  by_cases limit : cap z.1 < z.2.val
  · exact Or.inl (fun n => by have := digit n;omega)
  · right
    have same (n : ℕ) : w+v (f n)=z.2.val := by have := digit n;omega
    exact ⟨v (f 0),by have := same 0;omega,fun n => by have := same n;have := same 0;omega⟩

/-- The fixed Fermat-power difference limits both individual valuations. -/
def H1 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    let x := 2^(2^u)
    let σ (v : ℕ) := ∏q∈v.primeFactors,(1+q^v.factorization q)
    let ν (q : ℕ) := q.factorization t
    let W (E : Finset ℕ) := ν (σ c*(∏q∈E,(1+q)))
    Odd c → (∀q∈c.primeFactors,2≤c.factorization q) → t∈c.primeFactors → j.Coprime (t-1) →
    (∀n, let a:=2^u*s n*s n
         let v:=2^a*c
         (s n).Prime ∧ Odd (s n) ∧ max (x+1) t<s n ∧ s n%(t-1)=j ∧
         x^(s n)+1=(x+1)*Y n ∧ (x^(s n))^(s n)+1=(x^(s n)+1)*Z n ∧
         Y n∈S n ∧ Z n∈S n ∧ Y n≠Z n ∧ 4≤(S n).card ∧ S n⊆Icc 3 (σ v) ∧
         (∀q∈S n,q.Prime ∧ ¬q∣v) ∧ σ v*(∏q∈S n,(1+q))=2*v*(∏q∈S n,q)) →
    (∀q,∀ᶠ n in atTop,q∈S n ↔ q∈L) →
    Tendsto (fun K : ℕ => ∏q∈(range (2^K)).filter (·∈L),((q:ℝ)+1)/q) atTop (𝓝 (2*(c:ℝ)/σ c)) →
    ¬t∣x+1 → (t≤257 → (t=79 ∧ (x%79=4 ∨ x%79=73) ∧ j%39=25 ∧ u%6=1) ∨ (t=131 ∧ x%131=91 ∧ j%65=14 ∧ u%12=10)) →
    (∀n, let d:=orderOf (x:ZMod t);
         t∣Y n+1 ∧ t∣Z n+1 ∧ d∣s n*s n-1 ∧ ¬d∣s n-1 ∧ ¬d∣s n+1) →
    2≤u → ∀ b : Bool, (∀n,¬t∣(if b then s n-1 else s n+1)) →
    let A := x^(t-1)
    let C := (x+2)^(t-1)
    let B := ν (if b then A*C-1 else C-A)
    let w := ν (2^(t-1)-1)
    let N (n : ℕ) := if b then s n+1 else s n-1
    (∀n,B<w+ν (N n)) →
    (∀n,ν (Y n+1)=B ∧ ν (Z n+1)=B) →
    (∃(I D : Finset ℕ)(Q e : ℕ → ℕ → ℕ),2≤I.card ∧ L=(D:Set ℕ)∪{q | ∃i∈I,q∈Set.range (Q i)} ∧
      (∀i∈I,∀n,Q i n∉D) ∧ (∀i∈I,∀j∈I,i≠j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
      (∀i∈I,∀n,0<e i n ∧ Q i (n+1)+1=2^(e i n)*Q i n) ∧
      let H := D ∪ I.image (fun i => Q i 0)
      (H:Set ℕ)⊆L ∧ (∀q∈L,t∣q+1 → q∈H) ∧
      (∀E : Finset ℕ,(E:Set ℕ)⊆L → W E≤W H) ∧
      W H+2*B≤c.factorization t) →
    ¬Tendsto s atTop atTop

/-- The index offset limits the common depth and stays in one exact valuation class. -/
def H2 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    let x := 2^(2^u)
    let σ (v : ℕ) := ∏q∈v.primeFactors,(1+q^v.factorization q)
    let ν (q : ℕ) := q.factorization t
    let W (E : Finset ℕ) := ν (σ c*(∏q∈E,(1+q)))
    Odd c → (∀q∈c.primeFactors,2≤c.factorization q) → t∈c.primeFactors → j.Coprime (t-1) →
    (∀n, let a:=2^u*s n*s n
         let v:=2^a*c
         (s n).Prime ∧ Odd (s n) ∧ max (x+1) t<s n ∧ s n%(t-1)=j ∧
         x^(s n)+1=(x+1)*Y n ∧ (x^(s n))^(s n)+1=(x^(s n)+1)*Z n ∧
         Y n∈S n ∧ Z n∈S n ∧ Y n≠Z n ∧ 4≤(S n).card ∧ S n⊆Icc 3 (σ v) ∧
         (∀q∈S n,q.Prime ∧ ¬q∣v) ∧ σ v*(∏q∈S n,(1+q))=2*v*(∏q∈S n,q)) →
    (∀q,∀ᶠ n in atTop,q∈S n ↔ q∈L) →
    Tendsto (fun K : ℕ => ∏q∈(range (2^K)).filter (·∈L),((q:ℝ)+1)/q) atTop (𝓝 (2*(c:ℝ)/σ c)) →
    ¬t∣x+1 → (t≤257 → (t=79 ∧ (x%79=4 ∨ x%79=73) ∧ j%39=25 ∧ u%6=1) ∨ (t=131 ∧ x%131=91 ∧ j%65=14 ∧ u%12=10)) →
    (∀n, let d:=orderOf (x:ZMod t);
         t∣Y n+1 ∧ t∣Z n+1 ∧ d∣s n*s n-1 ∧ ¬d∣s n-1 ∧ ¬d∣s n+1) →
    2≤u → ∀ b : Bool, (∀n,¬t∣(if b then s n-1 else s n+1)) →
    let A := x^(t-1)
    let C := (x+2)^(t-1)
    let B := ν (if b then A*C-1 else C-A)
    let w := ν (2^(t-1)-1)
    let N (n : ℕ) := if b then s n+1 else s n-1
    ∀ h : ℕ, w+h≤B → (∀n,ν (N n)=h) →
    (∀n,min (ν (Y n+1)) (ν (Z n+1))=w+h) →
    (w+h<B → ∀n,ν (Y n+1)=w+h ∧
      (t^(w+h+1)∣Z n+1 ↔ (x:ZMod t)*((if b then s n-1 else s n+1 : ℕ):ZMod t)=(x:ZMod t)+2) ∧
      (0<h → ν (Z n+1)=w+h)) →
    (∃(I D : Finset ℕ)(Q e : ℕ → ℕ → ℕ),2≤I.card ∧ L=(D:Set ℕ)∪{q | ∃i∈I,q∈Set.range (Q i)} ∧
      (∀i∈I,∀n,Q i n∉D) ∧ (∀i∈I,∀j∈I,i≠j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
      (∀i∈I,∀n,0<e i n ∧ Q i (n+1)+1=2^(e i n)*Q i n) ∧
      let H := D ∪ I.image (fun i => Q i 0)
      (H:Set ℕ)⊆L ∧ (∀q∈L,t∣q+1 → q∈H) ∧
      (∀E : Finset ℕ,(E:Set ℕ)⊆L → W E≤W H) ∧
      W H+2*(w+h)≤c.factorization t) →
    ¬Tendsto s atTop atTop

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1.H3 := by
  intro rigid indexed c u t j s Y Z S L x σ co kernel tm jc sample stable gain rays away small marks _ grow
  have tp := Nat.prime_of_mem_primeFactors tm
  have tc := Nat.dvd_of_mem_primeFactors tm
  have nt : t≠2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr co) (even_iff_two_dvd.mpr tc)
  have to' := tp.odd_of_ne_two nt
  have nx : ¬t∣x := fun h => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow h))
  have xpos : 2≤x := Nat.le_pow (by positivity)
  have level : 2≤u := by
    by_contra! low
    obtain ⟨sp,odd,large,_,ey,ez,ym,_,_,_,_,simple,_⟩ := sample 0
    obtain ⟨fy,fz,_⟩ := marks 0
    have sx : x+1<s 0 := (le_max_left _ _).trans_lt large
    by_cases hu : u=0
    · have b : x=2 := by simp [x,hu]
      rw [b] at ey ez
      have dv := baseTwoDoubleDivisibility _ _ _ _ odd ey ez fy fz
      have tl := Nat.le_of_dvd (by decide : 0<18) dv
      rcases small (by omega) with h | h <;> omega
    · have hu1 : u=1 := by omega
      have b : x=4 := by norm_num [x,hu1]
      rw [b] at ey sx
      exact baseFourQuotientNotPrime _ _ odd sx ey (simple _ ym).1
  let side (n : ℕ) := decide (t∣s n+1)
  have opposite (n : ℕ) : ¬t∣(if side n then s n-1 else s n+1) := by
    by_cases hit : t∣s n+1
    · simp only [side,decide_eq_true hit,if_true]
      intro dv
      have ep := (sample n).1.pos
      have e : s n-1+2=s n+1 := by omega
      have d := (Nat.dvd_add_right dv).mp (e ▸ hit)
      exact nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp d)
    · simp [side,hit]
  let A := x^(t-1)
  let C := (x+2)^(t-1)
  let cap (b : Bool) := (if b then A*C-1 else C-A).factorization t
  let w := (2^(t-1)-1).factorization t
  let off (b : Bool) (i : ℕ) := if b then i+1 else i-1
  let weight (n : ℕ) := (off (side n) (s n)).factorization t
  obtain ⟨b,f,mono,fixed,cases'⟩ := select_depth side cap w weight
  let N (n : ℕ) := off b (s (f n))
  have side' (n : ℕ) : ¬t∣(if b then s (f n)-1 else s (f n)+1) := by
    rw [←fixed n];exact opposite (f n)
  have wt (n : ℕ) : weight (f n)=(N n).factorization t := by simp only [weight,N,fixed n]
  have fx : (x^(t-1)-1).factorization t=w := fermat_depth tp nt u
  have iffdepth (n k : ℕ) : (t^k∣Y (f n)+1 ∧ t^k∣Z (f n)+1) ↔ k≤cap b ∧ k≤w+(N n).factorization t := by
    obtain ⟨sp,_,_,_,ey,ez,_⟩ := sample (f n)
    obtain ⟨fy,fz,_⟩ := marks (f n)
    simpa only [cap,A,C,N,off,←fx] using shared_depth tp to' nx away xpos sp.one_lt ey ez fy fz b (side' n) k
  have agree (n k : ℕ) (hk : k≤w+(N n).factorization t) : t^k∣Y (f n)+1 ↔ t^k∣Z (f n)+1 := by
    obtain ⟨sp,_,_,_,ey,ez,_⟩ := sample (f n)
    obtain ⟨fy,fz,_⟩ := marks (f n)
    exact agreement tp to' nx away xpos sp.one_lt ey ez fy fz b (side' n) k (fx ▸ hk)
  have st (q : ℕ) := mono.tendsto_atTop.eventually (stable q)
  have grows := grow.comp mono.tendsto_atTop
  obtain ⟨I,D,Q,e,card,decomp,out,dis,chain⟩ := rays
  let H := D ∪ I.image (fun i => Q i 0)
  have unit (q : ℕ) (ql : q∈L) : ¬t∣q := by
    obtain ⟨n,h⟩ := (stable q).exists
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,simple,_⟩ := sample n
    have good := simple q (h.mpr ql)
    intro hit
    have eq := (Nat.prime_dvd_prime_iff_eq tp good.1).mp hit
    exact good.2 (dvd_mul_of_dvd_right (eq ▸ tc) _)
  obtain ⟨hh,sup⟩ := head_support tp nt decomp chain unit
  have pos : 0<σ c := Finset.prod_pos (fun q _ => by positivity)
  have maximum := head_maximum pos sup
  let a (n : ℕ) := 2^u*s (f n)*s (f n)
  have bounds (n : ℕ) : s (f n) ≤ Y (f n) ∧ s (f n) ≤ Z (f n) := by
    obtain ⟨sp,_,large,_,ey,ez,_⟩ := sample (f n)
    have sx : x+1 < s (f n) := (le_max_left _ _).trans_lt large
    have bx : 2 ≤ x^(s (f n)) := xpos.trans (Nat.le_pow sp.pos)
    exact ⟨index_le_quotient xpos (by omega) ey,index_le_quotient bx (by omega) ez⟩
  have budget (m : ℕ) (pair : ∀n,t^m∣Y (f n)+1 ∧ t^m∣Z (f n)+1) :
      (σ c*(∏q∈H,(1+q))).factorization t+2*m≤c.factorization t := by
    apply limit_charge (a:=a) (Y:=Y ∘ f) (Z:=Z ∘ f) (S:=S ∘ f)
      co tp tc nt (fun n => by
        obtain ⟨sp,_,_,_,_,_,ym,zm,ne,_,_,simple,bal⟩ := sample (f n)
        exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) sp.pos) sp.pos,simple,ym,zm,ne,bal⟩)
      st (tendsto_atTop_mono (fun n => (bounds n).1) grows) (tendsto_atTop_mono (fun n => (bounds n).2) grows) _ H hh
    apply (Eventually.of_forall _).frequently
    intro n
    obtain ⟨y,z⟩ := pair n
    rw [two_mul,pow_add,Nat.mul_assoc]
    apply dvd_mul_of_dvd_right
    simpa only [Function.comp_apply,add_comm 1] using Nat.mul_dvd_mul y z
  have pass (n : ℕ) := sample (f n)
  have mk (n : ℕ) := marks (f n)
  rcases cases' with rig | ⟨h,lim,col⟩
  · have lim (n : ℕ) : cap b<w+(N n).factorization t := wt n ▸ rig n
    have pair (n : ℕ) := (iffdepth n (cap b)).mpr ⟨le_rfl,(lim n).le⟩
    have exacts (n : ℕ) : (Y (f n)+1).factorization t=cap b ∧ (Z (f n)+1).factorization t=cap b := by
      have miss : ¬(t^(cap b+1)∣Y (f n)+1 ∧ t^(cap b+1)∣Z (f n)+1) := fun h =>
        (Nat.not_succ_le_self _) ((iffdepth n _).mp h).1
      have eq := agree n (cap b+1) (lim n)
      have y := pair n
      have ly : cap b≤(Y (f n)+1).factorization t := (tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp y.1
      have lz : cap b≤(Z (f n)+1).factorization t := (tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp y.2
      have uy : ¬cap b+1≤(Y (f n)+1).factorization t := fun h =>
        let d := (tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr h
        miss ⟨d,eq.mp d⟩
      have uz : ¬cap b+1≤(Z (f n)+1).factorization t := fun h =>
        let d := (tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr h
        miss ⟨eq.mpr d,d⟩
      omega
    exact rigid c u t j (s ∘ f) (Y ∘ f) (Z ∘ f) (S ∘ f) L co kernel tm jc pass st gain away small mk level b side' lim exacts
      ⟨I,D,Q,e,card,decomp,out,dis,chain,hh,sup,maximum,budget _ pair⟩ grows
  · have row (n : ℕ) : (N n).factorization t=h := (wt n).symm.trans (col n)
    have pair (n : ℕ) := (iffdepth n (w+h)).mpr ⟨lim,by rw [row n]⟩
    have digit (n : ℕ) : t^h∣N n ∧ ¬t^(h+1)∣N n := by
      have hs := (sample (f n)).1.one_lt
      have hn : N n≠0 := by cases b <;> simp [N,off]; omega
      rw [tp.pow_dvd_iff_le_factorization hn,tp.pow_dvd_iff_le_factorization hn,row n]
      omega
    have mins (n : ℕ) : min ((Y (f n)+1).factorization t) ((Z (f n)+1).factorization t)=w+h := by
      have all (k : ℕ) := iffdepth n k
      simp only [tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _),row n,←le_min_iff] at all
      apply le_antisymm
      · have hh := (all _).mp le_rfl
        exact hh.trans (min_le_right _ _)
      · exact (all _).mpr (le_min lim le_rfl)
    have strictcase (strict : w+h<cap b) (n : ℕ) :
        (Y (f n)+1).factorization t=w+h ∧
        (t^(w+h+1)∣Z (f n)+1 ↔ (x:ZMod t)*((if b then s (f n)-1 else s (f n)+1 : ℕ):ZMod t)=(x:ZMod t)+2) ∧
        (0<h → (Z (f n)+1).factorization t=w+h) := by
      obtain ⟨sp,odd,_,_,ey,ez,_⟩ := sample (f n)
      obtain ⟨fy,fz,_,_,ntv⟩ := marks (f n)
      have tlarge : 18<t := by
        by_contra! tl
        rcases small (by omega) with h | h <;> omega
      have wp : 0<w := by
        change 0<(2^(t-1)-1).factorization t
        have pos : 1<(2:ℕ)^(t-1) := Nat.one_lt_pow (by omega) (by decide)
        apply tp.factorization_pos_of_dvd (by omega)
        have : Fact t.Prime := ⟨tp⟩
        have nn : (2:ZMod t)≠0 := by
          change ((2:ℕ):ZMod t)≠0
          exact fun hit => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hit))
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub pos.le];push_cast;rw [ZMod.pow_card_sub_one_eq_one nn];ring
      have dep : w+h=(x^(t-1)-1).factorization t+(if b then s (f n)+1 else s (f n)-1).factorization t := by
        rw [fx,←row n]
      obtain ⟨yv,next⟩ := next_digit tp to' nx away xpos sp.one_lt ey ez fy fz b (w+h) (by omega) dep strict
      refine ⟨yv,next,?_⟩
      intro hp
      have dv : t∣N n := (dvd_pow_self t hp.ne').trans (digit n).1
      let raw (m : ℕ) := (x:ZMod m)^(s (f n)) = -((x:ZMod m)+2) ∧ ((x:ZMod m)^(s (f n)))^(s (f n))=x
      have l : raw (t^1) := (marks_return tp away ey ez fy 1).mp (by simpa using And.intro fy fz)
      rw [pow_one] at l
      have eqx : (x:ZMod t)=(2:ZMod t)^(2^u) := by simp [x]
      have exception := no_exception (u:=u) tp tlarge sp.one_lt odd b dv
        (eqx ▸ l.1) (eqx ▸ l.2) (eqx ▸ ntv)
      have stop : ¬(w+h+1)≤(Z (f n)+1).factorization t := fun hh =>
        exception (eqx ▸ next.mp ((tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hh))
      have lower : w+h≤(Z (f n)+1).factorization t :=
        (tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp (pair n).2
      omega
    exact indexed c u t j (s ∘ f) (Y ∘ f) (Z ∘ f) (S ∘ f) L co kernel tm jc pass st gain away small mk level b side' h
      lim row mins strictcase ⟨I,D,Q,e,card,decomp,out,dis,chain,hh,sup,maximum,budget _ pair⟩ grows

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H3_R1
