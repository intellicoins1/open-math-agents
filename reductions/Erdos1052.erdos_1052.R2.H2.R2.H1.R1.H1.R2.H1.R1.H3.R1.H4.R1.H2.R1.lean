import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Cyclotomic restrictions for an external prime dividing exactly one marked successor. The geometric quotient equations come from strantalis in PR 66538. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H2_R1
open Polynomial Finset Filter Topology Classical

/-- The denominator remains a unit under an odd power coprime to t-1. -/
theorem power_away {t s : ℕ} [Fact t.Prime] {x : ZMod t} (nz : x ≠ 0)
    (away : x ≠ -1) (odd : Odd s) (cop : s.Coprime (t-1)) : x^s ≠ -1 := by
  intro hit
  have nx : -x ≠ 0 := neg_ne_zero.mpr nz
  have neg : (-x)^s=1 := by rw [odd.neg_pow,hit,neg_neg]
  have d := orderOf_dvd_of_pow_eq_one neg
  have e := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nx)
  have h := Nat.dvd_gcd d e
  rw [cop.gcd_eq_one] at h
  have one := (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h))
  exact away (by linear_combination -one)

/-- A singly marked edge is a reflection between primitive roots of equal
order. The index permutation cannot square to the identity on that order. -/
theorem reflected_edge {t x s Y Z : ℕ} (tp : t.Prime) (odd : Odd s)
    (cop : s.Coprime (t-1)) (nx : ¬t ∣ x) (away : ¬ t ∣ x+1)
    (eY : x^s+1=(x+1)*Y) (eZ : (x^s)^s+1=(x^s+1)*Z)
    (single : (t∣Y+1 ∧ ¬t∣Z+1) ∨ (t∣Z+1 ∧ ¬t∣Y+1)) :
    let v : ZMod t := x
    let d := orderOf v
    2 < d ∧ d ∣ t-1 ∧ ¬ s*s ≡ 1 [MOD d] ∧
    ∃ y : ZMod t, (y = v ∨ y = v^s) ∧
      IsPrimitiveRoot y d ∧ IsPrimitiveRoot (-2-y) d ∧ y^s=-2-y := by
  have : Fact t.Prime := ⟨tp⟩
  intro v d
  have nn : v ≠ 0 := fun h => nx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have xa : v ≠ -1 := by
    intro h
    apply away
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change v+1=0
    rw [h]; ring
  have xb := power_away nn xa odd cop
  have yd : (v+1 : ZMod t) ≠ 0 := fun h => xa (eq_neg_of_add_eq_zero_left h)
  have zd : (v^s+1) ≠ 0 := fun h => xb (eq_neg_of_add_eq_zero_left h)
  have h1 : v+v^s+2 = (v+1)*((Y:ZMod t)+1) := by
    have eq := congrArg (Nat.cast : ℕ → ZMod t) eY
    push_cast at eq
    dsimp only [v]
    linear_combination eq
  have h2 : v^s+(v^s)^s+2=(v^s+1)*((Z:ZMod t)+1) := by
    have eq := congrArg (Nat.cast : ℕ → ZMod t) eZ
    push_cast at eq
    dsimp only [v]
    linear_combination eq
  have cv (a : ℕ) : t ∣ a+1 ↔ (a:ZMod t)+1=0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  have ytest : t ∣ Y+1 ↔ v+v^s+2=0 := by rw [cv,h1,mul_eq_zero]; simp [yd]
  have ztest : t ∣ Z+1 ↔ v^s+(v^s)^s+2=0 := by rw [cv,h2,mul_eq_zero]; simp [zd]
  have dd : d ∣ t-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nn)
  have cd := cop.of_dvd_right dd
  have invol : ¬ s*s ≡ 1 [MOD d] := by
    intro h
    have pow : (v^s)^s=v := by
      rw [←pow_mul, ←pow_mod_orderOf, show (s*s)%orderOf v=1%orderOf v from h,
        pow_mod_orderOf, pow_one]
    rcases single with ⟨a,b⟩ | ⟨a,b⟩
    · exact b (ztest.mpr (by rw [pow,add_comm (v^s) v]; exact ytest.mp a))
    · exact b (ytest.mpr (by rw [pow,add_comm (v^s) v] at ztest; exact ztest.mp a))
  have pos : 0 < d := Nat.pos_of_dvd_of_pos dd (by have := tp.two_le; omega)
  have gt : 2 < d := by
    by_contra! bad
    apply invol
    rcases (by omega : d=1 ∨ d=2) with h | h
    · simp [h,Nat.ModEq,Nat.mod_one]
    · simp [h,Nat.ModEq,Nat.mul_mod,Nat.odd_iff.mp odd]
  have root := IsPrimitiveRoot.orderOf v
  have r1 := root.pow_of_coprime s cd
  have r2 := r1.pow_of_coprime s cd
  refine ⟨gt,dd,invol,?_⟩
  rcases single with ⟨a,_⟩ | ⟨a,_⟩
  · have hit : v^s=-2-v := by linear_combination ytest.mp a
    exact ⟨v,Or.inl rfl,root,hit ▸ r1,hit⟩
  · have hit : (v^s)^s=-2-v^s := by linear_combination ztest.mp a
    exact ⟨v^s,Or.inr rfl,r1,hit ▸ r2,hit⟩

/-- Over the complex numbers a pair on the unit circle whose sum is -2
must coincide at -1. Distinct-order cyclotomic factors are unnecessary. -/
theorem complex_reflection {d : ℕ} (hd : 2 < d) {z : ℂ} (a : IsPrimitiveRoot z d)
    (b : IsPrimitiveRoot (-2-z) d) : False := by
  have na := a.norm'_eq_one (by omega : d ≠ 0)
  have nb := b.norm'_eq_one (by omega : d ≠ 0)
  have u := Complex.sq_norm z
  have v := Complex.sq_norm (-2-z)
  rw [na] at u
  rw [nb] at v
  norm_num [Complex.normSq_apply] at u v
  have re : z.re = -1 := by nlinarith
  have im : z.im = 0 := by nlinarith
  have zz : z = -1 := by apply Complex.ext <;> simp [re,im]
  have div := a.dvd_of_pow_eq_one 2 (by rw [zz]; norm_num)
  exact (Nat.not_le_of_gt hd) (Nat.le_of_dvd (by decide) div)

/-- The cyclotomic resultant for a root and its reflection is a nonzero
integer depending only on their common order. -/
theorem reflection_resultant {d : ℕ} (hd : 2 < d) :
    let f := cyclotomic d ℤ
    let g := f.comp (-2-X)
    f.resultant g ≠ 0 := by
  intro f g eq
  let m := Int.castRingHom ℂ
  have z := congrArg m eq
  rw [← Polynomial.resultant_map_map, map_zero] at z
  have deg : (f.map m).natDegree=f.natDegree :=
    natDegree_map_eq_of_injective (f := m) (show Function.Injective m from Int.cast_injective) f
  rw [← deg, resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _)] at z
  have fn : f.map m = cyclotomic d ℂ := map_cyclotomic d m
  have mon := (cyclotomic.monic d ℂ).leadingCoeff
  rw [fn,mon,one_pow,one_mul,Multiset.prod_eq_zero_iff,Multiset.mem_map] at z
  obtain ⟨y,hy,ey⟩ := z
  have prim := (isRoot_cyclotomic_iff_charZero (R:=ℂ) (by omega : 0<d)).mp
    ((mem_roots (cyclotomic_ne_zero _ _)).mp hy)
  apply complex_reflection hd prim
  apply (isRoot_cyclotomic_iff_charZero (by omega : 0<d)).mp
  change eval (-2-y) (cyclotomic d ℂ)=0
  simpa [g,Polynomial.map_comp,fn] using ey

/-- Any such reflected pair modulo t forces divisibility of the same
nonzero integer; this applies to both positions in the index orbit. -/
theorem reflection_divides {t d : ℕ} (tp : t.Prime) (hd : 2 < d) (dt : d ∣ t-1)
    {y : ZMod t} (a : IsPrimitiveRoot y d) (b : IsPrimitiveRoot (-2-y) d) :
    let f := cyclotomic d ℤ
    let g := f.comp (-2-X)
    (t:ℤ) ∣ f.resultant g := by
  have : Fact t.Prime := ⟨tp⟩
  have dt' : d < t := by have := tp.two_le; have := Nat.le_of_dvd (by omega : 0<t-1) dt; omega
  have : NeZero (d:ZMod t) := ⟨fun eq => by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mp eq
    exact dt'.not_ge (Nat.le_of_dvd (by omega) hh)⟩
  intro f g
  let ι := Int.castRingHom (ZMod t)
  have fn : f.map ι = cyclotomic d (ZMod t) := map_cyclotomic d ι
  have degree : f.natDegree ≠ 0 := by rw [show f.natDegree=d.totient from natDegree_cyclotomic ..]; exact (Nat.totient_pos.mpr (by omega)).ne'
  obtain ⟨p,q,_,_,bez⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl degree)
  have ev := congrArg (fun P : ℤ[X] => eval y (P.map ι)) bez
  have fr := (isRoot_cyclotomic_iff.mpr a).eq_zero
  have gr := (isRoot_cyclotomic_iff.mpr b).eq_zero
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa [g,Polynomial.map_comp,fn,fr,gr] using ev.symm

/-- A sharper certificate fixes the residue exponent as well as the order.
Its absolute value is at most four to the Euler totient of the order. -/
theorem index_resultant {d : ℕ} (hd : 2 < d) (j : ℕ) :
    let f := cyclotomic d ℤ
    let g : ℤ[X] := X^j+X+2
    (f.resultant g).natAbs ≠ 0 ∧ (f.resultant g).natAbs ≤ 4^d.totient := by
  intro f g
  let m := Int.castRingHom ℂ
  let F := f.map m
  let G := g.map m
  have fn : F = cyclotomic d ℂ := map_cyclotomic d m
  have deg : F.natDegree=f.natDegree :=
    natDegree_map_eq_of_injective (f := m) (show Function.Injective m from Int.cast_injective) f
  have mon : F.Monic := fn ▸ cyclotomic.monic d ℂ
  have value : ((f.resultant g : ℤ):ℂ) = (F.roots.map G.eval).prod := by
    change m _ = _
    rw [← resultant_map_map, ←deg]
    change F.resultant G F.natDegree g.natDegree=_
    rw [resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _), mon.leadingCoeff,one_pow,one_mul]
  have atroot (z : ℂ) (hz : z ∈ F.roots) : ‖G.eval z‖ ≤ 4 ∧ G.eval z ≠ 0 := by
    rw [fn] at hz
    have prim := (isRoot_cyclotomic_iff_charZero (R:=ℂ) (by omega : 0<d)).mp
      ((mem_roots (cyclotomic_ne_zero _ _)).mp hz)
    have nz := prim.norm'_eq_one (by omega : d≠0)
    have nzj : ‖z^j‖=1 := by rw [norm_pow,nz,one_pow]
    have ev : G.eval z=z^j+z+2 := by simp [G,g]
    rw [ev]
    constructor
    · calc
        _ ≤ ‖z^j+z‖+‖(2:ℂ)‖ := norm_add_le _ _
        _ ≤ (‖z^j‖+‖z‖)+‖(2:ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ = _ := by norm_num [nz,nzj]
    · intro h
      have rz : z^j=-2-z := by linear_combination h
      rw [rz] at nzj
      have aa := Complex.sq_norm z
      have bb := Complex.sq_norm (-2-z)
      rw [nz] at aa
      rw [nzj] at bb
      norm_num [Complex.normSq_apply] at aa bb
      have re : z.re = -1 := by nlinarith
      have im : z.im = 0 := by nlinarith
      have zz : z = -1 := by apply Complex.ext <;> simp [re,im]
      exact (Nat.not_le_of_gt hd) (Nat.le_of_dvd (by decide : 0<2)
        (prim.dvd_of_pow_eq_one 2 (by rw [zz];norm_num)))
  have prodBound (l : Multiset ℂ) (sub : l ≤ F.roots) :
      ‖(l.map G.eval).prod‖ ≤ (4:ℝ)^l.card := by
    induction l using Multiset.induction with
    | empty => simp
    | cons a l ih =>
      have ha : a ∈ F.roots := Multiset.mem_of_le sub (Multiset.mem_cons_self _ _)
      have hl := ih ((Multiset.le_cons_self _ _).trans sub)
      simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,norm_mul,pow_succ']
      exact mul_le_mul (atroot a ha).1 hl (norm_nonneg _) (by norm_num)
  have card : F.roots.card=d.totient := by
    rw [(IsAlgClosed.splits F).natDegree_eq_card_roots.symm,fn,natDegree_cyclotomic]
  have limit := prodBound F.roots le_rfl
  rw [← value,card] at limit
  have nonzero : (F.roots.map G.eval).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨z,hz,eq⟩ := Multiset.mem_map.mp h
    exact (atroot z hz).2 eq
  constructor
  · intro hz
    apply nonzero
    rw [← value,Int.natAbs_eq_zero.mp hz,Int.cast_zero]
  · exact_mod_cast (by simpa using limit : ((f.resultant g).natAbs:ℝ) ≤ 4^d.totient)

theorem index_divides {t d j : ℕ} (tp : t.Prime) (hd : 2 < d) (dt : d ∣ t-1)
    {y : ZMod t} (a : IsPrimitiveRoot y d) (hit : y^j=-2-y) :
    let f := cyclotomic d ℤ
    let g : ℤ[X] := X^j+X+2
    t ∣ (f.resultant g).natAbs := by
  have : Fact t.Prime := ⟨tp⟩
  have lt : d < t := by have := tp.two_le; have := Nat.le_of_dvd (by omega : 0<t-1) dt; omega
  have : NeZero (d:ZMod t) := ⟨fun eq => lt.not_ge
    (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp eq))⟩
  intro f g
  let ι := Int.castRingHom (ZMod t)
  have fn : f.map ι = cyclotomic d (ZMod t) := map_cyclotomic d ι
  have degree : f.natDegree ≠ 0 := by rw [show f.natDegree=d.totient from natDegree_cyclotomic ..]; exact (Nat.totient_pos.mpr (by omega)).ne'
  obtain ⟨p,q,_,_,bez⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl degree)
  have ev := congrArg (fun P : ℤ[X] => eval y (P.map ι)) bez
  have fr := (isRoot_cyclotomic_iff.mpr a).eq_zero
  have gr : (g.map ι).eval y=0 := by simp [g,hit]
  have h : (t:ℤ) ∣ f.resultant g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by simpa [fn,fr,gr] using ev.symm)
  exact_mod_cast Int.natAbs_dvd_natAbs.mpr h

/-- If d divides 24, every unit modulo d squares to one. Thus a singly
marked orbit excludes every order dividing 24, without any bound on t. -/
theorem exclude_divisors_twentyfour {d s : ℕ} (dd : d ∣ 24) (cop : s.Coprime d) :
    s*s ≡ 1 [MOD d] := by
  have pos : 0 < d := Nat.pos_of_dvd_of_pos dd (by decide)
  have cap := Nat.le_of_dvd (by decide : 0 < 24) dd
  let a : Fin 25 := ⟨d,by omega⟩
  let b : Fin 25 := ⟨s%d,by have := Nat.mod_lt s pos; omega⟩
  have table : ∀ i j : Fin 25, i.val ∣ 24 → j.val.Coprime i.val →
      (j.val*j.val)%i.val=1%i.val := by decide
  have h := table a b dd (by change (s%d).Coprime d; simpa only [Nat.Coprime, ← Nat.gcd_rec d s, Nat.gcd_comm d s] using cop)
  change (s*s)%d=1%d
  simpa only [a,b,←Nat.mul_mod] using h

/-- Raising the dyadic base to order d also kills the entire odd-order
part of two. This test discards candidate primes irrespective of u. -/
theorem odd_part_test {t d u h m : ℕ} (tp : t.Prime) (nt : t ≠ 2)
    (parts : t-1=2^h*m) (odd : Odd m)
    (eq : ((2:ZMod t)^(2^u))^d=1) : ((2:ZMod t)^(2^h))^d=1 := by
  have : Fact t.Prime := ⟨tp⟩
  have nz : (2:ZMod t)≠0 := by
    intro z
    have dvd := (ZMod.natCast_eq_zero_iff 2 t).mp (by exact z)
    exact nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp dvd)
  let v := ((2:ZMod t)^(2^h))^d
  have left : v^(2^u)=1 := by
    change (((2:ZMod t)^(2^h))^d)^(2^u)=1
    rw [pow_right_comm _ d (2^u), pow_right_comm _ (2^h) (2^u),pow_right_comm _ (2^h) d,eq,one_pow]
  have right : v^m=1 := by
    change (((2:ZMod t)^(2^h))^d)^m=1
    rw [pow_right_comm _ d m, ←pow_mul (2:ZMod t) (2^h) m, ←parts,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  have hc : (2^u).Coprime m := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun d => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d))).pow_left _
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one left) (orderOf_dvd_of_pow_eq_one right)
  rw [hc.gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

/-- The order of the dyadic base divides every binary period. -/
theorem dyadic_order_dvd {t u m : ℕ} (per : (2:ZMod t)^m=1) :
    orderOf ((2:ZMod t)^(2^u)) ∣ m := by
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_right_comm,per,one_pow]

/-- An integer Bezout identity for the reflected primitive roots of order 5. -/
theorem certificate_5 {t : ℕ} (tp : t.Prime) {y : ZMod t}
    (a : IsPrimitiveRoot y 5) (b : IsPrimitiveRoot (-2-y) 5) :
    t ∈ ([2, 11] : List ℕ) := by
  have : Fact t.Prime := ⟨tp⟩
  have vanish (z : ZMod t) (hz : IsPrimitiveRoot z 5) : 1 + z + z^2 + z^3 + z^4=0 := by
    have nz1 : z^1-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 1 (sub_eq_zero.mp h)
      norm_num at hdiv
    have product : (1 + z + z^2 + z^3 + z^4)*((z^1-1))=(z^5-1)*(1) := by ring
    rw [hz.pow_eq_one,sub_self,zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_right (nz1)
  have identity : ((22:ℕ):ZMod t) =
      (88 + 127*y + 60*y^2 + 10*y^3)*(1 + y + y^2 + y^3 + y^4) +
      (-6 - 7*y - 10*y^3)*(1 + (-2-y) + (-2-y)^2 + (-2-y)^3 + (-2-y)^4) := by ring
  rw [vanish y a, vanish (-2-y) b,mul_zero,mul_zero,add_zero] at identity
  have h := (ZMod.natCast_eq_zero_iff _ _).mp identity
  change t ∣ 2*11 at h
  simp only [tp.dvd_mul, (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 11))] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto
/-- An integer Bezout identity for the reflected primitive roots of order 7. -/
theorem certificate_7 {t : ℕ} (tp : t.Prime) {y : ZMod t}
    (a : IsPrimitiveRoot y 7) (b : IsPrimitiveRoot (-2-y) 7) :
    t ∈ ([2, 29, 71] : List ℕ) := by
  have : Fact t.Prime := ⟨tp⟩
  have vanish (z : ZMod t) (hz : IsPrimitiveRoot z 7) : 1 + z + z^2 + z^3 + z^4 + z^5 + z^6=0 := by
    have nz1 : z^1-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 1 (sub_eq_zero.mp h)
      norm_num at hdiv
    have product : (1 + z + z^2 + z^3 + z^4 + z^5 + z^6)*((z^1-1))=(z^7-1)*(1) := by ring
    rw [hz.pow_eq_one,sub_self,zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_right (nz1)
  have identity : ((4118:ℕ):ZMod t) =
      (73434 + 175619*y + 167076*y^2 + 80598*y^3 + 19740*y^4 + 1974*y^5)*(1 + y + y^2 + y^3 + y^4 + y^5 + y^6) +
      (-1612 - 731*y - 672*y^2 - 1638*y^3 - 1974*y^5)*(1 + (-2-y) + (-2-y)^2 + (-2-y)^3 + (-2-y)^4 + (-2-y)^5 + (-2-y)^6) := by ring
  rw [vanish y a, vanish (-2-y) b,mul_zero,mul_zero,add_zero] at identity
  have h := (ZMod.natCast_eq_zero_iff _ _).mp identity
  change t ∣ 2*29*71 at h
  simp only [tp.dvd_mul, (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 29)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 71))] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto
/-- An integer Bezout identity for the reflected primitive roots of order 9. -/
theorem certificate_9 {t : ℕ} (tp : t.Prime) {y : ZMod t}
    (a : IsPrimitiveRoot y 9) (b : IsPrimitiveRoot (-2-y) 9) :
    t ∈ ([2, 73, 127] : List ℕ) := by
  have : Fact t.Prime := ⟨tp⟩
  have vanish (z : ZMod t) (hz : IsPrimitiveRoot z 9) : 1 + z^3 + z^6=0 := by
    have nz3 : z^3-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 3 (sub_eq_zero.mp h)
      norm_num at hdiv
    have product : (1 + z^3 + z^6)*((z^3-1))=(z^9-1)*(1) := by ring
    rw [hz.pow_eq_one,sub_self,zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_right (nz3)
  have identity : ((18542:ℕ):ZMod t) =
      (447752 + 1045719*y + 943965*y^2 + 423307*y^3 + 95238*y^4 + 8658*y^5)*(1 + y^3 + y^6) +
      (-7530 + 5433*y - 2805*y^2 - 7723*y^3 + 8658*y^4 - 8658*y^5)*(1 + (-2-y)^3 + (-2-y)^6) := by ring
  rw [vanish y a, vanish (-2-y) b,mul_zero,mul_zero,add_zero] at identity
  have h := (ZMod.natCast_eq_zero_iff _ _).mp identity
  change t ∣ 2*73*127 at h
  simp only [tp.dvd_mul, (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 73)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 127))] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto
/-- An integer Bezout identity for the reflected primitive roots of order 10. -/
theorem certificate_10 {t : ℕ} (tp : t.Prime) {y : ZMod t}
    (a : IsPrimitiveRoot y 10) (b : IsPrimitiveRoot (-2-y) 10) :
    t ∈ ([2, 5, 11] : List ℕ) := by
  have : Fact t.Prime := ⟨tp⟩
  have vanish (z : ZMod t) (hz : IsPrimitiveRoot z 10) : 1 - z + z^2 - z^3 + z^4=0 := by
    have nz5 : z^5-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 5 (sub_eq_zero.mp h)
      norm_num at hdiv
    have nz2 : z^2-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 2 (sub_eq_zero.mp h)
      norm_num at hdiv
    have product : (1 - z + z^2 - z^3 + z^4)*((z^5-1)*(z^2-1))=(z^10-1)*(-1 + z) := by ring
    rw [hz.pow_eq_one,sub_self,zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_right (mul_ne_zero nz5 nz2)
  have identity : ((550:ℕ):ZMod t) =
      (178 + 179*y + 64*y^2 + 8*y^3)*(1 - y + y^2 - y^3 + y^4) +
      (12 - 19*y + 16*y^2 - 8*y^3)*(1 - (-2-y) + (-2-y)^2 - (-2-y)^3 + (-2-y)^4) := by ring
  rw [vanish y a, vanish (-2-y) b,mul_zero,mul_zero,add_zero] at identity
  have h := (ZMod.natCast_eq_zero_iff _ _).mp identity
  change t ∣ 2*5*5*11 at h
  simp only [tp.dvd_mul, (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 11))] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto
/-- An integer Bezout identity for the reflected primitive roots of order 11. -/
theorem certificate_11 {t : ℕ} (tp : t.Prime) {y : ZMod t}
    (a : IsPrimitiveRoot y 11) (b : IsPrimitiveRoot (-2-y) 11) :
    t ∈ ([2, 23, 67, 419, 991] : List ℕ) := by
  have : Fact t.Prime := ⟨tp⟩
  have vanish (z : ZMod t) (hz : IsPrimitiveRoot z 11) : 1 + z + z^2 + z^3 + z^4 + z^5 + z^6 + z^7 + z^8 + z^9 + z^10=0 := by
    have nz1 : z^1-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 1 (sub_eq_zero.mp h)
      norm_num at hdiv
    have product : (1 + z + z^2 + z^3 + z^4 + z^5 + z^6 + z^7 + z^8 + z^9 + z^10)*((z^1-1))=(z^11-1)*(1) := by ring
    rw [hz.pow_eq_one,sub_self,zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_right (nz1)
  have identity : ((1279735778:ℕ):ZMod t) =
      (444029092810 + 1909745929393*y + 3662549980012*y^2 + 4120882641722*y^3 + 2998629529060*y^4 + 1463415192338*y^5 + 478951316316*y^6 + 101367166186*y^7 + 12590342820*y^8 + 699463490*y^9)*(1 + y + y^2 + y^3 + y^4 + y^5 + y^6 + y^7 + y^8 + y^9 + y^10) +
      (-648242104 - 98719065*y - 505749552*y^2 - 277945162*y^3 - 302780720*y^4 - 486168650*y^5 - 110079728*y^6 - 644423626*y^7 - 699463490*y^9)*(1 + (-2-y) + (-2-y)^2 + (-2-y)^3 + (-2-y)^4 + (-2-y)^5 + (-2-y)^6 + (-2-y)^7 + (-2-y)^8 + (-2-y)^9 + (-2-y)^10) := by ring
  rw [vanish y a, vanish (-2-y) b,mul_zero,mul_zero,add_zero] at identity
  have h := (ZMod.natCast_eq_zero_iff _ _).mp identity
  change t ∣ 2*23*67*419*991 at h
  simp only [tp.dvd_mul, (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 23)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 67)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 419)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 991))] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto
/-- An integer Bezout identity for the reflected primitive roots of order 13. -/
theorem certificate_13 {t : ℕ} (tp : t.Prime) {y : ZMod t}
    (a : IsPrimitiveRoot y 13) (b : IsPrimitiveRoot (-2-y) 13) :
    t ∈ ([2, 3, 53, 79, 131, 1327, 2003, 7229] : List ℕ) := by
  have : Fact t.Prime := ⟨tp⟩
  have vanish (z : ZMod t) (hz : IsPrimitiveRoot z 13) : 1 + z + z^2 + z^3 + z^4 + z^5 + z^6 + z^7 + z^8 + z^9 + z^10 + z^11 + z^12=0 := by
    have nz1 : z^1-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 1 (sub_eq_zero.mp h)
      norm_num at hdiv
    have product : (1 + z + z^2 + z^3 + z^4 + z^5 + z^6 + z^7 + z^8 + z^9 + z^10 + z^11 + z^12)*((z^1-1))=(z^13-1)*(1) := by ring
    rw [hz.pow_eq_one,sub_self,zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_right (nz1)
  have identity : ((63234720578055318:ℕ):ZMod t) =
      (94007642059056718208 + 495537223157075278223*y + 1191824336312042888156*y^2 + 1727775048924324439442*y^3 + 1677504242814622392820*y^4 + 1145180004400021814666*y^5 + 560823197386885649996*y^6 + 197000089808252982082*y^7 + 48639245608656604772*y^8 + 8038745769980092154*y^9 + 800449297664112668*y^10 + 36384058984732394*y^11)*(1 + y + y^2 + y^3 + y^4 + y^5 + y^6 + y^7 + y^8 + y^9 + y^10 + y^11 + y^12) +
      (-34399270354624190 - 3769883454637591*y - 29029253274628048*y^2 - 10561222849260642*y^3 - 21058057048021968*y^4 - 19338949514225250*y^5 - 11997064603440592*y^6 - 28056628719454946*y^7 - 4262531291533840*y^8 - 34252793338965474*y^9 - 36384058984732394*y^11)*(1 + (-2-y) + (-2-y)^2 + (-2-y)^3 + (-2-y)^4 + (-2-y)^5 + (-2-y)^6 + (-2-y)^7 + (-2-y)^8 + (-2-y)^9 + (-2-y)^10 + (-2-y)^11 + (-2-y)^12) := by ring
  rw [vanish y a, vanish (-2-y) b,mul_zero,mul_zero,add_zero] at identity
  have h := (ZMod.natCast_eq_zero_iff _ _).mp identity
  change t ∣ 2*3*53*79*131*1327*2003*7229 at h
  simp only [tp.dvd_mul, (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 53)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 79)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 131)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 1327)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2003)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 7229))] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto
/-- An integer Bezout identity for the reflected primitive roots of order 14. -/
theorem certificate_14 {t : ℕ} (tp : t.Prime) {y : ZMod t}
    (a : IsPrimitiveRoot y 14) (b : IsPrimitiveRoot (-2-y) 14) :
    t ∈ ([2, 7, 29, 43] : List ℕ) := by
  have : Fact t.Prime := ⟨tp⟩
  have vanish (z : ZMod t) (hz : IsPrimitiveRoot z 14) : 1 - z + z^2 - z^3 + z^4 - z^5 + z^6=0 := by
    have nz7 : z^7-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 7 (sub_eq_zero.mp h)
      norm_num at hdiv
    have nz2 : z^2-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 2 (sub_eq_zero.mp h)
      norm_num at hdiv
    have product : (1 - z + z^2 - z^3 + z^4 - z^5 + z^6)*((z^7-1)*(z^2-1))=(z^14-1)*(-1 + z) := by ring
    rw [hz.pow_eq_one,sub_self,zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_right (mul_ne_zero nz7 nz2)
  have identity : ((122206:ℕ):ZMod t) =
      (86392 + 164399*y + 128640*y^2 + 51584*y^3 + 10560*y^4 + 880*y^5)*(1 - y + y^2 - y^3 + y^4 - y^5 + y^6) +
      (282 - 1327*y + 2176*y^2 - 2304*y^3 + 1760*y^4 - 880*y^5)*(1 - (-2-y) + (-2-y)^2 - (-2-y)^3 + (-2-y)^4 - (-2-y)^5 + (-2-y)^6) := by ring
  rw [vanish y a, vanish (-2-y) b,mul_zero,mul_zero,add_zero] at identity
  have h := (ZMod.natCast_eq_zero_iff _ _).mp identity
  change t ∣ 2*7*7*29*43 at h
  simp only [tp.dvd_mul, (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 7)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 29)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 43))] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto
/-- An integer Bezout identity for the reflected primitive roots of order 15. -/
theorem certificate_15 {t : ℕ} (tp : t.Prime) {y : ZMod t}
    (a : IsPrimitiveRoot y 15) (b : IsPrimitiveRoot (-2-y) 15) :
    t ∈ ([2, 31, 751, 811] : List ℕ) := by
  have : Fact t.Prime := ⟨tp⟩
  have vanish (z : ZMod t) (hz : IsPrimitiveRoot z 15) : 1 - z + z^3 - z^4 + z^5 - z^7 + z^8=0 := by
    have nz5 : z^5-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 5 (sub_eq_zero.mp h)
      norm_num at hdiv
    have nz3 : z^3-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 3 (sub_eq_zero.mp h)
      norm_num at hdiv
    have product : (1 - z + z^3 - z^4 + z^5 - z^7 + z^8)*((z^5-1)*(z^3-1))=(z^15-1)*(-1 + z) := by ring
    rw [hz.pow_eq_one,sub_self,zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_right (mul_ne_zero nz5 nz3)
  have identity : ((37761782:ℕ):ZMod t) =
      (5808263522 + 18313512247*y + 24199242592*y^2 + 17619978085*y^3 + 7679389305*y^4 + 2008516761*y^5 + 292258736*y^6 + 18266171*y^7)*(1 - y + y^3 - y^4 + y^5 - y^7 + y^8) +
      (-17433540 + 33270685*y - 29393750*y^2 + 6807915*y^3 + 15217975*y^4 - 35770293*y^5 + 36532342*y^6 - 18266171*y^7)*(1 - (-2-y) + (-2-y)^3 - (-2-y)^4 + (-2-y)^5 - (-2-y)^7 + (-2-y)^8) := by ring
  rw [vanish y a, vanish (-2-y) b,mul_zero,mul_zero,add_zero] at identity
  have h := (ZMod.natCast_eq_zero_iff _ _).mp identity
  change t ∣ 2*31*751*811 at h
  simp only [tp.dvd_mul, (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 31)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 751)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 811))] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto
/-- An integer Bezout identity for the reflected primitive roots of order 16. -/
theorem certificate_16 {t : ℕ} (tp : t.Prime) {y : ZMod t}
    (a : IsPrimitiveRoot y 16) (b : IsPrimitiveRoot (-2-y) 16) :
    t ∈ ([2, 17, 113] : List ℕ) := by
  have : Fact t.Prime := ⟨tp⟩
  have vanish (z : ZMod t) (hz : IsPrimitiveRoot z 16) : 1 + z^8=0 := by
    have nz8 : z^8-1 ≠ 0 := by
      intro h
      have hdiv := hz.dvd_of_pow_eq_one 8 (sub_eq_zero.mp h)
      norm_num at hdiv
    have product : (1 + z^8)*((z^8-1))=(z^16-1)*(1) := by ring
    rw [hz.pow_eq_one,sub_self,zero_mul] at product
    exact (mul_eq_zero.mp product).resolve_right (nz8)
  have identity : ((61472:ℕ):ZMod t) =
      (1686483 + 5389441*y + 7360353*y^2 + 5608863*y^3 + 2578641*y^4 + 715167*y^5 + 110745*y^6 + 7383*y^7)*(1 + y^8) +
      (-6323 + 4223*y - 1377*y^2 - 1695*y^3 + 4431*y^4 - 6399*y^5 + 7383*y^6 - 7383*y^7)*(1 + (-2-y)^8) := by ring
  rw [vanish y a, vanish (-2-y) b,mul_zero,mul_zero,add_zero] at identity
  have h := (ZMod.natCast_eq_zero_iff _ _).mp identity
  change t ∣ 2*2*2*2*2*17*113 at h
  simp only [tp.dvd_mul, (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 17)), (Nat.prime_dvd_prime_iff_eq tp (by norm_num1 : Nat.Prime 113))] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- The forward orbit of two under squaring is enough to test all dyadic levels. -/
theorem square_orbit {t : ℕ} (L : List ℕ) (start : 2%t ∈ L)
    (closed : ∀ i ∈ L, i*i%t ∈ L) (u : ℕ) : (2^(2^u))%t ∈ L := by
  induction u with
  | zero => simpa using start
  | succ u ih =>
    rw [pow_succ 2 u, pow_mul, pow_two, Nat.mul_mod]
    exact closed _ ih

/-- The complete list of dyadic base and index residues at order at most sixteen. -/
theorem low_order_list {t u s d : ℕ} (tp : t.Prime) (nt : t≠2)
    (lo : 2<d) (hi : d≤16) (dd : d∣t-1) (cop : s.Coprime d)
    (inv : ¬s*s ≡ 1 [MOD d])
    (hx : orderOf ((2:ZMod t)^(2^u))=d) {y : ZMod t}
    (choice : y=(2:ZMod t)^(2^u) ∨ y=((2:ZMod t)^(2^u))^s)
    (hy : IsPrimitiveRoot y d) (hz : IsPrimitiveRoot (-2-y) d) (reflect : y^s=-2-y) :
    ((2^(2^u))%t,s%d) ∈ (match t with
    | 11 => [(2, 7), (4, 2), (5, 3), (3, 3), (9, 2)]
    | 23 => [(3, 2), (3, 9), (9, 2), (12, 5), (12, 6), (6, 2), (6, 6), (13, 2), (13, 9), (8, 6), (18, 5), (18, 6)]
    | 43 => [(2, 9)]
    | 53 => [(16, 3), (16, 9), (15, 3), (36, 9)]
    | 73 => [(2, 4), (2, 7), (16, 4), (55, 7)]
    | _ => [] : List (ℕ × ℕ)) := by
  have skip (dv : d ∣ 24) : False := inv (exclude_divisors_twentyfour dv cop)
  have pass := IsPrimitiveRoot.iff_orderOf.mpr hx
  have xp := pass.pow_eq_one
  have fail (k : ℕ) (h : ¬d∣k) : ((2:ZMod t)^(2^u))^k ≠ 1 :=
    fun hit => h (pass.dvd_of_pow_eq_one _ hit)
  have cop' : (s%d).Coprime d := by simpa only [Nat.Coprime,←Nat.gcd_rec d s,Nat.gcd_comm d s] using cop
  have inv' : (s%d*(s%d))%d ≠ 1%d := by simpa only [Nat.ModEq,←Nat.mul_mod] using inv
  have ypow : y^(s%d)=y^s := by rw [hy.eq_orderOf, pow_mod_orderOf]
  have xpow : ((2:ZMod t)^(2^u))^(s%d)=((2:ZMod t)^(2^u))^s := by rw [←hx, pow_mod_orderOf]
  have either : let X := (2:ZMod t)^(2^u)
                X+X^(s%d)+2=0 ∨ X^(s%d)+(X^(s%d))^(s%d)+2=0 := by
    intro x
    rcases choice with h | h
    · left; change ((2:ZMod t)^(2^u))+((2:ZMod t)^(2^u))^(s%d)+2=0
      rw [←h,ypow,reflect];ring
    · right; change ((2:ZMod t)^(2^u))^(s%d)+(((2:ZMod t)^(2^u))^(s%d))^(s%d)+2=0
      rw [xpow,←h,ypow,reflect];ring
  interval_cases d
  · exact (skip (by decide)).elim
  · exact (skip (by decide)).elim
  · have c := certificate_5 tp hy hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl
    · norm_num at dd
    · let a : Fin 11 := ⟨(2^(2^u))%11, Nat.mod_lt _ (by decide)⟩
      let j : Fin 5 := ⟨s%5,Nat.mod_lt _ (by decide)⟩
      have orbit := square_orbit (t:=11) [2, 4, 5, 3, 9] (by decide) (by decide) u
      have cast_a : (a.val : ZMod 11)=(2:ZMod 11)^(2^u) := by
        simp [a,ZMod.natCast_mod]
      have test : ∀ (a : Fin 11) (j : Fin 5), a.val ∈ ([2, 4, 5, 3, 9] : List ℕ) →
          j.val.Coprime 5 → (j.val*j.val)%5≠1%5 →
          (a.val:ZMod 11)^5=1 →
          (a.val:ZMod 11)^1≠1 →
          (let v : ZMod 11 := a.val
           v+v^j.val+2=0 ∨ v^j.val+(v^j.val)^j.val+2=0) →
          (a.val,j.val) ∈ ([(2, 7), (4, 2), (5, 3), (3, 3), (9, 2)] : List (ℕ × ℕ)) := by decide
      apply test a j orbit cop' inv'
      · rw [cast_a]; exact xp
      · rw [cast_a]; exact fail 1 (by decide)
      · dsimp only; rw [cast_a]; exact either
  · exact (skip (by decide)).elim
  · have c := certificate_7 tp hy hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl
    · norm_num at dd
    · let a : Fin 29 := ⟨(2^(2^u))%29, Nat.mod_lt _ (by decide)⟩
      let j : Fin 7 := ⟨s%7,Nat.mod_lt _ (by decide)⟩
      have orbit := square_orbit (t:=29) [2, 4, 16, 24, 25] (by decide) (by decide) u
      have cast_a : (a.val : ZMod 29)=(2:ZMod 29)^(2^u) := by
        simp [a,ZMod.natCast_mod]
      have test : ∀ (a : Fin 29) (j : Fin 7), a.val ∈ ([2, 4, 16, 24, 25] : List ℕ) →
          j.val.Coprime 7 → (j.val*j.val)%7≠1%7 →
          (a.val:ZMod 29)^7=1 →
          (a.val:ZMod 29)^1≠1 →
          (let v : ZMod 29 := a.val
           v+v^j.val+2=0 ∨ v^j.val+(v^j.val)^j.val+2=0) →
          (a.val,j.val) ∈ ([] : List (ℕ × ℕ)) := by decide
      apply test a j orbit cop' inv'
      · rw [cast_a]; exact xp
      · rw [cast_a]; exact fail 1 (by decide)
      · dsimp only; rw [cast_a]; exact either
    · have hit := odd_part_test (h:=1) (m:=35) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 71)^(2^1))^7=1) hit).elim
  · exact (skip (by decide)).elim
  · have c := certificate_9 tp hy hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl
    · norm_num at dd
    · let a : Fin 73 := ⟨(2^(2^u))%73, Nat.mod_lt _ (by decide)⟩
      let j : Fin 9 := ⟨s%9,Nat.mod_lt _ (by decide)⟩
      have orbit := square_orbit (t:=73) [2, 4, 16, 37, 55, 32] (by decide) (by decide) u
      have cast_a : (a.val : ZMod 73)=(2:ZMod 73)^(2^u) := by
        simp [a,ZMod.natCast_mod]
      have test : ∀ (a : Fin 73) (j : Fin 9), a.val ∈ ([2, 4, 16, 37, 55, 32] : List ℕ) →
          j.val.Coprime 9 → (j.val*j.val)%9≠1%9 →
          (a.val:ZMod 73)^9=1 →
          (a.val:ZMod 73)^3≠1 →
          (let v : ZMod 73 := a.val
           v+v^j.val+2=0 ∨ v^j.val+(v^j.val)^j.val+2=0) →
          (a.val,j.val) ∈ ([(2, 4), (2, 7), (16, 4), (55, 7)] : List (ℕ × ℕ)) := by decide
      apply test a j orbit cop' inv'
      · rw [cast_a]; exact xp
      · rw [cast_a]; exact fail 3 (by decide)
      · dsimp only; rw [cast_a]; exact either
    · have div := dyadic_order_dvd (u:=u) (show (2:ZMod 127)^7=1 by decide)
      rw [hx] at div
      norm_num at div
  · have c := certificate_10 tp hy hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl
    · norm_num at dd
    · norm_num at dd
    · let a : Fin 11 := ⟨(2^(2^u))%11, Nat.mod_lt _ (by decide)⟩
      let j : Fin 10 := ⟨s%10,Nat.mod_lt _ (by decide)⟩
      have orbit := square_orbit (t:=11) [2, 4, 5, 3, 9] (by decide) (by decide) u
      have cast_a : (a.val : ZMod 11)=(2:ZMod 11)^(2^u) := by
        simp [a,ZMod.natCast_mod]
      have test : ∀ (a : Fin 11) (j : Fin 10), a.val ∈ ([2, 4, 5, 3, 9] : List ℕ) →
          j.val.Coprime 10 → (j.val*j.val)%10≠1%10 →
          (a.val:ZMod 11)^10=1 →
          (a.val:ZMod 11)^5≠1 →
          (a.val:ZMod 11)^2≠1 →
          (let v : ZMod 11 := a.val
           v+v^j.val+2=0 ∨ v^j.val+(v^j.val)^j.val+2=0) →
          (a.val,j.val) ∈ ([(2, 7), (4, 2), (5, 3), (3, 3), (9, 2)] : List (ℕ × ℕ)) := by decide
      apply test a j orbit cop' inv'
      · rw [cast_a]; exact xp
      · rw [cast_a]; exact fail 5 (by decide)
      · rw [cast_a]; exact fail 2 (by decide)
      · dsimp only; rw [cast_a]; exact either
  · have c := certificate_11 tp hy hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl | rfl | rfl
    · norm_num at dd
    · let a : Fin 23 := ⟨(2^(2^u))%23, Nat.mod_lt _ (by decide)⟩
      let j : Fin 11 := ⟨s%11,Nat.mod_lt _ (by decide)⟩
      have orbit := square_orbit (t:=23) [2, 4, 16, 3, 9, 12, 6, 13, 8, 18] (by decide) (by decide) u
      have cast_a : (a.val : ZMod 23)=(2:ZMod 23)^(2^u) := by
        simp [a,ZMod.natCast_mod]
      have test : ∀ (a : Fin 23) (j : Fin 11), a.val ∈ ([2, 4, 16, 3, 9, 12, 6, 13, 8, 18] : List ℕ) →
          j.val.Coprime 11 → (j.val*j.val)%11≠1%11 →
          (a.val:ZMod 23)^11=1 →
          (a.val:ZMod 23)^1≠1 →
          (let v : ZMod 23 := a.val
           v+v^j.val+2=0 ∨ v^j.val+(v^j.val)^j.val+2=0) →
          (a.val,j.val) ∈ ([(3, 2), (3, 9), (9, 2), (12, 5), (12, 6), (6, 2), (6, 6), (13, 2), (13, 9), (8, 6), (18, 5), (18, 6)] : List (ℕ × ℕ)) := by decide
      apply test a j orbit cop' inv'
      · rw [cast_a]; exact xp
      · rw [cast_a]; exact fail 1 (by decide)
      · dsimp only; rw [cast_a]; exact either
    · have hit := odd_part_test (h:=1) (m:=33) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 67)^(2^1))^11=1) hit).elim
    · have hit := odd_part_test (h:=1) (m:=209) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 419)^(2^1))^11=1) hit).elim
    · have hit := odd_part_test (h:=1) (m:=495) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 991)^(2^1))^11=1) hit).elim
  · exact (skip (by decide)).elim
  · have c := certificate_13 tp hy hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at dd
    · norm_num at dd
    · let a : Fin 53 := ⟨(2^(2^u))%53, Nat.mod_lt _ (by decide)⟩
      let j : Fin 13 := ⟨s%13,Nat.mod_lt _ (by decide)⟩
      have orbit := square_orbit (t:=53) [2, 4, 16, 44, 28, 42, 15, 13, 10, 47, 36, 24, 46, 49] (by decide) (by decide) u
      have cast_a : (a.val : ZMod 53)=(2:ZMod 53)^(2^u) := by
        simp [a,ZMod.natCast_mod]
      have test : ∀ (a : Fin 53) (j : Fin 13), a.val ∈ ([2, 4, 16, 44, 28, 42, 15, 13, 10, 47, 36, 24, 46, 49] : List ℕ) →
          j.val.Coprime 13 → (j.val*j.val)%13≠1%13 →
          (a.val:ZMod 53)^13=1 →
          (a.val:ZMod 53)^1≠1 →
          (let v : ZMod 53 := a.val
           v+v^j.val+2=0 ∨ v^j.val+(v^j.val)^j.val+2=0) →
          (a.val,j.val) ∈ ([(16, 3), (16, 9), (15, 3), (36, 9)] : List (ℕ × ℕ)) := by decide
      apply test a j orbit cop' inv'
      · rw [cast_a]; exact xp
      · rw [cast_a]; exact fail 1 (by decide)
      · dsimp only; rw [cast_a]; exact either
    · have hit := odd_part_test (h:=1) (m:=39) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 79)^(2^1))^13=1) hit).elim
    · have hit := odd_part_test (h:=1) (m:=65) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 131)^(2^1))^13=1) hit).elim
    · have hit := odd_part_test (h:=1) (m:=663) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 1327)^(2^1))^13=1) hit).elim
    · have hit := odd_part_test (h:=1) (m:=1001) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 2003)^(2^1))^13=1) hit).elim
    · have hit := odd_part_test (h:=2) (m:=1807) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 7229)^(2^2))^13=1) hit).elim
  · have c := certificate_14 tp hy hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl | rfl
    · norm_num at dd
    · norm_num at dd
    · let a : Fin 29 := ⟨(2^(2^u))%29, Nat.mod_lt _ (by decide)⟩
      let j : Fin 14 := ⟨s%14,Nat.mod_lt _ (by decide)⟩
      have orbit := square_orbit (t:=29) [2, 4, 16, 24, 25] (by decide) (by decide) u
      have cast_a : (a.val : ZMod 29)=(2:ZMod 29)^(2^u) := by
        simp [a,ZMod.natCast_mod]
      have test : ∀ (a : Fin 29) (j : Fin 14), a.val ∈ ([2, 4, 16, 24, 25] : List ℕ) →
          j.val.Coprime 14 → (j.val*j.val)%14≠1%14 →
          (a.val:ZMod 29)^14=1 →
          (a.val:ZMod 29)^7≠1 →
          (a.val:ZMod 29)^2≠1 →
          (let v : ZMod 29 := a.val
           v+v^j.val+2=0 ∨ v^j.val+(v^j.val)^j.val+2=0) →
          (a.val,j.val) ∈ ([] : List (ℕ × ℕ)) := by decide
      apply test a j orbit cop' inv'
      · rw [cast_a]; exact xp
      · rw [cast_a]; exact fail 7 (by decide)
      · rw [cast_a]; exact fail 2 (by decide)
      · dsimp only; rw [cast_a]; exact either
    · let a : Fin 43 := ⟨(2^(2^u))%43, Nat.mod_lt _ (by decide)⟩
      let j : Fin 14 := ⟨s%14,Nat.mod_lt _ (by decide)⟩
      have orbit := square_orbit (t:=43) [2, 4, 16, 41] (by decide) (by decide) u
      have cast_a : (a.val : ZMod 43)=(2:ZMod 43)^(2^u) := by
        simp [a,ZMod.natCast_mod]
      have test : ∀ (a : Fin 43) (j : Fin 14), a.val ∈ ([2, 4, 16, 41] : List ℕ) →
          j.val.Coprime 14 → (j.val*j.val)%14≠1%14 →
          (a.val:ZMod 43)^14=1 →
          (a.val:ZMod 43)^7≠1 →
          (a.val:ZMod 43)^2≠1 →
          (let v : ZMod 43 := a.val
           v+v^j.val+2=0 ∨ v^j.val+(v^j.val)^j.val+2=0) →
          (a.val,j.val) ∈ ([(2, 9)] : List (ℕ × ℕ)) := by decide
      apply test a j orbit cop' inv'
      · rw [cast_a]; exact xp
      · rw [cast_a]; exact fail 7 (by decide)
      · rw [cast_a]; exact fail 2 (by decide)
      · dsimp only; rw [cast_a]; exact either
  · have c := certificate_15 tp hy hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl | rfl
    · norm_num at dd
    · have div := dyadic_order_dvd (u:=u) (show (2:ZMod 31)^5=1 by decide)
      rw [hx] at div
      norm_num at div
    · have hit := odd_part_test (h:=1) (m:=375) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 751)^(2^1))^15=1) hit).elim
    · have hit := odd_part_test (h:=1) (m:=405) tp nt (by decide) (by decide) xp
      exact ((by decide : ¬((2:ZMod 811)^(2^1))^15=1) hit).elim
  · have c := certificate_16 tp hy hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl
    · norm_num at dd
    · have div := dyadic_order_dvd (u:=u) (show (2:ZMod 17)^8=1 by decide)
      rw [hx] at div
      norm_num at div
    · have div := dyadic_order_dvd (u:=u) (show (2:ZMod 113)^28=1 by decide)
      rw [hx] at div
      norm_num at div

/-- First-order expansion at a square-zero element, valid at t^(v+1)
when t^v divides the Fermat difference and v is positive. -/
theorem nil_power {R : Type*} [CommRing R] {F : R} (sq : F^2=0) (n : ℕ) :
    (1+F)^n=1+(n:R)*F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (n:R)*sq

/-- The first numerator is affine and the second is quadratic in the
next index digit. The precision includes one digit past the exact Fermat valuation. -/
theorem digit_numerators {x t j m b : ℕ} (tp : t.Prime) (hx : 2 ≤ x) (nx : ¬t∣x)
    (digit : m%t=b) :
    let F := x^(t-1)-1
    let v := F.factorization t
    let M := t^(v+1)
    let s := j+(t-1)*m
    let A := x^j
    let B := A^j
    let P := A*(1+F*b)
    let Q := B*(1+F*(2*j*b+(t-1)*b*b))
    x^s ≡ P [MOD M] ∧ (x^s)^s ≡ Q [MOD M] := by
  intro F v M s A B P Q
  have low := tp.two_le
  have high : 1 < x^(t-1) := Nat.one_lt_pow (by omega) hx
  have hp : x^(t-1)=1+F := by dsimp [F];omega
  have cf := (tp.coprime_iff_not_dvd.mpr nx).symm
  have ft := Nat.ModEq.pow_card_sub_one_eq_one tp cf
  have div : t∣F := (Nat.modEq_iff_dvd' (by omega : 1≤x^(t-1))).mp ft.symm
  have fp : F≠0 := by dsimp [F]; omega
  have vp : 0<v := tp.factorization_pos_of_dvd fp div
  have powdiv : t^v ∣ F := (tp.pow_dvd_iff_le_factorization fp).mpr le_rfl
  have sq : M∣F^2 := (pow_dvd_pow t (by omega : v+1 ≤ v*2)).trans
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd powdiv 2)
  have zsq := (ZMod.natCast_eq_zero_iff _ _).mpr sq
  push_cast at zsq
  have move (i k : ℕ) (h : i ≡ k [MOD t]) : (F*i : ℕ) ≡ (F*k : ℕ) [MOD M] := by
    apply Nat.ModEq.of_dvd (show M ∣ F*t by
      dsimp [M];rw [pow_succ];exact mul_dvd_mul_right powdiv t)
    exact h.mul_left' F
  have mb : m ≡ b [MOD t] := by rw [←digit]; exact (Nat.mod_modEq _ _).symm
  have exp (i k : ℕ) (h : i ≡ k [MOD t]) :
      x^((t-1)*i) ≡ 1+F*k [MOD M] := by
    have h1 : x^((t-1)*i) ≡ 1+F*i [MOD M] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      rw [pow_mul,hp]
      push_cast
      simpa only [mul_comm (i:ZMod M)] using nil_power zsq i
    exact h1.trans ((move i k h).add_left 1)
  constructor
  · dsimp only [s,A,P]
    rw [pow_add]
    exact (exp m b mb).mul_left _
  · let T (i : ℕ) := 2*j*i+(t-1)*i*i
    have diff : T m ≡ T b [MOD t] :=
      (mb.mul_left (2*j)).add ((mb.mul_left (t-1)).mul mb)
    have ss : s*s=j*j+(t-1)*T m := by dsimp [s,T];ring
    dsimp only [Q,B,A]
    rw [←pow_mul,ss,pow_add,←pow_mul]
    exact (exp (T m) (T b) diff).mul_left _

/-- Removing the two denominators preserves the gcd with the full prime
power. Neither denominator is divisible by an external prime. -/
theorem capped_charge {t x s Y Z M P Q : ℕ} (tp : t.Prime) (nt : ¬t∣x+1)
    (nx : ¬t∣x) (odd : Odd s) (cop : s.Coprime (t-1))
    (power : ∃ k, M=t^k)
    (eq : x^s+1=(x+1)*Y) (eq' : (x^s)^s+1=(x^s+1)*Z)
    (first : x^s ≡ P [MOD M]) (second : (x^s)^s ≡ Q [MOD M]) :
    M.gcd ((1+Y)*(1+Z)) = M.gcd ((x+P+2)*(P+Q+2)) := by
  have : Fact t.Prime := ⟨tp⟩
  have away : (x:ZMod t)≠-1 := by
    intro h
    apply nt
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [h];ring
  have nz : (x:ZMod t)≠0 := fun h => nx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have away' := power_away nz away odd cop
  have nt' : ¬t ∣ x^s+1 := by
    intro div
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr div
    push_cast at hh
    exact away' (eq_neg_of_add_eq_zero_left hh)
  obtain ⟨k,hk⟩ := power
  have cd : M.Coprime ((x+1)*(x^s+1)) := hk ▸
    ((tp.coprime_iff_not_dvd.mpr nt).mul_right (tp.coprime_iff_not_dvd.mpr nt')).pow_left k
  have e : ((x+1)*(x^s+1))*((1+Y)*(1+Z))=(x+x^s+2)*(x^s+(x^s)^s+2) := by
    have a : (x+1)*(1+Y)=x+x^s+2 := by nlinarith only [eq]
    have b : (x^s+1)*(1+Z)=x^s+(x^s)^s+2 := by nlinarith only [eq']
    rw [←a,←b]; ring
  have h := ((first.add_left x).add_right 2).mul ((first.add second).add_right 2)
  rw [← e] at h
  have hh := h.gcd_eq
  rw [Nat.Coprime.gcd_mul_left_cancel _ cd.symm] at hh
  simpa only [Nat.gcd_comm _ M] using hh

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


/-- Small orders have only the following possible pairs of base and exponent residues. -/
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
    ¬t∣x+1 → t∉([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ) →
    (∀n,(t∣Y n+1 ∧ ¬t∣Z n+1) ∨ (t∣Z n+1 ∧ ¬t∣Y n+1)) →
    (∀E : Finset ℕ,(E:Set ℕ)⊆L → (σ c*(∏q∈E,(1+q))).factorization t+1≤c.factorization t) →
    let d := orderOf (x:ZMod t)
    d≤16 → (x%t,j%d)∈(match t with
    | 11 => [(2, 7), (4, 2), (5, 3), (3, 3), (9, 2)]
    | 23 => [(3, 2), (3, 9), (9, 2), (12, 5), (12, 6), (6, 2), (6, 6), (13, 2), (13, 9), (8, 6), (18, 5), (18, 6)]
    | 43 => [(2, 9)]
    | 53 => [(16, 3), (16, 9), (15, 3), (36, 9)]
    | 73 => [(2, 4), (2, 7), (16, 4), (55, 7)]
    | _ => [] : List (ℕ × ℕ)) →
    ¬Tendsto s atTop atTop

/-- For larger orders the prime divides a nonzero bounded integer. A fixed next digit computes a lower bound on the charge of the escaping rows. -/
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
    ¬t∣x+1 → t∉([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ) →
    (∀n,(t∣Y n+1 ∧ ¬t∣Z n+1) ∨ (t∣Z n+1 ∧ ¬t∣Y n+1)) →
    (∀E : Finset ℕ,(E:Set ℕ)⊆L → (σ c*(∏q∈E,(1+q))).factorization t+1≤c.factorization t) →
    let d := orderOf (x:ZMod t)
    let i := j%d
    let R := ((cyclotomic d ℤ).resultant (X^i+X+2 : ℤ[X])).natAbs
    let V := (cyclotomic d ℤ).resultant ((cyclotomic d ℤ).comp (-2-X))
    17≤d → ¬d∣24 → V≠0 → (t:ℤ)∣V → t∣R → 0<R → R≤4^d.totient →
    ∀ b<t, (∀n,(s n/(t-1))%t=b) →
    let F := x^(t-1)-1
    let M := t^(F.factorization t+1)
    let A := x^j
    let P := A*(1+F*b)
    let Q := A^j*(1+F*(2*j*b+(t-1)*b*b))
    let k := (M.gcd ((x+P+2)*(P+Q+2))).factorization t
    (∀E : Finset ℕ,(E:Set ℕ)⊆L → (σ c*(∏q∈E,(1+q))).factorization t+k≤c.factorization t) →
    ¬Tendsto s atTop atTop

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1.H2 := by
  intro low high c u t j s Y Z S L x σ co kernel tm jc sample stable gain rays away excluded single prior grow
  have tp := Nat.prime_of_mem_primeFactors tm
  have tc := Nat.dvd_of_mem_primeFactors tm
  have nt : t ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr co) (even_iff_two_dvd.mpr tc)
  have nx : ¬t∣x := fun h => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow h))
  have xpos : 2 ≤ x := Nat.le_pow (by positivity)
  have mc (n : ℕ) : s n ≡ j [MOD t-1] := by
    rw [←(sample n).2.2.2.1]
    exact (Nat.mod_modEq _ _).symm
  have cp (n : ℕ) : (s n).Coprime (t-1) := by
    change (s n).gcd (t-1)=1
    rw [(mc n).gcd_eq]
    exact jc
  obtain ⟨_,odd,_,_,ey,ez,_⟩ := sample 0
  let d := orderOf (x:ZMod t)
  obtain ⟨lo,dd,inv,y,choice,hy,hz,reflect⟩ := reflected_edge tp odd (cp 0) nx away ey ez (single 0)
  have md : s 0 ≡ j [MOD d] := (mc 0).of_dvd dd
  have copd : (s 0).Coprime d := (cp 0).coprime_dvd_right dd
  have hx : orderOf ((2:ZMod t)^(2^u))=d := by simp [d,x]
  by_cases small : d≤16
  · have table := low_order_list tp nt lo small dd copd inv hx
      (by simpa [x] using choice) hy hz reflect
    rw [show s 0%d=j%d from md] at table
    exact low c u t j s Y Z S L co kernel tm jc sample stable gain rays away excluded single prior small table grow
  have non24 : ¬d∣24 := fun h => inv (exclude_divisors_twentyfour h copd)
  have refl' : y^(j%d)=-2-y := by
    rw [←show s 0%d=j%d from md,show d=orderOf y from hy.eq_orderOf,pow_mod_orderOf]
    exact reflect
  have div := index_divides tp lo dd hy refl'
  have bound := index_resultant lo (j%d)
  let digit (n : ℕ) : Fin t := ⟨s n/(t-1)%t,Nat.mod_lt _ tp.pos⟩
  obtain ⟨b,_,freq⟩ := (frequently_exists_finset (l := (atTop : Filter ℕ)) (univ : Finset (Fin t))).mp
    (Eventually.of_forall (fun n => show ∃ b ∈ univ, digit n = b from ⟨digit n,mem_univ _,rfl⟩)).frequently
  obtain ⟨f,mono,good⟩ := extraction_of_frequently_atTop freq
  have digit_eq (n : ℕ) : (s (f n)/(t-1))%t=b.val := congrArg Fin.val (good n)
  let F := x^(t-1)-1
  let M := t^(F.factorization t+1)
  let A := x^j
  let P := A*(1+F*b.val)
  let Q := A^j*(1+F*(2*j*b.val+(t-1)*b.val*b.val))
  let D := M.gcd ((x+P+2)*(P+Q+2))
  let a (n : ℕ) := 2^u*s (f n)*s (f n)
  have cost (n : ℕ) : t^D.factorization t ∣ (2^(a n)+1)*(1+Y (f n))*(1+Z (f n)) := by
    obtain ⟨_,odd,_,res,ey,ez,_⟩ := sample (f n)
    have eqs : j+(t-1)*(s (f n)/(t-1))=s (f n) := by
      rw [←res]; exact Nat.mod_add_div _ _
    have both := digit_numerators (j:=j) tp xpos nx (digit_eq n)
    dsimp only at both
    rw [eqs] at both
    have e := capped_charge tp away nx odd (cp (f n)) (M:=M) ⟨F.factorization t+1,rfl⟩ ey ez both.1 both.2
    have h : D∣(1+Y (f n))*(1+Z (f n)) := by
      change M.gcd ((1+Y (f n))*(1+Z (f n)))=D at e
      rw [←e]
      exact Nat.gcd_dvd_right _ _
    rw [Nat.mul_assoc]
    exact dvd_mul_of_dvd_right ((Nat.ordProj_dvd D t).trans h) _
  have st (q : ℕ) := mono.tendsto_atTop.eventually (stable q)
  have grows := grow.comp mono.tendsto_atTop
  have bounds (n : ℕ) : s (f n) ≤ Y (f n) ∧ s (f n) ≤ Z (f n) := by
    obtain ⟨sp,_,large,_,ey,ez,_⟩ := sample (f n)
    have sx : x+1 < s (f n) := (le_max_left _ _).trans_lt large
    have bx : 2 ≤ x^(s (f n)) := xpos.trans (Nat.le_pow sp.pos)
    exact ⟨index_le_quotient xpos (by omega) ey,index_le_quotient bx (by omega) ez⟩
  have filt := limit_charge (a:=a) (Y:=Y ∘ f) (Z:=Z ∘ f) (S:=S ∘ f)
    co tp tc nt (fun n => by
      obtain ⟨sp,_,_,_,_,_,ym,zm,ne,_,_,simple,bal⟩ := sample (f n)
      exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) sp.pos) sp.pos,simple,ym,zm,ne,bal⟩)
    st (tendsto_atTop_mono (fun n => (bounds n).1) grows) (tendsto_atTop_mono (fun n => (bounds n).2) grows)
    (Eventually.of_forall cost).frequently
  exact high c u t j (s ∘ f) (Y ∘ f) (Z ∘ f) (S ∘ f) L co kernel tm jc
    (fun n => sample (f n)) st gain rays away excluded (fun n => single (f n)) prior
    (show 17≤d by omega) non24 (reflection_resultant lo) (reflection_divides tp lo dd hy hz) div (Nat.pos_of_ne_zero bound.1) bound.2 b.val b.isLt digit_eq filt grows

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H2_R1
