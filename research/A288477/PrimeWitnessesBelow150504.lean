import Mathlib

/-!
# A288477 finite lower-bound certificate

Every even natural `m < 150504` has a positive exponent `k` at which
`m+2^k+1` or `m+2^k-1` is prime, or `m+2^k-1 ≤ 1`.
This rules out every such `m` from the OEIS conjecture's defining set.
The qualifying property at 247371098958 and the remaining interval are
independent of this certificate.

The bulk proof uses a segmented sieve and shifts the odd-number masks to
treat both signs at once. The 480 remaining centers use explicit Lucas
certificates with modular exponentiation checked inside Lean's kernel.
The finite sieve is adapted from our Erdős 11 prefix verifier. The
canonical A288477 formulation is credited to @trador01.
-/

namespace OMA.T85SolSieve

/-- One bit in each period of a mask with a power-of-two number of periods. -/
def repeatBit (d r : ℕ) : ℕ → ℕ
  | 0 => 1 <<< r
  | t+1 =>
    let m := repeatBit d r t
    m ||| (m <<< (d <<< t))

lemma repeatBit_marks {d r t i : ℕ}
    (hi : i < d * 2^t) (he : i%d = r) : (repeatBit d r t).testBit i = true := by
  induction t generalizing i with
  | zero =>
    have hd : i < d := by simpa using hi
    have e : i = r := (Nat.mod_eq_of_lt hd).symm.trans he
    subst i
    simp [repeatBit, Nat.testBit_shiftLeft]
  | succ t ih =>
    rw [repeatBit, Nat.testBit_or]
    by_cases hb : i < d*2^t
    · simp [ih hb he]
    · have hle : d*2^t ≤ i := by omega
      have hl : i-d*2^t < d*2^t := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two] at hi
        omega
      have e : i = (i-d*2^t)+d*2^t := by omega
      have hm : (i-d*2^t)%d = r := by
        rw [e, Nat.add_mul_mod_self_left] at he
        exact he
      rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq d t]
      simp [hle, ih hl hm]

/-- The coordinate of the first multiple of an odd modulus in this window
after identifying index `j` with the odd integer `2*j+1`. -/
def residue (s d : ℕ) : ℕ := (d-s%d+(d-1)/2)%d

lemma residue_eq {s d i : ℕ} (hd : Odd d) (hp : 0 < d)
    (h : d ∣ 2*(s+i)+1) : i%d = residue s d := by
  obtain ⟨m,hm⟩ := h
  have ho : Odd (2*(s+i)+1) := ⟨s+i, by omega⟩
  have homog := (Nat.odd_mul.mp (hm ▸ ho)).2
  have hd2 : d = 2*((d-1)/2)+1 := by obtain ⟨a,ha⟩ := hd; omega
  have hm2 : m = 2*(m/2)+1 := by obtain ⟨a,ha⟩ := homog; omega
  have hmul : d*m = 2*(d*(m/2))+d := by
    calc
      d*m = d*(2*(m/2)+1) := congrArg (d*·) hm2
      _ = 2*(d*(m/2))+d := by ring
  have hv : s+i = (d-1)/2+d*(m/2) := by omega
  have hi : s+i ≡ (d-1)/2 [MOD d] := by
    dsimp [Nat.ModEq]
    rw [hv, Nat.add_mul_mod_self_left]
  have hs : s ≡ s%d [MOD d] := by simp [Nat.ModEq]
  have hres : residue s d ≡ d-s%d+(d-1)/2 [MOD d] := by simp [residue, Nat.ModEq]
  have hright := hs.add hres
  have he : s%d+(d-s%d+(d-1)/2)=d+(d-1)/2 := by
    have hs' := Nat.mod_lt s hp
    omega
  rw [he] at hright
  have hb : d+(d-1)/2 ≡ (d-1)/2 [MOD d] := by simp [Nat.ModEq]
  have hc : s+i ≡ s+residue s d [MOD d] := hi.trans (hright.trans hb).symm
  have hout : i ≡ residue s d [MOD d] := Nat.ModEq.add_left_cancel' s hc
  simpa [Nat.ModEq, residue] using hout

/-- Mark a period only when its first occurrence lies in the window.
Moduli longer than the window can contribute at most one bit. -/
def markPeriod (s w d : ℕ) : ℕ :=
  let r := residue s d
  if r < w then
    repeatBit d r (if w ≤ d then 0 else (w/d).log2+1)
  else 0

lemma markPeriod_sound {s w d i : ℕ} (hw : i < w) (hd : Odd d) (hp : 0 < d)
    (h : d ∣ 2*(s+i)+1) : (markPeriod s w d).testBit i = true := by
  have hr := residue_eq hd hp h
  rw [markPeriod, if_pos (hr ▸ (Nat.mod_le i d).trans_lt hw)]
  apply repeatBit_marks _ hr
  split
  · simpa using hw.trans_le ‹w ≤ d›
  · have hb := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_log2_self (n:=w/d))
    rw [Nat.mul_comm] at hb
    exact hw.trans hb


end OMA.T85SolSieve

namespace OMA.T86SolPrime

open OMA.T85SolSieve (markPeriod markPeriod_sound)

/-- Mark multiples of the odd divisor starting at its square. -/
def markFromSquare (s w p : ℕ) : ℕ :=
  let l := max s (p*p/2)
  let skip := l-s
  if skip < w then markPeriod l (w-skip) p <<< skip else 0

lemma markFromSquare_sound {s w p i : ℕ} (hi : i<w) (ho : Odd p) (hp : 0<p)
    (hsq : p*p ≤ 2*(s+i)+1) (hd : p ∣ 2*(s+i)+1) :
    (markFromSquare s w p).testBit i = true := by
  let l := max s (p*p/2)
  let skip := l-s
  have hsl : s ≤ l := le_max_left _ _
  have hl : l ≤ s+i := max_le (by omega) (by omega)
  have hskip : skip ≤ i := by dsimp [skip]; omega
  have hlt : skip < w := hskip.trans_lt hi
  have hej : l+(i-skip)=s+i := by dsimp [skip]; omega
  have hmark : (markPeriod l (w-skip) p).testBit (i-skip) = true := by
    apply markPeriod_sound (by omega) ho hp
    rwa [hej]
  change (if skip < w then markPeriod l (w-skip) p <<< skip else 0).testBit i = true
  rw [if_pos hlt, Nat.testBit_shiftLeft]
  simp [hskip, hmark]

/-- Mark odd composites with an odd prime divisor at most `2*r+1`. -/
def compositeMask (s w : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => markFromSquare s w (2*r+3) ||| compositeMask s w r

lemma compositeMask_dvd {s w r i p : ℕ} (hw : i < w) (hodd : Odd p) (hp : 3 ≤ p)
    (hbound : p ≤ 2*r+1) (hsq : p*p ≤ 2*(s+i)+1) (hd : p ∣ 2*(s+i)+1) :
    (compositeMask s w r).testBit i = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [compositeMask, Nat.testBit_or]
    by_cases hsmall : p ≤ 2*r+1
    · simp [ih hsmall]
    · have e : p=2*r+3 := by obtain ⟨a,ha⟩ := hodd; omega
      rw [← e, markFromSquare_sound hw hodd (by omega) hsq hd]
      rfl

lemma compositeMask_sound {s w root i : ℕ} (hi : i<w) (hgt : 1 < 2*(s+i)+1)
    (hbound : 2*(s+i)+1 ≤ root*root) (hcomp : ¬(2*(s+i)+1).Prime) :
    (compositeMask s w (root/2)).testBit i = true := by
  let x := 2*(s+i)+1
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have hd : p ∣ x := Nat.minFac_dvd _
  have hp2 : p ≠ 2 := by
    intro e
    rw [e] at hd
    dsimp [x] at hd
    omega
  have hodd := hp.odd_of_ne_two hp2
  have hp3 := hp.two_le
  have hsqx : p*p ≤ x := by
    simpa only [p, pow_two] using Nat.minFac_sq_le_self (by omega : 0 < x) hcomp
  have hsq : p*p ≤ root*root := hsqx.trans hbound
  have hroot : p ≤ root := Nat.le_of_not_gt (fun h =>
    (Nat.mul_self_lt_mul_self h).not_ge hsq)
  exact compositeMask_dvd hi hodd (by omega) (by omega) hsqx hd

def coverWitness (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ((m+2^k+1).Prime ∨ (m+2^k-1).Prime ∨ m+2^k-1 ≤ 1)

/-- Every register is a pair of a predecessor exponent and a divisor bound.
One odd-number window covers both signs for a single exponent. -/
def survivor (s w : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => (1 <<< w) - 1
  | (e,r)::ps =>
    let S := compositeMask (s+(1 <<< e)-1) (w+1) (r/2)
    survivor s w ps &&& S &&& (S >>> 1)

lemma survivor_marks {s w i : ℕ} {ps : List (ℕ × ℕ)} (hi : i<w)
    (hbound : ∀ q ∈ ps, 2*(s+w)+2^(q.1+1)+1 ≤ q.2*q.2)
    (hn : ¬coverWitness (2*(s+i))) : (survivor s w ps).testBit i = true := by
  induction ps with
  | nil => simp [survivor, Nat.shiftLeft_eq, hi]
  | cons q ps ih =>
    obtain ⟨e,r⟩ := q
    have hr := hbound (e,r) (by simp)
    have htail := ih (fun q hq => hbound q (by simp [hq]))
    have he : 1 ≤ (2:ℕ)^e := Nat.one_le_pow _ _ (by decide)
    have hd : 2^(e+1) = (2:ℕ)^e*2 := pow_succ 2 e
    have hlow : 2*(s+2^e-1+i)+1 = 2*(s+i)+2^(e+1)-1 := by omega
    have hhigh : 2*(s+2^e-1+(1+i))+1 = 2*(s+i)+2^(e+1)+1 := by omega
    have nPlus : ¬(2*(s+i)+2^(e+1)+1).Prime := fun h =>
      hn ⟨e+1, by omega, Or.inl h⟩
    have nMinus : ¬(2*(s+i)+2^(e+1)-1).Prime := fun h =>
      hn ⟨e+1, by omega, Or.inr (Or.inl h)⟩
    have hgt : 1 < 2*(s+i)+2^(e+1)-1 := by
      by_contra! h
      exact hn ⟨e+1, by omega, Or.inr (Or.inr h)⟩
    have lowMark : (compositeMask (s+2^e-1) (w+1) (r/2)).testBit i = true := by
      apply compositeMask_sound (by omega)
      · rwa [hlow]
      · rw [hlow]
        dsimp at hr
        omega
      · rwa [hlow]
    have highMark : (compositeMask (s+2^e-1) (w+1) (r/2)).testBit (1+i) = true := by
      apply compositeMask_sound (by omega)
      · rw [hhigh]
        omega
      · rw [hhigh]
        dsimp at hr
        omega
      · rwa [hhigh]
    simp only [survivor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul,
      htail, lowMark, highMark, Bool.and_self]

def exceptionMask : List ℕ → ℕ
  | [] => 0
  | j::js => (1 <<< j) ||| exceptionMask js

lemma mem_of_exception_bit {js : List ℕ} {i : ℕ} (h : (exceptionMask js).testBit i = true) :
    i ∈ js := by
  induction js with
  | nil => simp [exceptionMask] at h
  | cons j js ih =>
    simp only [exceptionMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with ⟨a,b⟩ | h
    · exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons.mpr (Or.inr (ih h))

/-- A window certificate consists of a verified mask inclusion and explicit
prime witnesses for any positions retained in the mask. -/
lemma window {s w i : ℕ} {ps : List (ℕ × ℕ)} {js : List ℕ} (hi : i<w)
    (hbound : ∀ q ∈ ps, 2*(s+w)+2^(q.1+1)+1 ≤ q.2*q.2)
    (hverify : survivor s w ps &&& exceptionMask js = survivor s w ps)
    (hsmall : ∀ j ∈ js, coverWitness (2*(s+j))) : coverWitness (2*(s+i)) := by
  by_contra h
  have mark := survivor_marks hi hbound h
  have hbit := congrArg (fun q : ℕ => q.testBit i) hverify
  simp only [Nat.testBit_and, mark, Bool.true_and] at hbit
  exact h (hsmall i (mem_of_exception_bit hbit))

end OMA.T86SolPrime

namespace OMA.T86Bank

lemma prime_in_factors {q : ℕ} {F : List ℕ} (pr : ∀t∈F,t.Prime) (qp : q.Prime)
    (dv : q∣F.prod) : q∈F := by
  induction F with
  | nil => exact (qp.not_dvd_one dv).elim
  | cons t l ih =>
    rcases qp.dvd_mul.mp dv with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (pr t (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => pr x (by simp [hx])) h))

lemma lucas_factors {p a : ℕ} (F : List ℕ) (prod : F.prod=p-1)
    (pr : ∀q∈F, q.Prime) (one : (a:ZMod p)^(p-1)=1)
    (tests : ∀q∈F, (a:ZMod p)^((p-1)/q)≠1) : p.Prime := by
  apply lucas_primality p (a:ZMod p) one
  intro q qp h
  rw [←prod] at h
  exact tests q (prime_in_factors pr qp h)

def powModAux (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | fuel+1, e => let r := powModAux p a fuel (e/2)
    (r*r*(if e%2=1 then a else 1)) % p

private lemma mod_square_mul (x y p : ℕ) :
    ((x%p)*(x%p)*y)%p = (x*x*y)%p := by
  rw [Nat.mul_mod ((x%p)*(x%p)) y, ← Nat.mul_mod x x, ← Nat.mul_mod]

lemma powModAux_eq (p a fuel e : ℕ) (h : e < 2^fuel) :
    powModAux p a fuel e = a^e%p := by
  induction fuel generalizing e with
  | zero =>
    obtain rfl : e = 0 := by simpa using h
    simp [powModAux]
  | succ f ih =>
    have hlt : e/2 < 2^f := by
      rw [pow_succ] at h
      omega
    rw [powModAux, ih _ hlt, mod_square_mul]
    have he : a^e = a^(e/2)*a^(e/2)*a^(e%2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [he]
    have hbit : e%2=0 ∨ e%2=1 := by omega
    rcases hbit with hbit|hbit <;> simp [hbit]

lemma lucas_fast {p a : ℕ} (fuel : ℕ) (F : List ℕ) (hp : 1 < p) (limit : p < 2^fuel)
    (prod : F.prod = p-1) (pr : ∀ q ∈ F, q.Prime)
    (one : powModAux p a fuel (p-1) = 1)
    (tests : (F.dedup).all (fun q => powModAux p a fuel ((p-1)/q) != 1) = true) :
    p.Prime := by
  have hlimit : p-1 < 2^fuel := (Nat.sub_le _ _).trans_lt limit
  rw [powModAux_eq p a fuel _ hlimit] at one
  refine lucas_factors (a:=a) F prod pr ?_ ?_
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod _ p, one, Nat.cast_one]
  · intro q h he
    have ht := List.all_eq_true.mp tests q (List.mem_dedup.mpr h)
    have hl : (p-1)/q < 2^fuel := (Nat.div_le_self _ _).trans_lt hlimit
    rw [powModAux_eq p a fuel _ hl] at ht
    have hv := congrArg ZMod.val he
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hp] at hv
    simp [hv] at ht

private lemma prime_2 : Nat.Prime 2 := by decide +kernel
private lemma prime_3 : Nat.Prime 3 := by decide +kernel
private lemma prime_5 : Nat.Prime 5 := by decide +kernel
private lemma prime_7 : Nat.Prime 7 := by decide +kernel
private lemma prime_11 : Nat.Prime 11 := by decide +kernel
private lemma prime_13 : Nat.Prime 13 := by decide +kernel
private lemma prime_17 : Nat.Prime 17 := by decide +kernel
private lemma prime_19 : Nat.Prime 19 := by decide +kernel
private lemma prime_23 : Nat.Prime 23 := by decide +kernel
private lemma prime_29 : Nat.Prime 29 := by decide +kernel
private lemma prime_31 : Nat.Prime 31 := by decide +kernel
private lemma prime_37 : Nat.Prime 37 := by decide +kernel
private lemma prime_41 : Nat.Prime 41 := by decide +kernel
private lemma prime_43 : Nat.Prime 43 := by decide +kernel
private lemma prime_47 : Nat.Prime 47 := by decide +kernel
private lemma prime_53 : Nat.Prime 53 := by decide +kernel
private lemma prime_59 : Nat.Prime 59 := by decide +kernel
private lemma prime_61 : Nat.Prime 61 := by decide +kernel
private lemma prime_67 : Nat.Prime 67 := by decide +kernel
private lemma prime_71 : Nat.Prime 71 := by decide +kernel
private lemma prime_73 : Nat.Prime 73 := by decide +kernel
private lemma prime_79 : Nat.Prime 79 := by decide +kernel
private lemma prime_83 : Nat.Prime 83 := by decide +kernel
private lemma prime_89 : Nat.Prime 89 := by decide +kernel
private lemma prime_97 : Nat.Prime 97 := by decide +kernel
private lemma prime_101 : Nat.Prime 101 := by decide +kernel
private lemma prime_103 : Nat.Prime 103 := by decide +kernel
private lemma prime_107 : Nat.Prime 107 := by decide +kernel
private lemma prime_109 : Nat.Prime 109 := by decide +kernel
private lemma prime_113 : Nat.Prime 113 := by decide +kernel
private lemma prime_127 : Nat.Prime 127 := by decide +kernel
private lemma prime_131 : Nat.Prime 131 := by decide +kernel
private lemma prime_137 : Nat.Prime 137 := by decide +kernel
private lemma prime_139 : Nat.Prime 139 := by decide +kernel
private lemma prime_149 : Nat.Prime 149 := by decide +kernel
private lemma prime_151 : Nat.Prime 151 := by decide +kernel
private lemma prime_157 : Nat.Prime 157 := by decide +kernel
private lemma prime_163 : Nat.Prime 163 := by decide +kernel
private lemma prime_167 : Nat.Prime 167 := by decide +kernel
private lemma prime_173 : Nat.Prime 173 := by decide +kernel
private lemma prime_179 : Nat.Prime 179 := by decide +kernel
private lemma prime_181 : Nat.Prime 181 := by decide +kernel
private lemma prime_191 : Nat.Prime 191 := by decide +kernel
private lemma prime_193 : Nat.Prime 193 := by decide +kernel
private lemma prime_197 : Nat.Prime 197 := by decide +kernel
private lemma prime_211 : Nat.Prime 211 := by
  apply lucas_fast (a:=2) 8 [2, 3, 5, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_223 : Nat.Prime 223 := by
  apply lucas_fast (a:=3) 8 [2, 3, 37] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_37]
  · decide +kernel
  · decide +kernel
private lemma prime_227 : Nat.Prime 227 := by
  apply lucas_fast (a:=2) 8 [2, 113] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_113]
  · decide +kernel
  · decide +kernel
private lemma prime_229 : Nat.Prime 229 := by
  apply lucas_fast (a:=6) 8 [2, 2, 3, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_233 : Nat.Prime 233 := by
  apply lucas_fast (a:=3) 8 [2, 2, 2, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_239 : Nat.Prime 239 := by
  apply lucas_fast (a:=7) 8 [2, 7, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_241 : Nat.Prime 241 := by
  apply lucas_fast (a:=7) 8 [2, 2, 2, 2, 3, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_251 : Nat.Prime 251 := by
  apply lucas_fast (a:=6) 8 [2, 5, 5, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_257 : Nat.Prime 257 := by
  apply lucas_fast (a:=3) 9 [2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide) (by decide)
  · simp [prime_2]
  · decide +kernel
  · decide +kernel
private lemma prime_263 : Nat.Prime 263 := by
  apply lucas_fast (a:=5) 9 [2, 131] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_131]
  · decide +kernel
  · decide +kernel
private lemma prime_269 : Nat.Prime 269 := by
  apply lucas_fast (a:=2) 9 [2, 2, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_271 : Nat.Prime 271 := by
  apply lucas_fast (a:=6) 9 [2, 3, 3, 3, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_277 : Nat.Prime 277 := by
  apply lucas_fast (a:=5) 9 [2, 2, 3, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_281 : Nat.Prime 281 := by
  apply lucas_fast (a:=3) 9 [2, 2, 2, 5, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_283 : Nat.Prime 283 := by
  apply lucas_fast (a:=3) 9 [2, 3, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_293 : Nat.Prime 293 := by
  apply lucas_fast (a:=2) 9 [2, 2, 73] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_73]
  · decide +kernel
  · decide +kernel
private lemma prime_307 : Nat.Prime 307 := by
  apply lucas_fast (a:=5) 9 [2, 3, 3, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_311 : Nat.Prime 311 := by
  apply lucas_fast (a:=17) 9 [2, 5, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_313 : Nat.Prime 313 := by
  apply lucas_fast (a:=10) 9 [2, 2, 2, 3, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_317 : Nat.Prime 317 := by
  apply lucas_fast (a:=2) 9 [2, 2, 79] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_79]
  · decide +kernel
  · decide +kernel
private lemma prime_331 : Nat.Prime 331 := by
  apply lucas_fast (a:=3) 9 [2, 3, 5, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_353 : Nat.Prime 353 := by
  apply lucas_fast (a:=3) 9 [2, 2, 2, 2, 2, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_359 : Nat.Prime 359 := by
  apply lucas_fast (a:=7) 9 [2, 179] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_179]
  · decide +kernel
  · decide +kernel
private lemma prime_373 : Nat.Prime 373 := by
  apply lucas_fast (a:=2) 9 [2, 2, 3, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_379 : Nat.Prime 379 := by
  apply lucas_fast (a:=2) 9 [2, 3, 3, 3, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_383 : Nat.Prime 383 := by
  apply lucas_fast (a:=5) 9 [2, 191] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_191]
  · decide +kernel
  · decide +kernel
private lemma prime_389 : Nat.Prime 389 := by
  apply lucas_fast (a:=2) 9 [2, 2, 97] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_97]
  · decide +kernel
  · decide +kernel
private lemma prime_397 : Nat.Prime 397 := by
  apply lucas_fast (a:=5) 9 [2, 2, 3, 3, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_401 : Nat.Prime 401 := by
  apply lucas_fast (a:=3) 9 [2, 2, 2, 2, 5, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_409 : Nat.Prime 409 := by
  apply lucas_fast (a:=21) 9 [2, 2, 2, 3, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_419 : Nat.Prime 419 := by
  apply lucas_fast (a:=2) 9 [2, 11, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_421 : Nat.Prime 421 := by
  apply lucas_fast (a:=2) 9 [2, 2, 3, 5, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_431 : Nat.Prime 431 := by
  apply lucas_fast (a:=7) 9 [2, 5, 43] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_43]
  · decide +kernel
  · decide +kernel
private lemma prime_433 : Nat.Prime 433 := by
  apply lucas_fast (a:=5) 9 [2, 2, 2, 2, 3, 3, 3] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3]
  · decide +kernel
  · decide +kernel
private lemma prime_439 : Nat.Prime 439 := by
  apply lucas_fast (a:=15) 9 [2, 3, 73] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_73]
  · decide +kernel
  · decide +kernel
private lemma prime_443 : Nat.Prime 443 := by
  apply lucas_fast (a:=2) 9 [2, 13, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_449 : Nat.Prime 449 := by
  apply lucas_fast (a:=3) 9 [2, 2, 2, 2, 2, 2, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_461 : Nat.Prime 461 := by
  apply lucas_fast (a:=2) 9 [2, 2, 5, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_463 : Nat.Prime 463 := by
  apply lucas_fast (a:=3) 9 [2, 3, 7, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_479 : Nat.Prime 479 := by
  apply lucas_fast (a:=13) 9 [2, 239] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_239]
  · decide +kernel
  · decide +kernel
private lemma prime_487 : Nat.Prime 487 := by
  apply lucas_fast (a:=3) 9 [2, 3, 3, 3, 3, 3] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3]
  · decide +kernel
  · decide +kernel
private lemma prime_499 : Nat.Prime 499 := by
  apply lucas_fast (a:=7) 9 [2, 3, 83] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_83]
  · decide +kernel
  · decide +kernel
private lemma prime_503 : Nat.Prime 503 := by
  apply lucas_fast (a:=5) 9 [2, 251] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_251]
  · decide +kernel
  · decide +kernel
private lemma prime_509 : Nat.Prime 509 := by
  apply lucas_fast (a:=2) 9 [2, 2, 127] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_127]
  · decide +kernel
  · decide +kernel
private lemma prime_523 : Nat.Prime 523 := by
  apply lucas_fast (a:=2) 10 [2, 3, 3, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_557 : Nat.Prime 557 := by
  apply lucas_fast (a:=2) 10 [2, 2, 139] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_139]
  · decide +kernel
  · decide +kernel
private lemma prime_569 : Nat.Prime 569 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 71] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_71]
  · decide +kernel
  · decide +kernel
private lemma prime_571 : Nat.Prime 571 := by
  apply lucas_fast (a:=3) 10 [2, 3, 5, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_577 : Nat.Prime 577 := by
  apply lucas_fast (a:=5) 10 [2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3]
  · decide +kernel
  · decide +kernel
private lemma prime_587 : Nat.Prime 587 := by
  apply lucas_fast (a:=2) 10 [2, 293] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_293]
  · decide +kernel
  · decide +kernel
private lemma prime_593 : Nat.Prime 593 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 2, 37] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37]
  · decide +kernel
  · decide +kernel
private lemma prime_599 : Nat.Prime 599 := by
  apply lucas_fast (a:=7) 10 [2, 13, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_601 : Nat.Prime 601 := by
  apply lucas_fast (a:=7) 10 [2, 2, 2, 3, 5, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_607 : Nat.Prime 607 := by
  apply lucas_fast (a:=3) 10 [2, 3, 101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_101]
  · decide +kernel
  · decide +kernel
private lemma prime_613 : Nat.Prime 613 := by
  apply lucas_fast (a:=2) 10 [2, 2, 3, 3, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_619 : Nat.Prime 619 := by
  apply lucas_fast (a:=2) 10 [2, 3, 103] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_103]
  · decide +kernel
  · decide +kernel
private lemma prime_641 : Nat.Prime 641 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_643 : Nat.Prime 643 := by
  apply lucas_fast (a:=11) 10 [2, 3, 107] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_107]
  · decide +kernel
  · decide +kernel
private lemma prime_659 : Nat.Prime 659 := by
  apply lucas_fast (a:=2) 10 [2, 7, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_661 : Nat.Prime 661 := by
  apply lucas_fast (a:=2) 10 [2, 2, 3, 5, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_673 : Nat.Prime 673 := by
  apply lucas_fast (a:=5) 10 [2, 2, 2, 2, 2, 3, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_677 : Nat.Prime 677 := by
  apply lucas_fast (a:=2) 10 [2, 2, 13, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_683 : Nat.Prime 683 := by
  apply lucas_fast (a:=5) 10 [2, 11, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_709 : Nat.Prime 709 := by
  apply lucas_fast (a:=2) 10 [2, 2, 3, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_719 : Nat.Prime 719 := by
  apply lucas_fast (a:=11) 10 [2, 359] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_359]
  · decide +kernel
  · decide +kernel
private lemma prime_727 : Nat.Prime 727 := by
  apply lucas_fast (a:=5) 10 [2, 3, 11, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_739 : Nat.Prime 739 := by
  apply lucas_fast (a:=3) 10 [2, 3, 3, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_743 : Nat.Prime 743 := by
  apply lucas_fast (a:=5) 10 [2, 7, 53] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_53]
  · decide +kernel
  · decide +kernel
private lemma prime_751 : Nat.Prime 751 := by
  apply lucas_fast (a:=3) 10 [2, 3, 5, 5, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_769 : Nat.Prime 769 := by
  apply lucas_fast (a:=11) 10 [2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3]
  · decide +kernel
  · decide +kernel
private lemma prime_809 : Nat.Prime 809 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_101]
  · decide +kernel
  · decide +kernel
private lemma prime_811 : Nat.Prime 811 := by
  apply lucas_fast (a:=3) 10 [2, 3, 3, 3, 3, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_821 : Nat.Prime 821 := by
  apply lucas_fast (a:=2) 10 [2, 2, 5, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_839 : Nat.Prime 839 := by
  apply lucas_fast (a:=11) 10 [2, 419] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_419]
  · decide +kernel
  · decide +kernel
private lemma prime_853 : Nat.Prime 853 := by
  apply lucas_fast (a:=2) 10 [2, 2, 3, 71] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_71]
  · decide +kernel
  · decide +kernel
private lemma prime_857 : Nat.Prime 857 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 107] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_107]
  · decide +kernel
  · decide +kernel
private lemma prime_859 : Nat.Prime 859 := by
  apply lucas_fast (a:=2) 10 [2, 3, 11, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_863 : Nat.Prime 863 := by
  apply lucas_fast (a:=5) 10 [2, 431] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_431]
  · decide +kernel
  · decide +kernel
private lemma prime_877 : Nat.Prime 877 := by
  apply lucas_fast (a:=2) 10 [2, 2, 3, 73] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_73]
  · decide +kernel
  · decide +kernel
private lemma prime_881 : Nat.Prime 881 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 2, 5, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_883 : Nat.Prime 883 := by
  apply lucas_fast (a:=2) 10 [2, 3, 3, 7, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_887 : Nat.Prime 887 := by
  apply lucas_fast (a:=5) 10 [2, 443] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_443]
  · decide +kernel
  · decide +kernel
private lemma prime_911 : Nat.Prime 911 := by
  apply lucas_fast (a:=17) 10 [2, 5, 7, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_919 : Nat.Prime 919 := by
  apply lucas_fast (a:=7) 10 [2, 3, 3, 3, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_929 : Nat.Prime 929 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 2, 2, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_941 : Nat.Prime 941 := by
  apply lucas_fast (a:=2) 10 [2, 2, 5, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_947 : Nat.Prime 947 := by
  apply lucas_fast (a:=2) 10 [2, 11, 43] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_43]
  · decide +kernel
  · decide +kernel
private lemma prime_953 : Nat.Prime 953 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 7, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_967 : Nat.Prime 967 := by
  apply lucas_fast (a:=5) 10 [2, 3, 7, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_977 : Nat.Prime 977 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 2, 61] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_61]
  · decide +kernel
  · decide +kernel
private lemma prime_991 : Nat.Prime 991 := by
  apply lucas_fast (a:=6) 10 [2, 3, 3, 5, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_1013 : Nat.Prime 1013 := by
  apply lucas_fast (a:=3) 10 [2, 2, 11, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_1019 : Nat.Prime 1019 := by
  apply lucas_fast (a:=2) 10 [2, 509] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_509]
  · decide +kernel
  · decide +kernel
private lemma prime_1021 : Nat.Prime 1021 := by
  apply lucas_fast (a:=10) 10 [2, 2, 3, 5, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_1039 : Nat.Prime 1039 := by
  apply lucas_fast (a:=3) 11 [2, 3, 173] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_173]
  · decide +kernel
  · decide +kernel
private lemma prime_1061 : Nat.Prime 1061 := by
  apply lucas_fast (a:=2) 11 [2, 2, 5, 53] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_53]
  · decide +kernel
  · decide +kernel
private lemma prime_1063 : Nat.Prime 1063 := by
  apply lucas_fast (a:=3) 11 [2, 3, 3, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_1093 : Nat.Prime 1093 := by
  apply lucas_fast (a:=5) 11 [2, 2, 3, 7, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_1097 : Nat.Prime 1097 := by
  apply lucas_fast (a:=3) 11 [2, 2, 2, 137] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_137]
  · decide +kernel
  · decide +kernel
private lemma prime_1103 : Nat.Prime 1103 := by
  apply lucas_fast (a:=5) 11 [2, 19, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_1109 : Nat.Prime 1109 := by
  apply lucas_fast (a:=2) 11 [2, 2, 277] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_277]
  · decide +kernel
  · decide +kernel
private lemma prime_1117 : Nat.Prime 1117 := by
  apply lucas_fast (a:=2) 11 [2, 2, 3, 3, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_1123 : Nat.Prime 1123 := by
  apply lucas_fast (a:=2) 11 [2, 3, 11, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_1171 : Nat.Prime 1171 := by
  apply lucas_fast (a:=2) 11 [2, 3, 3, 5, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_1187 : Nat.Prime 1187 := by
  apply lucas_fast (a:=2) 11 [2, 593] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_593]
  · decide +kernel
  · decide +kernel
private lemma prime_1193 : Nat.Prime 1193 := by
  apply lucas_fast (a:=3) 11 [2, 2, 2, 149] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_149]
  · decide +kernel
  · decide +kernel
private lemma prime_1229 : Nat.Prime 1229 := by
  apply lucas_fast (a:=2) 11 [2, 2, 307] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_307]
  · decide +kernel
  · decide +kernel
private lemma prime_1283 : Nat.Prime 1283 := by
  apply lucas_fast (a:=2) 11 [2, 641] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_641]
  · decide +kernel
  · decide +kernel
private lemma prime_1301 : Nat.Prime 1301 := by
  apply lucas_fast (a:=2) 11 [2, 2, 5, 5, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_1319 : Nat.Prime 1319 := by
  apply lucas_fast (a:=13) 11 [2, 659] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_659]
  · decide +kernel
  · decide +kernel
private lemma prime_1367 : Nat.Prime 1367 := by
  apply lucas_fast (a:=5) 11 [2, 683] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_683]
  · decide +kernel
  · decide +kernel
private lemma prime_1373 : Nat.Prime 1373 := by
  apply lucas_fast (a:=2) 11 [2, 2, 7, 7, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_1381 : Nat.Prime 1381 := by
  apply lucas_fast (a:=2) 11 [2, 2, 3, 5, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_1409 : Nat.Prime 1409 := by
  apply lucas_fast (a:=3) 11 [2, 2, 2, 2, 2, 2, 2, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_1429 : Nat.Prime 1429 := by
  apply lucas_fast (a:=6) 11 [2, 2, 3, 7, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_1433 : Nat.Prime 1433 := by
  apply lucas_fast (a:=3) 11 [2, 2, 2, 179] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_179]
  · decide +kernel
  · decide +kernel
private lemma prime_1451 : Nat.Prime 1451 := by
  apply lucas_fast (a:=2) 11 [2, 5, 5, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_1453 : Nat.Prime 1453 := by
  apply lucas_fast (a:=2) 11 [2, 2, 3, 11, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_1459 : Nat.Prime 1459 := by
  apply lucas_fast (a:=3) 11 [2, 3, 3, 3, 3, 3, 3] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3]
  · decide +kernel
  · decide +kernel
private lemma prime_1471 : Nat.Prime 1471 := by
  apply lucas_fast (a:=6) 11 [2, 3, 5, 7, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_1487 : Nat.Prime 1487 := by
  apply lucas_fast (a:=5) 11 [2, 743] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_743]
  · decide +kernel
  · decide +kernel
private lemma prime_1511 : Nat.Prime 1511 := by
  apply lucas_fast (a:=11) 11 [2, 5, 151] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_151]
  · decide +kernel
  · decide +kernel
private lemma prime_1543 : Nat.Prime 1543 := by
  apply lucas_fast (a:=5) 11 [2, 3, 257] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_257]
  · decide +kernel
  · decide +kernel
private lemma prime_1559 : Nat.Prime 1559 := by
  apply lucas_fast (a:=19) 11 [2, 19, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_1567 : Nat.Prime 1567 := by
  apply lucas_fast (a:=3) 11 [2, 3, 3, 3, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_1571 : Nat.Prime 1571 := by
  apply lucas_fast (a:=2) 11 [2, 5, 157] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_157]
  · decide +kernel
  · decide +kernel
private lemma prime_1579 : Nat.Prime 1579 := by
  apply lucas_fast (a:=3) 11 [2, 3, 263] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_263]
  · decide +kernel
  · decide +kernel
private lemma prime_1601 : Nat.Prime 1601 := by
  apply lucas_fast (a:=3) 11 [2, 2, 2, 2, 2, 2, 5, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_1607 : Nat.Prime 1607 := by
  apply lucas_fast (a:=5) 11 [2, 11, 73] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_73]
  · decide +kernel
  · decide +kernel
private lemma prime_1609 : Nat.Prime 1609 := by
  apply lucas_fast (a:=7) 11 [2, 2, 2, 3, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_1637 : Nat.Prime 1637 := by
  apply lucas_fast (a:=2) 11 [2, 2, 409] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_409]
  · decide +kernel
  · decide +kernel
private lemma prime_1667 : Nat.Prime 1667 := by
  apply lucas_fast (a:=2) 11 [2, 7, 7, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_1669 : Nat.Prime 1669 := by
  apply lucas_fast (a:=2) 11 [2, 2, 3, 139] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_139]
  · decide +kernel
  · decide +kernel
private lemma prime_1741 : Nat.Prime 1741 := by
  apply lucas_fast (a:=2) 11 [2, 2, 3, 5, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_1753 : Nat.Prime 1753 := by
  apply lucas_fast (a:=7) 11 [2, 2, 2, 3, 73] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_73]
  · decide +kernel
  · decide +kernel
private lemma prime_1783 : Nat.Prime 1783 := by
  apply lucas_fast (a:=10) 11 [2, 3, 3, 3, 3, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_1789 : Nat.Prime 1789 := by
  apply lucas_fast (a:=6) 11 [2, 2, 3, 149] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_149]
  · decide +kernel
  · decide +kernel
private lemma prime_1801 : Nat.Prime 1801 := by
  apply lucas_fast (a:=11) 11 [2, 2, 2, 3, 3, 5, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_1867 : Nat.Prime 1867 := by
  apply lucas_fast (a:=2) 11 [2, 3, 311] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_311]
  · decide +kernel
  · decide +kernel
private lemma prime_1877 : Nat.Prime 1877 := by
  apply lucas_fast (a:=2) 11 [2, 2, 7, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_1901 : Nat.Prime 1901 := by
  apply lucas_fast (a:=2) 11 [2, 2, 5, 5, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_1913 : Nat.Prime 1913 := by
  apply lucas_fast (a:=3) 11 [2, 2, 2, 239] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_239]
  · decide +kernel
  · decide +kernel
private lemma prime_1931 : Nat.Prime 1931 := by
  apply lucas_fast (a:=2) 11 [2, 5, 193] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_193]
  · decide +kernel
  · decide +kernel
private lemma prime_1949 : Nat.Prime 1949 := by
  apply lucas_fast (a:=2) 11 [2, 2, 487] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_487]
  · decide +kernel
  · decide +kernel
private lemma prime_1973 : Nat.Prime 1973 := by
  apply lucas_fast (a:=2) 11 [2, 2, 17, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_2039 : Nat.Prime 2039 := by
  apply lucas_fast (a:=7) 11 [2, 1019] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1019]
  · decide +kernel
  · decide +kernel
private lemma prime_2069 : Nat.Prime 2069 := by
  apply lucas_fast (a:=2) 12 [2, 2, 11, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_2081 : Nat.Prime 2081 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 2, 2, 5, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_2113 : Nat.Prime 2113 := by
  apply lucas_fast (a:=5) 12 [2, 2, 2, 2, 2, 2, 3, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_2129 : Nat.Prime 2129 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 2, 7, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_2131 : Nat.Prime 2131 := by
  apply lucas_fast (a:=2) 12 [2, 3, 5, 71] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_71]
  · decide +kernel
  · decide +kernel
private lemma prime_2137 : Nat.Prime 2137 := by
  apply lucas_fast (a:=10) 12 [2, 2, 2, 3, 89] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_89]
  · decide +kernel
  · decide +kernel
private lemma prime_2143 : Nat.Prime 2143 := by
  apply lucas_fast (a:=3) 12 [2, 3, 3, 7, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_2161 : Nat.Prime 2161 := by
  apply lucas_fast (a:=23) 12 [2, 2, 2, 2, 3, 3, 3, 5] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5]
  · decide +kernel
  · decide +kernel
private lemma prime_2207 : Nat.Prime 2207 := by
  apply lucas_fast (a:=5) 12 [2, 1103] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1103]
  · decide +kernel
  · decide +kernel
private lemma prime_2239 : Nat.Prime 2239 := by
  apply lucas_fast (a:=3) 12 [2, 3, 373] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_373]
  · decide +kernel
  · decide +kernel
private lemma prime_2273 : Nat.Prime 2273 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 2, 2, 71] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_71]
  · decide +kernel
  · decide +kernel
private lemma prime_2281 : Nat.Prime 2281 := by
  apply lucas_fast (a:=7) 12 [2, 2, 2, 3, 5, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_2351 : Nat.Prime 2351 := by
  apply lucas_fast (a:=13) 12 [2, 5, 5, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_2357 : Nat.Prime 2357 := by
  apply lucas_fast (a:=2) 12 [2, 2, 19, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_2437 : Nat.Prime 2437 := by
  apply lucas_fast (a:=2) 12 [2, 2, 3, 7, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_2459 : Nat.Prime 2459 := by
  apply lucas_fast (a:=2) 12 [2, 1229] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1229]
  · decide +kernel
  · decide +kernel
private lemma prime_2473 : Nat.Prime 2473 := by
  apply lucas_fast (a:=5) 12 [2, 2, 2, 3, 103] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_103]
  · decide +kernel
  · decide +kernel
private lemma prime_2539 : Nat.Prime 2539 := by
  apply lucas_fast (a:=2) 12 [2, 3, 3, 3, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_2543 : Nat.Prime 2543 := by
  apply lucas_fast (a:=5) 12 [2, 31, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_31, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_2557 : Nat.Prime 2557 := by
  apply lucas_fast (a:=2) 12 [2, 2, 3, 3, 71] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_71]
  · decide +kernel
  · decide +kernel
private lemma prime_2617 : Nat.Prime 2617 := by
  apply lucas_fast (a:=5) 12 [2, 2, 2, 3, 109] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_109]
  · decide +kernel
  · decide +kernel
private lemma prime_2621 : Nat.Prime 2621 := by
  apply lucas_fast (a:=2) 12 [2, 2, 5, 131] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_131]
  · decide +kernel
  · decide +kernel
private lemma prime_2647 : Nat.Prime 2647 := by
  apply lucas_fast (a:=3) 12 [2, 3, 3, 3, 7, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_2693 : Nat.Prime 2693 := by
  apply lucas_fast (a:=2) 12 [2, 2, 673] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_673]
  · decide +kernel
  · decide +kernel
private lemma prime_2699 : Nat.Prime 2699 := by
  apply lucas_fast (a:=2) 12 [2, 19, 71] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_71]
  · decide +kernel
  · decide +kernel
private lemma prime_2729 : Nat.Prime 2729 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 11, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_2741 : Nat.Prime 2741 := by
  apply lucas_fast (a:=2) 12 [2, 2, 5, 137] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_137]
  · decide +kernel
  · decide +kernel
private lemma prime_2789 : Nat.Prime 2789 := by
  apply lucas_fast (a:=2) 12 [2, 2, 17, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_2801 : Nat.Prime 2801 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 2, 5, 5, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_2833 : Nat.Prime 2833 := by
  apply lucas_fast (a:=5) 12 [2, 2, 2, 2, 3, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_2903 : Nat.Prime 2903 := by
  apply lucas_fast (a:=5) 12 [2, 1451] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1451]
  · decide +kernel
  · decide +kernel
private lemma prime_2939 : Nat.Prime 2939 := by
  apply lucas_fast (a:=2) 12 [2, 13, 113] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_113]
  · decide +kernel
  · decide +kernel
private lemma prime_2969 : Nat.Prime 2969 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 7, 53] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_53]
  · decide +kernel
  · decide +kernel
private lemma prime_3023 : Nat.Prime 3023 := by
  apply lucas_fast (a:=5) 12 [2, 1511] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1511]
  · decide +kernel
  · decide +kernel
private lemma prime_3049 : Nat.Prime 3049 := by
  apply lucas_fast (a:=11) 12 [2, 2, 2, 3, 127] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_127]
  · decide +kernel
  · decide +kernel
private lemma prime_3203 : Nat.Prime 3203 := by
  apply lucas_fast (a:=2) 12 [2, 1601] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1601]
  · decide +kernel
  · decide +kernel
private lemma prime_3217 : Nat.Prime 3217 := by
  apply lucas_fast (a:=5) 12 [2, 2, 2, 2, 3, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_3221 : Nat.Prime 3221 := by
  apply lucas_fast (a:=10) 12 [2, 2, 5, 7, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_3229 : Nat.Prime 3229 := by
  apply lucas_fast (a:=6) 12 [2, 2, 3, 269] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_269]
  · decide +kernel
  · decide +kernel
private lemma prime_3343 : Nat.Prime 3343 := by
  apply lucas_fast (a:=5) 12 [2, 3, 557] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_557]
  · decide +kernel
  · decide +kernel
private lemma prime_3347 : Nat.Prime 3347 := by
  apply lucas_fast (a:=2) 12 [2, 7, 239] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_239]
  · decide +kernel
  · decide +kernel
private lemma prime_3373 : Nat.Prime 3373 := by
  apply lucas_fast (a:=5) 12 [2, 2, 3, 281] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_281]
  · decide +kernel
  · decide +kernel
private lemma prime_3391 : Nat.Prime 3391 := by
  apply lucas_fast (a:=3) 12 [2, 3, 5, 113] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_113]
  · decide +kernel
  · decide +kernel
private lemma prime_3407 : Nat.Prime 3407 := by
  apply lucas_fast (a:=5) 12 [2, 13, 131] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_131]
  · decide +kernel
  · decide +kernel
private lemma prime_3457 : Nat.Prime 3457 := by
  apply lucas_fast (a:=7) 12 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3]
  · decide +kernel
  · decide +kernel
private lemma prime_3517 : Nat.Prime 3517 := by
  apply lucas_fast (a:=2) 12 [2, 2, 3, 293] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_293]
  · decide +kernel
  · decide +kernel
private lemma prime_3527 : Nat.Prime 3527 := by
  apply lucas_fast (a:=5) 12 [2, 41, 43] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_41, prime_43]
  · decide +kernel
  · decide +kernel
private lemma prime_3539 : Nat.Prime 3539 := by
  apply lucas_fast (a:=2) 12 [2, 29, 61] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_29, prime_61]
  · decide +kernel
  · decide +kernel
private lemma prime_3557 : Nat.Prime 3557 := by
  apply lucas_fast (a:=2) 12 [2, 2, 7, 127] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_127]
  · decide +kernel
  · decide +kernel
private lemma prime_3581 : Nat.Prime 3581 := by
  apply lucas_fast (a:=2) 12 [2, 2, 5, 179] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_179]
  · decide +kernel
  · decide +kernel
private lemma prime_3677 : Nat.Prime 3677 := by
  apply lucas_fast (a:=2) 12 [2, 2, 919] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_919]
  · decide +kernel
  · decide +kernel
private lemma prime_3691 : Nat.Prime 3691 := by
  apply lucas_fast (a:=2) 12 [2, 3, 3, 5, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_3833 : Nat.Prime 3833 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 479] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_479]
  · decide +kernel
  · decide +kernel
private lemma prime_3877 : Nat.Prime 3877 := by
  apply lucas_fast (a:=2) 12 [2, 2, 3, 17, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_3889 : Nat.Prime 3889 := by
  apply lucas_fast (a:=11) 12 [2, 2, 2, 2, 3, 3, 3, 3, 3] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3]
  · decide +kernel
  · decide +kernel
private lemma prime_3911 : Nat.Prime 3911 := by
  apply lucas_fast (a:=13) 12 [2, 5, 17, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_17, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_3917 : Nat.Prime 3917 := by
  apply lucas_fast (a:=2) 12 [2, 2, 11, 89] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_89]
  · decide +kernel
  · decide +kernel
private lemma prime_3947 : Nat.Prime 3947 := by
  apply lucas_fast (a:=2) 12 [2, 1973] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1973]
  · decide +kernel
  · decide +kernel
private lemma prime_3967 : Nat.Prime 3967 := by
  apply lucas_fast (a:=6) 12 [2, 3, 661] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_661]
  · decide +kernel
  · decide +kernel
private lemma prime_4073 : Nat.Prime 4073 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 509] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_509]
  · decide +kernel
  · decide +kernel
private lemma prime_4243 : Nat.Prime 4243 := by
  apply lucas_fast (a:=2) 13 [2, 3, 7, 101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_101]
  · decide +kernel
  · decide +kernel
private lemma prime_4337 : Nat.Prime 4337 := by
  apply lucas_fast (a:=3) 13 [2, 2, 2, 2, 271] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_271]
  · decide +kernel
  · decide +kernel
private lemma prime_4339 : Nat.Prime 4339 := by
  apply lucas_fast (a:=10) 13 [2, 3, 3, 241] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_241]
  · decide +kernel
  · decide +kernel
private lemma prime_4357 : Nat.Prime 4357 := by
  apply lucas_fast (a:=2) 13 [2, 2, 3, 3, 11, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_4463 : Nat.Prime 4463 := by
  apply lucas_fast (a:=5) 13 [2, 23, 97] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_23, prime_97]
  · decide +kernel
  · decide +kernel
private lemma prime_4603 : Nat.Prime 4603 := by
  apply lucas_fast (a:=2) 13 [2, 3, 13, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_4643 : Nat.Prime 4643 := by
  apply lucas_fast (a:=5) 13 [2, 11, 211] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_211]
  · decide +kernel
  · decide +kernel
private lemma prime_4649 : Nat.Prime 4649 := by
  apply lucas_fast (a:=3) 13 [2, 2, 2, 7, 83] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_83]
  · decide +kernel
  · decide +kernel
private lemma prime_4703 : Nat.Prime 4703 := by
  apply lucas_fast (a:=5) 13 [2, 2351] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_2351]
  · decide +kernel
  · decide +kernel
private lemma prime_4793 : Nat.Prime 4793 := by
  apply lucas_fast (a:=3) 13 [2, 2, 2, 599] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_599]
  · decide +kernel
  · decide +kernel
private lemma prime_4919 : Nat.Prime 4919 := by
  apply lucas_fast (a:=13) 13 [2, 2459] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_2459]
  · decide +kernel
  · decide +kernel
private lemma prime_4933 : Nat.Prime 4933 := by
  apply lucas_fast (a:=2) 13 [2, 2, 3, 3, 137] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_137]
  · decide +kernel
  · decide +kernel
private lemma prime_4987 : Nat.Prime 4987 := by
  apply lucas_fast (a:=2) 13 [2, 3, 3, 277] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_277]
  · decide +kernel
  · decide +kernel
private lemma prime_5077 : Nat.Prime 5077 := by
  apply lucas_fast (a:=2) 13 [2, 2, 3, 3, 3, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_5171 : Nat.Prime 5171 := by
  apply lucas_fast (a:=2) 13 [2, 5, 11, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_5261 : Nat.Prime 5261 := by
  apply lucas_fast (a:=2) 13 [2, 2, 5, 263] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_263]
  · decide +kernel
  · decide +kernel
private lemma prime_5303 : Nat.Prime 5303 := by
  apply lucas_fast (a:=5) 13 [2, 11, 241] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_241]
  · decide +kernel
  · decide +kernel
private lemma prime_5399 : Nat.Prime 5399 := by
  apply lucas_fast (a:=7) 13 [2, 2699] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_2699]
  · decide +kernel
  · decide +kernel
private lemma prime_5449 : Nat.Prime 5449 := by
  apply lucas_fast (a:=7) 13 [2, 2, 2, 3, 227] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_227]
  · decide +kernel
  · decide +kernel
private lemma prime_5477 : Nat.Prime 5477 := by
  apply lucas_fast (a:=2) 13 [2, 2, 37, 37] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37]
  · decide +kernel
  · decide +kernel
private lemma prime_5531 : Nat.Prime 5531 := by
  apply lucas_fast (a:=10) 13 [2, 5, 7, 79] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_79]
  · decide +kernel
  · decide +kernel
private lemma prime_5659 : Nat.Prime 5659 := by
  apply lucas_fast (a:=2) 13 [2, 3, 23, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_5711 : Nat.Prime 5711 := by
  apply lucas_fast (a:=19) 13 [2, 5, 571] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_571]
  · decide +kernel
  · decide +kernel
private lemma prime_5807 : Nat.Prime 5807 := by
  apply lucas_fast (a:=5) 13 [2, 2903] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_2903]
  · decide +kernel
  · decide +kernel
private lemma prime_5861 : Nat.Prime 5861 := by
  apply lucas_fast (a:=3) 13 [2, 2, 5, 293] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_293]
  · decide +kernel
  · decide +kernel
private lemma prime_5897 : Nat.Prime 5897 := by
  apply lucas_fast (a:=3) 13 [2, 2, 2, 11, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_6047 : Nat.Prime 6047 := by
  apply lucas_fast (a:=5) 13 [2, 3023] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3023]
  · decide +kernel
  · decide +kernel
private lemma prime_6073 : Nat.Prime 6073 := by
  apply lucas_fast (a:=10) 13 [2, 2, 2, 3, 11, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_6079 : Nat.Prime 6079 := by
  apply lucas_fast (a:=17) 13 [2, 3, 1013] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1013]
  · decide +kernel
  · decide +kernel
private lemma prime_6263 : Nat.Prime 6263 := by
  apply lucas_fast (a:=5) 13 [2, 31, 101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_31, prime_101]
  · decide +kernel
  · decide +kernel
private lemma prime_6379 : Nat.Prime 6379 := by
  apply lucas_fast (a:=2) 13 [2, 3, 1063] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1063]
  · decide +kernel
  · decide +kernel
private lemma prime_6553 : Nat.Prime 6553 := by
  apply lucas_fast (a:=10) 13 [2, 2, 2, 3, 3, 7, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_6823 : Nat.Prime 6823 := by
  apply lucas_fast (a:=3) 13 [2, 3, 3, 379] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_379]
  · decide +kernel
  · decide +kernel
private lemma prime_7013 : Nat.Prime 7013 := by
  apply lucas_fast (a:=2) 13 [2, 2, 1753] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1753]
  · decide +kernel
  · decide +kernel
private lemma prime_7027 : Nat.Prime 7027 := by
  apply lucas_fast (a:=2) 13 [2, 3, 1171] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1171]
  · decide +kernel
  · decide +kernel
private lemma prime_7079 : Nat.Prime 7079 := by
  apply lucas_fast (a:=7) 13 [2, 3539] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3539]
  · decide +kernel
  · decide +kernel
private lemma prime_7121 : Nat.Prime 7121 := by
  apply lucas_fast (a:=3) 13 [2, 2, 2, 2, 5, 89] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_89]
  · decide +kernel
  · decide +kernel
private lemma prime_7193 : Nat.Prime 7193 := by
  apply lucas_fast (a:=3) 13 [2, 2, 2, 29, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_29, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_7283 : Nat.Prime 7283 := by
  apply lucas_fast (a:=2) 13 [2, 11, 331] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_331]
  · decide +kernel
  · decide +kernel
private lemma prime_7717 : Nat.Prime 7717 := by
  apply lucas_fast (a:=2) 13 [2, 2, 3, 643] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_643]
  · decide +kernel
  · decide +kernel
private lemma prime_7873 : Nat.Prime 7873 := by
  apply lucas_fast (a:=5) 13 [2, 2, 2, 2, 2, 2, 3, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_8147 : Nat.Prime 8147 := by
  apply lucas_fast (a:=2) 13 [2, 4073] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_4073]
  · decide +kernel
  · decide +kernel
private lemma prime_8369 : Nat.Prime 8369 := by
  apply lucas_fast (a:=3) 14 [2, 2, 2, 2, 523] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_523]
  · decide +kernel
  · decide +kernel
private lemma prime_8501 : Nat.Prime 8501 := by
  apply lucas_fast (a:=7) 14 [2, 2, 5, 5, 5, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_8629 : Nat.Prime 8629 := by
  apply lucas_fast (a:=6) 14 [2, 2, 3, 719] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_719]
  · decide +kernel
  · decide +kernel
private lemma prime_8663 : Nat.Prime 8663 := by
  apply lucas_fast (a:=5) 14 [2, 61, 71] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_61, prime_71]
  · decide +kernel
  · decide +kernel
private lemma prime_8693 : Nat.Prime 8693 := by
  apply lucas_fast (a:=2) 14 [2, 2, 41, 53] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_41, prime_53]
  · decide +kernel
  · decide +kernel
private lemma prime_8731 : Nat.Prime 8731 := by
  apply lucas_fast (a:=2) 14 [2, 3, 3, 5, 97] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_97]
  · decide +kernel
  · decide +kernel
private lemma prime_8849 : Nat.Prime 8849 := by
  apply lucas_fast (a:=3) 14 [2, 2, 2, 2, 7, 79] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_79]
  · decide +kernel
  · decide +kernel
private lemma prime_9157 : Nat.Prime 9157 := by
  apply lucas_fast (a:=6) 14 [2, 2, 3, 7, 109] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_109]
  · decide +kernel
  · decide +kernel
private lemma prime_9227 : Nat.Prime 9227 := by
  apply lucas_fast (a:=2) 14 [2, 7, 659] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_659]
  · decide +kernel
  · decide +kernel
private lemma prime_9281 : Nat.Prime 9281 := by
  apply lucas_fast (a:=3) 14 [2, 2, 2, 2, 2, 2, 5, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_9491 : Nat.Prime 9491 := by
  apply lucas_fast (a:=2) 14 [2, 5, 13, 73] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_13, prime_73]
  · decide +kernel
  · decide +kernel
private lemma prime_9781 : Nat.Prime 9781 := by
  apply lucas_fast (a:=6) 14 [2, 2, 3, 5, 163] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_163]
  · decide +kernel
  · decide +kernel
private lemma prime_9803 : Nat.Prime 9803 := by
  apply lucas_fast (a:=2) 14 [2, 13, 13, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_9967 : Nat.Prime 9967 := by
  apply lucas_fast (a:=3) 14 [2, 3, 11, 151] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_151]
  · decide +kernel
  · decide +kernel
private lemma prime_9973 : Nat.Prime 9973 := by
  apply lucas_fast (a:=11) 14 [2, 2, 3, 3, 277] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_277]
  · decide +kernel
  · decide +kernel
private lemma prime_10009 : Nat.Prime 10009 := by
  apply lucas_fast (a:=11) 14 [2, 2, 2, 3, 3, 139] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_139]
  · decide +kernel
  · decide +kernel
private lemma prime_10141 : Nat.Prime 10141 := by
  apply lucas_fast (a:=2) 14 [2, 2, 3, 5, 13, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_10253 : Nat.Prime 10253 := by
  apply lucas_fast (a:=2) 14 [2, 2, 11, 233] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_233]
  · decide +kernel
  · decide +kernel
private lemma prime_10687 : Nat.Prime 10687 := by
  apply lucas_fast (a:=5) 14 [2, 3, 13, 137] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_137]
  · decide +kernel
  · decide +kernel
private lemma prime_10799 : Nat.Prime 10799 := by
  apply lucas_fast (a:=19) 14 [2, 5399] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5399]
  · decide +kernel
  · decide +kernel
private lemma prime_10973 : Nat.Prime 10973 := by
  apply lucas_fast (a:=2) 14 [2, 2, 13, 211] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_211]
  · decide +kernel
  · decide +kernel
private lemma prime_11273 : Nat.Prime 11273 := by
  apply lucas_fast (a:=3) 14 [2, 2, 2, 1409] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1409]
  · decide +kernel
  · decide +kernel
private lemma prime_11321 : Nat.Prime 11321 := by
  apply lucas_fast (a:=3) 14 [2, 2, 2, 5, 283] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_283]
  · decide +kernel
  · decide +kernel
private lemma prime_11437 : Nat.Prime 11437 := by
  apply lucas_fast (a:=2) 14 [2, 2, 3, 953] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_953]
  · decide +kernel
  · decide +kernel
private lemma prime_11617 : Nat.Prime 11617 := by
  apply lucas_fast (a:=10) 14 [2, 2, 2, 2, 2, 3, 11, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_11633 : Nat.Prime 11633 := by
  apply lucas_fast (a:=3) 14 [2, 2, 2, 2, 727] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_727]
  · decide +kernel
  · decide +kernel
private lemma prime_12007 : Nat.Prime 12007 := by
  apply lucas_fast (a:=13) 14 [2, 3, 3, 23, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_12037 : Nat.Prime 12037 := by
  apply lucas_fast (a:=5) 14 [2, 2, 3, 17, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_12101 : Nat.Prime 12101 := by
  apply lucas_fast (a:=3) 14 [2, 2, 5, 5, 11, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_12569 : Nat.Prime 12569 := by
  apply lucas_fast (a:=3) 14 [2, 2, 2, 1571] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1571]
  · decide +kernel
  · decide +kernel
private lemma prime_12763 : Nat.Prime 12763 := by
  apply lucas_fast (a:=2) 14 [2, 3, 3, 709] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_709]
  · decide +kernel
  · decide +kernel
private lemma prime_12781 : Nat.Prime 12781 := by
  apply lucas_fast (a:=2) 14 [2, 2, 3, 3, 5, 71] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_71]
  · decide +kernel
  · decide +kernel
private lemma prime_13009 : Nat.Prime 13009 := by
  apply lucas_fast (a:=7) 14 [2, 2, 2, 2, 3, 271] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_271]
  · decide +kernel
  · decide +kernel
private lemma prime_13619 : Nat.Prime 13619 := by
  apply lucas_fast (a:=2) 14 [2, 11, 619] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_619]
  · decide +kernel
  · decide +kernel
private lemma prime_13829 : Nat.Prime 13829 := by
  apply lucas_fast (a:=2) 14 [2, 2, 3457] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3457]
  · decide +kernel
  · decide +kernel
private lemma prime_14071 : Nat.Prime 14071 := by
  apply lucas_fast (a:=7) 14 [2, 3, 5, 7, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_14387 : Nat.Prime 14387 := by
  apply lucas_fast (a:=2) 14 [2, 7193] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7193]
  · decide +kernel
  · decide +kernel
private lemma prime_14779 : Nat.Prime 14779 := by
  apply lucas_fast (a:=3) 14 [2, 3, 3, 821] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_821]
  · decide +kernel
  · decide +kernel
private lemma prime_15473 : Nat.Prime 15473 := by
  apply lucas_fast (a:=3) 14 [2, 2, 2, 2, 967] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_967]
  · decide +kernel
  · decide +kernel
private lemma prime_15727 : Nat.Prime 15727 := by
  apply lucas_fast (a:=3) 14 [2, 3, 2621] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2621]
  · decide +kernel
  · decide +kernel
private lemma prime_16091 : Nat.Prime 16091 := by
  apply lucas_fast (a:=6) 14 [2, 5, 1609] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_1609]
  · decide +kernel
  · decide +kernel
private lemma prime_16273 : Nat.Prime 16273 := by
  apply lucas_fast (a:=7) 14 [2, 2, 2, 2, 3, 3, 113] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_113]
  · decide +kernel
  · decide +kernel
private lemma prime_16573 : Nat.Prime 16573 := by
  apply lucas_fast (a:=2) 15 [2, 2, 3, 1381] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1381]
  · decide +kernel
  · decide +kernel
private lemma prime_16703 : Nat.Prime 16703 := by
  apply lucas_fast (a:=5) 15 [2, 7, 1193] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_1193]
  · decide +kernel
  · decide +kernel
private lemma prime_16937 : Nat.Prime 16937 := by
  apply lucas_fast (a:=3) 15 [2, 2, 2, 29, 73] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_29, prime_73]
  · decide +kernel
  · decide +kernel
private lemma prime_17327 : Nat.Prime 17327 := by
  apply lucas_fast (a:=5) 15 [2, 8663] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_8663]
  · decide +kernel
  · decide +kernel
private lemma prime_17579 : Nat.Prime 17579 := by
  apply lucas_fast (a:=2) 15 [2, 11, 17, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_17, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_17713 : Nat.Prime 17713 := by
  apply lucas_fast (a:=7) 15 [2, 2, 2, 2, 3, 3, 3, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_17891 : Nat.Prime 17891 := by
  apply lucas_fast (a:=2) 15 [2, 5, 1789] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_1789]
  · decide +kernel
  · decide +kernel
private lemma prime_18341 : Nat.Prime 18341 := by
  apply lucas_fast (a:=3) 15 [2, 2, 5, 7, 131] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_131]
  · decide +kernel
  · decide +kernel
private lemma prime_18413 : Nat.Prime 18413 := by
  apply lucas_fast (a:=2) 15 [2, 2, 4603] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_4603]
  · decide +kernel
  · decide +kernel
private lemma prime_18803 : Nat.Prime 18803 := by
  apply lucas_fast (a:=5) 15 [2, 7, 17, 79] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_17, prime_79]
  · decide +kernel
  · decide +kernel
private lemma prime_19219 : Nat.Prime 19219 := by
  apply lucas_fast (a:=2) 15 [2, 3, 3203] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_3203]
  · decide +kernel
  · decide +kernel
private lemma prime_19387 : Nat.Prime 19387 := by
  apply lucas_fast (a:=2) 15 [2, 3, 3, 3, 359] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_359]
  · decide +kernel
  · decide +kernel
private lemma prime_20101 : Nat.Prime 20101 := by
  apply lucas_fast (a:=6) 15 [2, 2, 3, 5, 5, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_20369 : Nat.Prime 20369 := by
  apply lucas_fast (a:=3) 15 [2, 2, 2, 2, 19, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_20507 : Nat.Prime 20507 := by
  apply lucas_fast (a:=2) 15 [2, 10253] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_10253]
  · decide +kernel
  · decide +kernel
private lemma prime_21613 : Nat.Prime 21613 := by
  apply lucas_fast (a:=2) 15 [2, 2, 3, 1801] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1801]
  · decide +kernel
  · decide +kernel
private lemma prime_22147 : Nat.Prime 22147 := by
  apply lucas_fast (a:=5) 15 [2, 3, 3691] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_3691]
  · decide +kernel
  · decide +kernel
private lemma prime_22409 : Nat.Prime 22409 := by
  apply lucas_fast (a:=3) 15 [2, 2, 2, 2801] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_2801]
  · decide +kernel
  · decide +kernel
private lemma prime_22643 : Nat.Prime 22643 := by
  apply lucas_fast (a:=2) 15 [2, 11321] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11321]
  · decide +kernel
  · decide +kernel
private lemma prime_23291 : Nat.Prime 23291 := by
  apply lucas_fast (a:=6) 15 [2, 5, 17, 137] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_17, prime_137]
  · decide +kernel
  · decide +kernel
private lemma prime_23669 : Nat.Prime 23669 := by
  apply lucas_fast (a:=2) 15 [2, 2, 61, 97] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_61, prime_97]
  · decide +kernel
  · decide +kernel
private lemma prime_24203 : Nat.Prime 24203 := by
  apply lucas_fast (a:=2) 15 [2, 12101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_12101]
  · decide +kernel
  · decide +kernel
private lemma prime_24317 : Nat.Prime 24317 := by
  apply lucas_fast (a:=2) 15 [2, 2, 6079] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_6079]
  · decide +kernel
  · decide +kernel
private lemma prime_25357 : Nat.Prime 25357 := by
  apply lucas_fast (a:=2) 15 [2, 2, 3, 2113] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2113]
  · decide +kernel
  · decide +kernel
private lemma prime_25841 : Nat.Prime 25841 := by
  apply lucas_fast (a:=3) 15 [2, 2, 2, 2, 5, 17, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_17, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_25889 : Nat.Prime 25889 := by
  apply lucas_fast (a:=3) 15 [2, 2, 2, 2, 2, 809] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_809]
  · decide +kernel
  · decide +kernel
private lemma prime_26261 : Nat.Prime 26261 := by
  apply lucas_fast (a:=2) 15 [2, 2, 5, 13, 101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_13, prime_101]
  · decide +kernel
  · decide +kernel
private lemma prime_26263 : Nat.Prime 26263 := by
  apply lucas_fast (a:=3) 15 [2, 3, 3, 1459] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1459]
  · decide +kernel
  · decide +kernel
private lemma prime_26723 : Nat.Prime 26723 := by
  apply lucas_fast (a:=2) 15 [2, 31, 431] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_31, prime_431]
  · decide +kernel
  · decide +kernel
private lemma prime_27073 : Nat.Prime 27073 := by
  apply lucas_fast (a:=5) 15 [2, 2, 2, 2, 2, 2, 3, 3, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_27239 : Nat.Prime 27239 := by
  apply lucas_fast (a:=7) 15 [2, 13619] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13619]
  · decide +kernel
  · decide +kernel
private lemma prime_27277 : Nat.Prime 27277 := by
  apply lucas_fast (a:=6) 15 [2, 2, 3, 2273] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2273]
  · decide +kernel
  · decide +kernel
private lemma prime_27617 : Nat.Prime 27617 := by
  apply lucas_fast (a:=3) 15 [2, 2, 2, 2, 2, 863] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_863]
  · decide +kernel
  · decide +kernel
private lemma prime_28211 : Nat.Prime 28211 := by
  apply lucas_fast (a:=2) 15 [2, 5, 7, 13, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_13, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_30469 : Nat.Prime 30469 := by
  apply lucas_fast (a:=2) 15 [2, 2, 3, 2539] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2539]
  · decide +kernel
  · decide +kernel
private lemma prime_32369 : Nat.Prime 32369 := by
  apply lucas_fast (a:=6) 15 [2, 2, 2, 2, 7, 17, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_32537 : Nat.Prime 32537 := by
  apply lucas_fast (a:=3) 15 [2, 2, 2, 7, 7, 83] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_83]
  · decide +kernel
  · decide +kernel
private lemma prime_34439 : Nat.Prime 34439 := by
  apply lucas_fast (a:=11) 16 [2, 67, 257] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_67, prime_257]
  · decide +kernel
  · decide +kernel
private lemma prime_35159 : Nat.Prime 35159 := by
  apply lucas_fast (a:=11) 16 [2, 17579] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17579]
  · decide +kernel
  · decide +kernel
private lemma prime_35603 : Nat.Prime 35603 := by
  apply lucas_fast (a:=2) 16 [2, 7, 2543] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_2543]
  · decide +kernel
  · decide +kernel
private lemma prime_36037 : Nat.Prime 36037 := by
  apply lucas_fast (a:=2) 16 [2, 2, 3, 3, 7, 11, 13] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_11, prime_13]
  · decide +kernel
  · decide +kernel
private lemma prime_37049 : Nat.Prime 37049 := by
  apply lucas_fast (a:=6) 16 [2, 2, 2, 11, 421] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_421]
  · decide +kernel
  · decide +kernel
private lemma prime_37607 : Nat.Prime 37607 := by
  apply lucas_fast (a:=5) 16 [2, 18803] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_18803]
  · decide +kernel
  · decide +kernel
private lemma prime_37717 : Nat.Prime 37717 := by
  apply lucas_fast (a:=5) 16 [2, 2, 3, 7, 449] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_449]
  · decide +kernel
  · decide +kernel
private lemma prime_37879 : Nat.Prime 37879 := by
  apply lucas_fast (a:=7) 16 [2, 3, 59, 107] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_59, prime_107]
  · decide +kernel
  · decide +kernel
private lemma prime_38891 : Nat.Prime 38891 := by
  apply lucas_fast (a:=2) 16 [2, 5, 3889] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_3889]
  · decide +kernel
  · decide +kernel
private lemma prime_39409 : Nat.Prime 39409 := by
  apply lucas_fast (a:=7) 16 [2, 2, 2, 2, 3, 821] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_821]
  · decide +kernel
  · decide +kernel
private lemma prime_40739 : Nat.Prime 40739 := by
  apply lucas_fast (a:=2) 16 [2, 20369] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_20369]
  · decide +kernel
  · decide +kernel
private lemma prime_41233 : Nat.Prime 41233 := by
  apply lucas_fast (a:=5) 16 [2, 2, 2, 2, 3, 859] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_859]
  · decide +kernel
  · decide +kernel
private lemma prime_44357 : Nat.Prime 44357 := by
  apply lucas_fast (a:=2) 16 [2, 2, 13, 853] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_853]
  · decide +kernel
  · decide +kernel
private lemma prime_44819 : Nat.Prime 44819 := by
  apply lucas_fast (a:=2) 16 [2, 22409] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_22409]
  · decide +kernel
  · decide +kernel
private lemma prime_46133 : Nat.Prime 46133 := by
  apply lucas_fast (a:=2) 16 [2, 2, 19, 607] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_607]
  · decide +kernel
  · decide +kernel
private lemma prime_46889 : Nat.Prime 46889 := by
  apply lucas_fast (a:=3) 16 [2, 2, 2, 5861] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5861]
  · decide +kernel
  · decide +kernel
private lemma prime_48883 : Nat.Prime 48883 := by
  apply lucas_fast (a:=2) 16 [2, 3, 8147] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_8147]
  · decide +kernel
  · decide +kernel
private lemma prime_49801 : Nat.Prime 49801 := by
  apply lucas_fast (a:=13) 16 [2, 2, 2, 3, 5, 5, 83] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_83]
  · decide +kernel
  · decide +kernel
private lemma prime_52387 : Nat.Prime 52387 := by
  apply lucas_fast (a:=2) 16 [2, 3, 8731] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_8731]
  · decide +kernel
  · decide +kernel
private lemma prime_52957 : Nat.Prime 52957 := by
  apply lucas_fast (a:=5) 16 [2, 2, 3, 3, 1471] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1471]
  · decide +kernel
  · decide +kernel
private lemma prime_53129 : Nat.Prime 53129 := by
  apply lucas_fast (a:=3) 16 [2, 2, 2, 29, 229] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_29, prime_229]
  · decide +kernel
  · decide +kernel
private lemma prime_55717 : Nat.Prime 55717 := by
  apply lucas_fast (a:=2) 16 [2, 2, 3, 4643] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_4643]
  · decide +kernel
  · decide +kernel
private lemma prime_56417 : Nat.Prime 56417 := by
  apply lucas_fast (a:=3) 16 [2, 2, 2, 2, 2, 41, 43] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_41, prime_43]
  · decide +kernel
  · decide +kernel
private lemma prime_57077 : Nat.Prime 57077 := by
  apply lucas_fast (a:=2) 16 [2, 2, 19, 751] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_751]
  · decide +kernel
  · decide +kernel
private lemma prime_59707 : Nat.Prime 59707 := by
  apply lucas_fast (a:=3) 16 [2, 3, 3, 31, 107] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_31, prime_107]
  · decide +kernel
  · decide +kernel
private lemma prime_60623 : Nat.Prime 60623 := by
  apply lucas_fast (a:=5) 16 [2, 17, 1783] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_1783]
  · decide +kernel
  · decide +kernel
private lemma prime_61751 : Nat.Prime 61751 := by
  apply lucas_fast (a:=7) 16 [2, 5, 5, 5, 13, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_13, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_62869 : Nat.Prime 62869 := by
  apply lucas_fast (a:=2) 16 [2, 2, 3, 13, 13, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_64123 : Nat.Prime 64123 := by
  apply lucas_fast (a:=2) 16 [2, 3, 10687] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_10687]
  · decide +kernel
  · decide +kernel
private lemma prime_65053 : Nat.Prime 65053 := by
  apply lucas_fast (a:=5) 16 [2, 2, 3, 3, 13, 139] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_139]
  · decide +kernel
  · decide +kernel
private lemma prime_65843 : Nat.Prime 65843 := by
  apply lucas_fast (a:=2) 17 [2, 7, 4703] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_4703]
  · decide +kernel
  · decide +kernel
private lemma prime_66403 : Nat.Prime 66403 := by
  apply lucas_fast (a:=2) 17 [2, 3, 3, 7, 17, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_17, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_66593 : Nat.Prime 66593 := by
  apply lucas_fast (a:=3) 17 [2, 2, 2, 2, 2, 2081] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_2081]
  · decide +kernel
  · decide +kernel
private lemma prime_66751 : Nat.Prime 66751 := by
  apply lucas_fast (a:=3) 17 [2, 3, 5, 5, 5, 89] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_89]
  · decide +kernel
  · decide +kernel
private lemma prime_67391 : Nat.Prime 67391 := by
  apply lucas_fast (a:=7) 17 [2, 5, 23, 293] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_23, prime_293]
  · decide +kernel
  · decide +kernel
private lemma prime_67939 : Nat.Prime 67939 := by
  apply lucas_fast (a:=3) 17 [2, 3, 13, 13, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_68311 : Nat.Prime 68311 := by
  apply lucas_fast (a:=6) 17 [2, 3, 3, 3, 5, 11, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_11, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_68879 : Nat.Prime 68879 := by
  apply lucas_fast (a:=13) 17 [2, 34439] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_34439]
  · decide +kernel
  · decide +kernel
private lemma prime_69661 : Nat.Prime 69661 := by
  apply lucas_fast (a:=6) 17 [2, 2, 3, 3, 3, 3, 5, 43] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_43]
  · decide +kernel
  · decide +kernel
private lemma prime_70853 : Nat.Prime 70853 := by
  apply lucas_fast (a:=2) 17 [2, 2, 17713] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17713]
  · decide +kernel
  · decide +kernel
private lemma prime_71287 : Nat.Prime 71287 := by
  apply lucas_fast (a:=3) 17 [2, 3, 109, 109] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_109]
  · decide +kernel
  · decide +kernel
private lemma prime_72043 : Nat.Prime 72043 := by
  apply lucas_fast (a:=5) 17 [2, 3, 12007] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_12007]
  · decide +kernel
  · decide +kernel
private lemma prime_72103 : Nat.Prime 72103 := by
  apply lucas_fast (a:=6) 17 [2, 3, 61, 197] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_61, prime_197]
  · decide +kernel
  · decide +kernel
private lemma prime_74099 : Nat.Prime 74099 := by
  apply lucas_fast (a:=2) 17 [2, 37049] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37049]
  · decide +kernel
  · decide +kernel
private lemma prime_74509 : Nat.Prime 74509 := by
  apply lucas_fast (a:=2) 17 [2, 2, 3, 7, 887] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_887]
  · decide +kernel
  · decide +kernel
private lemma prime_74573 : Nat.Prime 74573 := by
  apply lucas_fast (a:=2) 17 [2, 2, 103, 181] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_103, prime_181]
  · decide +kernel
  · decide +kernel
private lemma prime_75479 : Nat.Prime 75479 := by
  apply lucas_fast (a:=19) 17 [2, 13, 2903] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_2903]
  · decide +kernel
  · decide +kernel
private lemma prime_76579 : Nat.Prime 76579 := by
  apply lucas_fast (a:=14) 17 [2, 3, 12763] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_12763]
  · decide +kernel
  · decide +kernel
private lemma prime_76717 : Nat.Prime 76717 := by
  apply lucas_fast (a:=2) 17 [2, 2, 3, 3, 2131] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2131]
  · decide +kernel
  · decide +kernel
private lemma prime_77783 : Nat.Prime 77783 := by
  apply lucas_fast (a:=5) 17 [2, 38891] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_38891]
  · decide +kernel
  · decide +kernel
private lemma prime_78157 : Nat.Prime 78157 := by
  apply lucas_fast (a:=6) 17 [2, 2, 3, 3, 13, 167] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_167]
  · decide +kernel
  · decide +kernel
private lemma prime_78193 : Nat.Prime 78193 := by
  apply lucas_fast (a:=5) 17 [2, 2, 2, 2, 3, 3, 3, 181] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_181]
  · decide +kernel
  · decide +kernel
private lemma prime_78643 : Nat.Prime 78643 := by
  apply lucas_fast (a:=11) 17 [2, 3, 3, 17, 257] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17, prime_257]
  · decide +kernel
  · decide +kernel
private lemma prime_78929 : Nat.Prime 78929 := by
  apply lucas_fast (a:=3) 17 [2, 2, 2, 2, 4933] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_4933]
  · decide +kernel
  · decide +kernel
private lemma prime_80447 : Nat.Prime 80447 := by
  apply lucas_fast (a:=5) 17 [2, 19, 29, 73] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_29, prime_73]
  · decide +kernel
  · decide +kernel
private lemma prime_84503 : Nat.Prime 84503 := by
  apply lucas_fast (a:=15) 17 [2, 11, 23, 167] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_23, prime_167]
  · decide +kernel
  · decide +kernel
private lemma prime_86939 : Nat.Prime 86939 := by
  apply lucas_fast (a:=2) 17 [2, 17, 2557] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_2557]
  · decide +kernel
  · decide +kernel
private lemma prime_88771 : Nat.Prime 88771 := by
  apply lucas_fast (a:=11) 17 [2, 3, 5, 11, 269] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_11, prime_269]
  · decide +kernel
  · decide +kernel
private lemma prime_89521 : Nat.Prime 89521 := by
  apply lucas_fast (a:=14) 17 [2, 2, 2, 2, 3, 5, 373] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_373]
  · decide +kernel
  · decide +kernel
private lemma prime_89767 : Nat.Prime 89767 := by
  apply lucas_fast (a:=3) 17 [2, 3, 3, 4987] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_4987]
  · decide +kernel
  · decide +kernel
private lemma prime_90247 : Nat.Prime 90247 := by
  apply lucas_fast (a:=5) 17 [2, 3, 13, 13, 89] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_89]
  · decide +kernel
  · decide +kernel
private lemma prime_90271 : Nat.Prime 90271 := by
  apply lucas_fast (a:=3) 17 [2, 3, 3, 5, 17, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_17, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_90523 : Nat.Prime 90523 := by
  apply lucas_fast (a:=2) 17 [2, 3, 3, 47, 107] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_47, prime_107]
  · decide +kernel
  · decide +kernel
private lemma prime_91249 : Nat.Prime 91249 := by
  apply lucas_fast (a:=17) 17 [2, 2, 2, 2, 3, 1901] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1901]
  · decide +kernel
  · decide +kernel
private lemma prime_91291 : Nat.Prime 91291 := by
  apply lucas_fast (a:=2) 17 [2, 3, 5, 17, 179] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_17, prime_179]
  · decide +kernel
  · decide +kernel
private lemma prime_91387 : Nat.Prime 91387 := by
  apply lucas_fast (a:=2) 17 [2, 3, 3, 5077] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5077]
  · decide +kernel
  · decide +kernel
private lemma prime_91571 : Nat.Prime 91571 := by
  apply lucas_fast (a:=2) 17 [2, 5, 9157] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_9157]
  · decide +kernel
  · decide +kernel
private lemma prime_92993 : Nat.Prime 92993 := by
  apply lucas_fast (a:=3) 17 [2, 2, 2, 2, 2, 2, 1453] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1453]
  · decide +kernel
  · decide +kernel
private lemma prime_94009 : Nat.Prime 94009 := by
  apply lucas_fast (a:=13) 17 [2, 2, 2, 3, 3917] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_3917]
  · decide +kernel
  · decide +kernel
private lemma prime_96769 : Nat.Prime 96769 := by
  apply lucas_fast (a:=22) 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7]
  · decide +kernel
  · decide +kernel
private lemma prime_98257 : Nat.Prime 98257 := by
  apply lucas_fast (a:=10) 17 [2, 2, 2, 2, 3, 23, 89] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23, prime_89]
  · decide +kernel
  · decide +kernel
private lemma prime_100769 : Nat.Prime 100769 := by
  apply lucas_fast (a:=3) 17 [2, 2, 2, 2, 2, 47, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_47, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_103421 : Nat.Prime 103421 := by
  apply lucas_fast (a:=10) 17 [2, 2, 5, 5171] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_5171]
  · decide +kernel
  · decide +kernel
private lemma prime_103451 : Nat.Prime 103451 := by
  apply lucas_fast (a:=2) 17 [2, 5, 5, 2069] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_2069]
  · decide +kernel
  · decide +kernel
private lemma prime_103549 : Nat.Prime 103549 := by
  apply lucas_fast (a:=2) 17 [2, 2, 3, 8629] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_8629]
  · decide +kernel
  · decide +kernel
private lemma prime_103813 : Nat.Prime 103813 := by
  apply lucas_fast (a:=6) 17 [2, 2, 3, 41, 211] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_41, prime_211]
  · decide +kernel
  · decide +kernel
private lemma prime_103867 : Nat.Prime 103867 := by
  apply lucas_fast (a:=2) 17 [2, 3, 7, 2473] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_2473]
  · decide +kernel
  · decide +kernel
private lemma prime_104849 : Nat.Prime 104849 := by
  apply lucas_fast (a:=3) 17 [2, 2, 2, 2, 6553] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_6553]
  · decide +kernel
  · decide +kernel
private lemma prime_105361 : Nat.Prime 105361 := by
  apply lucas_fast (a:=17) 17 [2, 2, 2, 2, 3, 5, 439] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_439]
  · decide +kernel
  · decide +kernel
private lemma prime_106189 : Nat.Prime 106189 := by
  apply lucas_fast (a:=6) 17 [2, 2, 3, 8849] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_8849]
  · decide +kernel
  · decide +kernel
private lemma prime_106681 : Nat.Prime 106681 := by
  apply lucas_fast (a:=23) 17 [2, 2, 2, 3, 5, 7, 127] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_127]
  · decide +kernel
  · decide +kernel
private lemma prime_107101 : Nat.Prime 107101 := by
  apply lucas_fast (a:=6) 17 [2, 2, 3, 3, 5, 5, 7, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_108061 : Nat.Prime 108061 := by
  apply lucas_fast (a:=2) 17 [2, 2, 3, 5, 1801] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_1801]
  · decide +kernel
  · decide +kernel
private lemma prime_109379 : Nat.Prime 109379 := by
  apply lucas_fast (a:=2) 17 [2, 17, 3217] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_3217]
  · decide +kernel
  · decide +kernel
private lemma prime_110479 : Nat.Prime 110479 := by
  apply lucas_fast (a:=3) 17 [2, 3, 18413] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_18413]
  · decide +kernel
  · decide +kernel
private lemma prime_110629 : Nat.Prime 110629 := by
  apply lucas_fast (a:=11) 17 [2, 2, 3, 3, 7, 439] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_439]
  · decide +kernel
  · decide +kernel
private lemma prime_111577 : Nat.Prime 111577 := by
  apply lucas_fast (a:=10) 17 [2, 2, 2, 3, 4649] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_4649]
  · decide +kernel
  · decide +kernel
private lemma prime_112921 : Nat.Prime 112921 := by
  apply lucas_fast (a:=22) 17 [2, 2, 2, 3, 5, 941] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_941]
  · decide +kernel
  · decide +kernel
private lemma prime_113287 : Nat.Prime 113287 := by
  apply lucas_fast (a:=3) 17 [2, 3, 79, 239] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_79, prime_239]
  · decide +kernel
  · decide +kernel
private lemma prime_113837 : Nat.Prime 113837 := by
  apply lucas_fast (a:=2) 17 [2, 2, 149, 191] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_149, prime_191]
  · decide +kernel
  · decide +kernel
private lemma prime_114221 : Nat.Prime 114221 := by
  apply lucas_fast (a:=2) 17 [2, 2, 5, 5711] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_5711]
  · decide +kernel
  · decide +kernel
private lemma prime_114371 : Nat.Prime 114371 := by
  apply lucas_fast (a:=6) 17 [2, 5, 11437] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11437]
  · decide +kernel
  · decide +kernel
private lemma prime_114547 : Nat.Prime 114547 := by
  apply lucas_fast (a:=5) 17 [2, 3, 17, 1123] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17, prime_1123]
  · decide +kernel
  · decide +kernel
private lemma prime_116141 : Nat.Prime 116141 := by
  apply lucas_fast (a:=2) 17 [2, 2, 5, 5807] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_5807]
  · decide +kernel
  · decide +kernel
private lemma prime_117373 : Nat.Prime 117373 := by
  apply lucas_fast (a:=2) 17 [2, 2, 3, 9781] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_9781]
  · decide +kernel
  · decide +kernel
private lemma prime_117889 : Nat.Prime 117889 := by
  apply lucas_fast (a:=11) 17 [2, 2, 2, 2, 2, 2, 2, 3, 307] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_307]
  · decide +kernel
  · decide +kernel
private lemma prime_120371 : Nat.Prime 120371 := by
  apply lucas_fast (a:=2) 17 [2, 5, 12037] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_12037]
  · decide +kernel
  · decide +kernel
private lemma prime_120607 : Nat.Prime 120607 := by
  apply lucas_fast (a:=5) 17 [2, 3, 20101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_20101]
  · decide +kernel
  · decide +kernel
private lemma prime_120671 : Nat.Prime 120671 := by
  apply lucas_fast (a:=13) 17 [2, 5, 11, 1097] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11, prime_1097]
  · decide +kernel
  · decide +kernel
private lemma prime_120941 : Nat.Prime 120941 := by
  apply lucas_fast (a:=2) 17 [2, 2, 5, 6047] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_6047]
  · decide +kernel
  · decide +kernel
private lemma prime_123787 : Nat.Prime 123787 := by
  apply lucas_fast (a:=3) 17 [2, 3, 3, 13, 23, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_125651 : Nat.Prime 125651 := by
  apply lucas_fast (a:=6) 17 [2, 5, 5, 7, 359] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_359]
  · decide +kernel
  · decide +kernel
private lemma prime_125731 : Nat.Prime 125731 := by
  apply lucas_fast (a:=11) 17 [2, 3, 3, 5, 11, 127] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_11, prime_127]
  · decide +kernel
  · decide +kernel
private lemma prime_126151 : Nat.Prime 126151 := by
  apply lucas_fast (a:=11) 17 [2, 3, 5, 5, 29, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_126211 : Nat.Prime 126211 := by
  apply lucas_fast (a:=2) 17 [2, 3, 5, 7, 601] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_601]
  · decide +kernel
  · decide +kernel
private lemma prime_126487 : Nat.Prime 126487 := by
  apply lucas_fast (a:=3) 17 [2, 3, 3, 7027] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7027]
  · decide +kernel
  · decide +kernel
private lemma prime_127681 : Nat.Prime 127681 := by
  apply lucas_fast (a:=13) 17 [2, 2, 2, 2, 2, 2, 3, 5, 7, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_128321 : Nat.Prime 128321 := by
  apply lucas_fast (a:=3) 17 [2, 2, 2, 2, 2, 2, 5, 401] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_401]
  · decide +kernel
  · decide +kernel
private lemma prime_130171 : Nat.Prime 130171 := by
  apply lucas_fast (a:=2) 17 [2, 3, 5, 4339] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_4339]
  · decide +kernel
  · decide +kernel
private lemma prime_131101 : Nat.Prime 131101 := by
  apply lucas_fast (a:=17) 18 [2, 2, 3, 5, 5, 19, 23] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_19, prime_23]
  · decide +kernel
  · decide +kernel
private lemma prime_131687 : Nat.Prime 131687 := by
  apply lucas_fast (a:=5) 18 [2, 65843] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_65843]
  · decide +kernel
  · decide +kernel
private lemma prime_131797 : Nat.Prime 131797 := by
  apply lucas_fast (a:=5) 18 [2, 2, 3, 3, 7, 523] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_523]
  · decide +kernel
  · decide +kernel
private lemma prime_132409 : Nat.Prime 132409 := by
  apply lucas_fast (a:=11) 18 [2, 2, 2, 3, 3, 3, 613] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_613]
  · decide +kernel
  · decide +kernel
private lemma prime_133187 : Nat.Prime 133187 := by
  apply lucas_fast (a:=2) 18 [2, 66593] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_66593]
  · decide +kernel
  · decide +kernel
private lemma prime_134081 : Nat.Prime 134081 := by
  apply lucas_fast (a:=6) 18 [2, 2, 2, 2, 2, 2, 5, 419] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_419]
  · decide +kernel
  · decide +kernel
private lemma prime_134731 : Nat.Prime 134731 := by
  apply lucas_fast (a:=3) 18 [2, 3, 3, 3, 5, 499] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_499]
  · decide +kernel
  · decide +kernel
private lemma prime_135277 : Nat.Prime 135277 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 11273] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11273]
  · decide +kernel
  · decide +kernel
private lemma prime_135497 : Nat.Prime 135497 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 16937] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_16937]
  · decide +kernel
  · decide +kernel
private lemma prime_135661 : Nat.Prime 135661 := by
  apply lucas_fast (a:=10) 18 [2, 2, 3, 5, 7, 17, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_17, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_135701 : Nat.Prime 135701 := by
  apply lucas_fast (a:=2) 18 [2, 2, 5, 5, 23, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_23, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_136999 : Nat.Prime 136999 := by
  apply lucas_fast (a:=3) 18 [2, 3, 3, 3, 43, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_43, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_137737 : Nat.Prime 137737 := by
  apply lucas_fast (a:=5) 18 [2, 2, 2, 3, 3, 1913] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1913]
  · decide +kernel
  · decide +kernel
private lemma prime_137827 : Nat.Prime 137827 := by
  apply lucas_fast (a:=7) 18 [2, 3, 3, 13, 19, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_19, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_138571 : Nat.Prime 138571 := by
  apply lucas_fast (a:=19) 18 [2, 3, 5, 31, 149] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_31, prime_149]
  · decide +kernel
  · decide +kernel
private lemma prime_138617 : Nat.Prime 138617 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 17327] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17327]
  · decide +kernel
  · decide +kernel
private lemma prime_139747 : Nat.Prime 139747 := by
  apply lucas_fast (a:=2) 18 [2, 3, 23291] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23291]
  · decide +kernel
  · decide +kernel
private lemma prime_140197 : Nat.Prime 140197 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 7, 1669] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_1669]
  · decide +kernel
  · decide +kernel
private lemma prime_140321 : Nat.Prime 140321 := by
  apply lucas_fast (a:=6) 18 [2, 2, 2, 2, 2, 5, 877] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_877]
  · decide +kernel
  · decide +kernel
private lemma prime_141073 : Nat.Prime 141073 := by
  apply lucas_fast (a:=5) 18 [2, 2, 2, 2, 3, 2939] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2939]
  · decide +kernel
  · decide +kernel
private lemma prime_141649 : Nat.Prime 141649 := by
  apply lucas_fast (a:=11) 18 [2, 2, 2, 2, 3, 13, 227] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_227]
  · decide +kernel
  · decide +kernel
private lemma prime_141707 : Nat.Prime 141707 := by
  apply lucas_fast (a:=2) 18 [2, 70853] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_70853]
  · decide +kernel
  · decide +kernel
private lemma prime_141941 : Nat.Prime 141941 := by
  apply lucas_fast (a:=2) 18 [2, 2, 5, 47, 151] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_47, prime_151]
  · decide +kernel
  · decide +kernel
private lemma prime_143807 : Nat.Prime 143807 := by
  apply lucas_fast (a:=5) 18 [2, 13, 5531] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_5531]
  · decide +kernel
  · decide +kernel
private lemma prime_145043 : Nat.Prime 145043 := by
  apply lucas_fast (a:=2) 18 [2, 47, 1543] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_47, prime_1543]
  · decide +kernel
  · decide +kernel
private lemma prime_145487 : Nat.Prime 145487 := by
  apply lucas_fast (a:=5) 18 [2, 11, 17, 389] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_17, prime_389]
  · decide +kernel
  · decide +kernel
private lemma prime_145547 : Nat.Prime 145547 := by
  apply lucas_fast (a:=2) 18 [2, 61, 1193] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_61, prime_1193]
  · decide +kernel
  · decide +kernel
private lemma prime_145991 : Nat.Prime 145991 := by
  apply lucas_fast (a:=17) 18 [2, 5, 13, 1123] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_13, prime_1123]
  · decide +kernel
  · decide +kernel
private lemma prime_146051 : Nat.Prime 146051 := by
  apply lucas_fast (a:=6) 18 [2, 5, 5, 23, 127] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_23, prime_127]
  · decide +kernel
  · decide +kernel
private lemma prime_146941 : Nat.Prime 146941 := by
  apply lucas_fast (a:=6) 18 [2, 2, 3, 5, 31, 79] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_31, prime_79]
  · decide +kernel
  · decide +kernel
private lemma prime_147097 : Nat.Prime 147097 := by
  apply lucas_fast (a:=5) 18 [2, 2, 2, 3, 3, 3, 3, 227] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_227]
  · decide +kernel
  · decide +kernel
private lemma prime_147151 : Nat.Prime 147151 := by
  apply lucas_fast (a:=3) 18 [2, 3, 3, 3, 5, 5, 109] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_109]
  · decide +kernel
  · decide +kernel
private lemma prime_147263 : Nat.Prime 147263 := by
  apply lucas_fast (a:=5) 18 [2, 29, 2539] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_29, prime_2539]
  · decide +kernel
  · decide +kernel
private lemma prime_147481 : Nat.Prime 147481 := by
  apply lucas_fast (a:=7) 18 [2, 2, 2, 3, 5, 1229] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_1229]
  · decide +kernel
  · decide +kernel
private lemma prime_148199 : Nat.Prime 148199 := by
  apply lucas_fast (a:=7) 18 [2, 74099] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_74099]
  · decide +kernel
  · decide +kernel
private lemma prime_148781 : Nat.Prime 148781 := by
  apply lucas_fast (a:=3) 18 [2, 2, 5, 43, 173] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_43, prime_173]
  · decide +kernel
  · decide +kernel
private lemma prime_149153 : Nat.Prime 149153 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 2, 2, 59, 79] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_59, prime_79]
  · decide +kernel
  · decide +kernel
private lemma prime_149689 : Nat.Prime 149689 := by
  apply lucas_fast (a:=26) 18 [2, 2, 2, 3, 3, 3, 3, 3, 7, 11] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_11]
  · decide +kernel
  · decide +kernel
private lemma prime_150061 : Nat.Prime 150061 := by
  apply lucas_fast (a:=6) 18 [2, 2, 3, 5, 41, 61] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_41, prime_61]
  · decide +kernel
  · decide +kernel
private lemma prime_150869 : Nat.Prime 150869 := by
  apply lucas_fast (a:=2) 18 [2, 2, 37717] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37717]
  · decide +kernel
  · decide +kernel
private lemma prime_150959 : Nat.Prime 150959 := by
  apply lucas_fast (a:=7) 18 [2, 75479] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_75479]
  · decide +kernel
  · decide +kernel
private lemma prime_151849 : Nat.Prime 151849 := by
  apply lucas_fast (a:=7) 18 [2, 2, 2, 3, 3, 3, 19, 37] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_19, prime_37]
  · decide +kernel
  · decide +kernel
private lemma prime_151903 : Nat.Prime 151903 := by
  apply lucas_fast (a:=13) 18 [2, 3, 3, 3, 29, 97] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_29, prime_97]
  · decide +kernel
  · decide +kernel
private lemma prime_151937 : Nat.Prime 151937 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 2, 2, 2, 2, 1187] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1187]
  · decide +kernel
  · decide +kernel
private lemma prime_153469 : Nat.Prime 153469 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 3, 3, 7, 7, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_153719 : Nat.Prime 153719 := by
  apply lucas_fast (a:=11) 18 [2, 151, 509] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_151, prime_509]
  · decide +kernel
  · decide +kernel
private lemma prime_153889 : Nat.Prime 153889 := by
  apply lucas_fast (a:=11) 18 [2, 2, 2, 2, 2, 3, 7, 229] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_229]
  · decide +kernel
  · decide +kernel
private lemma prime_154501 : Nat.Prime 154501 := by
  apply lucas_fast (a:=17) 18 [2, 2, 3, 5, 5, 5, 103] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_103]
  · decide +kernel
  · decide +kernel
private lemma prime_155047 : Nat.Prime 155047 := by
  apply lucas_fast (a:=5) 18 [2, 3, 25841] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_25841]
  · decide +kernel
  · decide +kernel
private lemma prime_156109 : Nat.Prime 156109 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 13009] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13009]
  · decide +kernel
  · decide +kernel
private lemma prime_157103 : Nat.Prime 157103 := by
  apply lucas_fast (a:=5) 18 [2, 11, 37, 193] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_37, prime_193]
  · decide +kernel
  · decide +kernel
private lemma prime_157127 : Nat.Prime 157127 := by
  apply lucas_fast (a:=5) 18 [2, 251, 313] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_251, prime_313]
  · decide +kernel
  · decide +kernel
private lemma prime_157271 : Nat.Prime 157271 := by
  apply lucas_fast (a:=7) 18 [2, 5, 15727] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_15727]
  · decide +kernel
  · decide +kernel
private lemma prime_157637 : Nat.Prime 157637 := by
  apply lucas_fast (a:=2) 18 [2, 2, 39409] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_39409]
  · decide +kernel
  · decide +kernel
private lemma prime_157799 : Nat.Prime 157799 := by
  apply lucas_fast (a:=11) 18 [2, 257, 307] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_257, prime_307]
  · decide +kernel
  · decide +kernel
private lemma prime_157831 : Nat.Prime 157831 := by
  apply lucas_fast (a:=15) 18 [2, 3, 5, 5261] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_5261]
  · decide +kernel
  · decide +kernel
private lemma prime_157901 : Nat.Prime 157901 := by
  apply lucas_fast (a:=2) 18 [2, 2, 5, 5, 1579] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_1579]
  · decide +kernel
  · decide +kernel
private lemma prime_157931 : Nat.Prime 157931 := by
  apply lucas_fast (a:=2) 18 [2, 5, 17, 929] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_17, prime_929]
  · decide +kernel
  · decide +kernel
private lemma prime_158269 : Nat.Prime 158269 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 11, 11, 109] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_109]
  · decide +kernel
  · decide +kernel
private lemma prime_158341 : Nat.Prime 158341 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 5, 7, 13, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_13, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_158419 : Nat.Prime 158419 := by
  apply lucas_fast (a:=2) 18 [2, 3, 3, 13, 677] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_677]
  · decide +kernel
  · decide +kernel
private lemma prime_158611 : Nat.Prime 158611 := by
  apply lucas_fast (a:=2) 18 [2, 3, 5, 17, 311] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_17, prime_311]
  · decide +kernel
  · decide +kernel
private lemma prime_159431 : Nat.Prime 159431 := by
  apply lucas_fast (a:=23) 18 [2, 5, 107, 149] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_107, prime_149]
  · decide +kernel
  · decide +kernel
private lemma prime_159569 : Nat.Prime 159569 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 2, 9973] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_9973]
  · decide +kernel
  · decide +kernel
private lemma prime_159571 : Nat.Prime 159571 := by
  apply lucas_fast (a:=2) 18 [2, 3, 3, 3, 3, 5, 197] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_197]
  · decide +kernel
  · decide +kernel
private lemma prime_160009 : Nat.Prime 160009 := by
  apply lucas_fast (a:=7) 18 [2, 2, 2, 3, 59, 113] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_59, prime_113]
  · decide +kernel
  · decide +kernel
private lemma prime_160651 : Nat.Prime 160651 := by
  apply lucas_fast (a:=2) 18 [2, 3, 3, 3, 5, 5, 7, 17] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_17]
  · decide +kernel
  · decide +kernel
private lemma prime_160969 : Nat.Prime 160969 := by
  apply lucas_fast (a:=11) 18 [2, 2, 2, 3, 19, 353] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_19, prime_353]
  · decide +kernel
  · decide +kernel
private lemma prime_161071 : Nat.Prime 161071 := by
  apply lucas_fast (a:=11) 18 [2, 3, 5, 7, 13, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_13, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_161263 : Nat.Prime 161263 := by
  apply lucas_fast (a:=5) 18 [2, 3, 3, 17, 17, 31] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17, prime_31]
  · decide +kernel
  · decide +kernel
private lemma prime_161911 : Nat.Prime 161911 := by
  apply lucas_fast (a:=3) 18 [2, 3, 3, 5, 7, 257] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_257]
  · decide +kernel
  · decide +kernel
private lemma prime_161977 : Nat.Prime 161977 := by
  apply lucas_fast (a:=5) 18 [2, 2, 2, 3, 17, 397] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17, prime_397]
  · decide +kernel
  · decide +kernel
private lemma prime_162439 : Nat.Prime 162439 := by
  apply lucas_fast (a:=3) 18 [2, 3, 27073] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_27073]
  · decide +kernel
  · decide +kernel
private lemma prime_162731 : Nat.Prime 162731 := by
  apply lucas_fast (a:=2) 18 [2, 5, 16273] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_16273]
  · decide +kernel
  · decide +kernel
private lemma prime_163363 : Nat.Prime 163363 := by
  apply lucas_fast (a:=2) 18 [2, 3, 19, 1433] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_19, prime_1433]
  · decide +kernel
  · decide +kernel
private lemma prime_163621 : Nat.Prime 163621 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 3, 3, 3, 5, 101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_101]
  · decide +kernel
  · decide +kernel
private lemma prime_164057 : Nat.Prime 164057 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 20507] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_20507]
  · decide +kernel
  · decide +kernel
private lemma prime_169007 : Nat.Prime 169007 := by
  apply lucas_fast (a:=5) 18 [2, 84503] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_84503]
  · decide +kernel
  · decide +kernel
private lemma prime_170141 : Nat.Prime 170141 := by
  apply lucas_fast (a:=2) 18 [2, 2, 5, 47, 181] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_47, prime_181]
  · decide +kernel
  · decide +kernel
private lemma prime_171167 : Nat.Prime 171167 := by
  apply lucas_fast (a:=5) 18 [2, 23, 61, 61] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_23, prime_61]
  · decide +kernel
  · decide +kernel
private lemma prime_171401 : Nat.Prime 171401 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 5, 5, 857] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_857]
  · decide +kernel
  · decide +kernel
private lemma prime_173861 : Nat.Prime 173861 := by
  apply lucas_fast (a:=2) 18 [2, 2, 5, 8693] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_8693]
  · decide +kernel
  · decide +kernel
private lemma prime_175499 : Nat.Prime 175499 := by
  apply lucas_fast (a:=2) 18 [2, 47, 1867] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_47, prime_1867]
  · decide +kernel
  · decide +kernel
private lemma prime_175727 : Nat.Prime 175727 := by
  apply lucas_fast (a:=5) 18 [2, 41, 2143] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_41, prime_2143]
  · decide +kernel
  · decide +kernel
private lemma prime_176191 : Nat.Prime 176191 := by
  apply lucas_fast (a:=3) 18 [2, 3, 5, 7, 839] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_839]
  · decide +kernel
  · decide +kernel
private lemma prime_176809 : Nat.Prime 176809 := by
  apply lucas_fast (a:=7) 18 [2, 2, 2, 3, 53, 139] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_53, prime_139]
  · decide +kernel
  · decide +kernel
private lemma prime_177739 : Nat.Prime 177739 := by
  apply lucas_fast (a:=3) 18 [2, 3, 11, 2693] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_2693]
  · decide +kernel
  · decide +kernel
private lemma prime_178249 : Nat.Prime 178249 := by
  apply lucas_fast (a:=13) 18 [2, 2, 2, 3, 7, 1061] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_1061]
  · decide +kernel
  · decide +kernel
private lemma prime_179779 : Nat.Prime 179779 := by
  apply lucas_fast (a:=2) 18 [2, 3, 19, 19, 83] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_19, prime_83]
  · decide +kernel
  · decide +kernel
private lemma prime_179917 : Nat.Prime 179917 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 11, 29, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_29, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_182627 : Nat.Prime 182627 := by
  apply lucas_fast (a:=2) 18 [2, 127, 719] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_127, prime_719]
  · decide +kernel
  · decide +kernel
private lemma prime_182711 : Nat.Prime 182711 := by
  apply lucas_fast (a:=7) 18 [2, 5, 11, 11, 151] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11, prime_151]
  · decide +kernel
  · decide +kernel
private lemma prime_183349 : Nat.Prime 183349 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 3, 11, 463] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_463]
  · decide +kernel
  · decide +kernel
private lemma prime_184231 : Nat.Prime 184231 := by
  apply lucas_fast (a:=12) 18 [2, 3, 3, 5, 23, 89] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_23, prime_89]
  · decide +kernel
  · decide +kernel
private lemma prime_186619 : Nat.Prime 186619 := by
  apply lucas_fast (a:=3) 18 [2, 3, 19, 1637] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_19, prime_1637]
  · decide +kernel
  · decide +kernel
private lemma prime_188291 : Nat.Prime 188291 := by
  apply lucas_fast (a:=2) 18 [2, 5, 19, 991] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_19, prime_991]
  · decide +kernel
  · decide +kernel
private lemma prime_189041 : Nat.Prime 189041 := by
  apply lucas_fast (a:=6) 18 [2, 2, 2, 2, 5, 17, 139] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_17, prime_139]
  · decide +kernel
  · decide +kernel
private lemma prime_190909 : Nat.Prime 190909 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 3, 5303] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5303]
  · decide +kernel
  · decide +kernel
private lemma prime_191861 : Nat.Prime 191861 := by
  apply lucas_fast (a:=3) 18 [2, 2, 5, 53, 181] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_53, prime_181]
  · decide +kernel
  · decide +kernel
private lemma prime_192191 : Nat.Prime 192191 := by
  apply lucas_fast (a:=17) 18 [2, 5, 19219] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_19219]
  · decide +kernel
  · decide +kernel
private lemma prime_192407 : Nat.Prime 192407 := by
  apply lucas_fast (a:=5) 18 [2, 17, 5659] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_5659]
  · decide +kernel
  · decide +kernel
private lemma prime_193093 : Nat.Prime 193093 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 16091] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_16091]
  · decide +kernel
  · decide +kernel
private lemma prime_193607 : Nat.Prime 193607 := by
  apply lucas_fast (a:=5) 18 [2, 7, 13829] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_13829]
  · decide +kernel
  · decide +kernel
private lemma prime_193741 : Nat.Prime 193741 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 5, 3229] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_3229]
  · decide +kernel
  · decide +kernel
private lemma prime_193871 : Nat.Prime 193871 := by
  apply lucas_fast (a:=13) 18 [2, 5, 19387] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_19387]
  · decide +kernel
  · decide +kernel
private lemma prime_197269 : Nat.Prime 197269 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 17, 967] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17, prime_967]
  · decide +kernel
  · decide +kernel
private lemma prime_197551 : Nat.Prime 197551 := by
  apply lucas_fast (a:=7) 18 [2, 3, 3, 5, 5, 439] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_439]
  · decide +kernel
  · decide +kernel
private lemma prime_202357 : Nat.Prime 202357 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 3, 7, 11, 73] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_11, prime_73]
  · decide +kernel
  · decide +kernel
private lemma prime_207113 : Nat.Prime 207113 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 25889] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_25889]
  · decide +kernel
  · decide +kernel
private lemma prime_207709 : Nat.Prime 207709 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 19, 911] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_19, prime_911]
  · decide +kernel
  · decide +kernel
private lemma prime_207931 : Nat.Prime 207931 := by
  apply lucas_fast (a:=10) 18 [2, 3, 5, 29, 239] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_29, prime_239]
  · decide +kernel
  · decide +kernel
private lemma prime_208469 : Nat.Prime 208469 := by
  apply lucas_fast (a:=2) 18 [2, 2, 13, 19, 211] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_19, prime_211]
  · decide +kernel
  · decide +kernel
private lemma prime_209359 : Nat.Prime 209359 := by
  apply lucas_fast (a:=6) 18 [2, 3, 3, 3, 3877] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_3877]
  · decide +kernel
  · decide +kernel
private lemma prime_213751 : Nat.Prime 213751 := by
  apply lucas_fast (a:=3) 18 [2, 3, 3, 5, 5, 5, 5, 19] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_19]
  · decide +kernel
  · decide +kernel
private lemma prime_214219 : Nat.Prime 214219 := by
  apply lucas_fast (a:=2) 18 [2, 3, 3, 3, 3967] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_3967]
  · decide +kernel
  · decide +kernel
private lemma prime_214639 : Nat.Prime 214639 := by
  apply lucas_fast (a:=3) 18 [2, 3, 83, 431] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_83, prime_431]
  · decide +kernel
  · decide +kernel
private lemma prime_218989 : Nat.Prime 218989 := by
  apply lucas_fast (a:=14) 18 [2, 2, 3, 3, 7, 11, 79] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_11, prime_79]
  · decide +kernel
  · decide +kernel
private lemma prime_219019 : Nat.Prime 219019 := by
  apply lucas_fast (a:=2) 18 [2, 3, 173, 211] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_173, prime_211]
  · decide +kernel
  · decide +kernel
private lemma prime_219979 : Nat.Prime 219979 := by
  apply lucas_fast (a:=2) 18 [2, 3, 3, 11, 11, 101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_101]
  · decide +kernel
  · decide +kernel
private lemma prime_220771 : Nat.Prime 220771 := by
  apply lucas_fast (a:=11) 18 [2, 3, 3, 5, 11, 223] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_11, prime_223]
  · decide +kernel
  · decide +kernel
private lemma prime_220903 : Nat.Prime 220903 := by
  apply lucas_fast (a:=3) 18 [2, 3, 11, 3347] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_3347]
  · decide +kernel
  · decide +kernel
private lemma prime_221497 : Nat.Prime 221497 := by
  apply lucas_fast (a:=5) 18 [2, 2, 2, 3, 11, 839] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_839]
  · decide +kernel
  · decide +kernel
private lemma prime_222109 : Nat.Prime 222109 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 83, 223] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_83, prime_223]
  · decide +kernel
  · decide +kernel
private lemma prime_222619 : Nat.Prime 222619 := by
  apply lucas_fast (a:=2) 18 [2, 3, 11, 3373] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_3373]
  · decide +kernel
  · decide +kernel
private lemma prime_224863 : Nat.Prime 224863 := by
  apply lucas_fast (a:=3) 18 [2, 3, 11, 3407] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_3407]
  · decide +kernel
  · decide +kernel
private lemma prime_227131 : Nat.Prime 227131 := by
  apply lucas_fast (a:=3) 18 [2, 3, 5, 67, 113] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_67, prime_113]
  · decide +kernel
  · decide +kernel
private lemma prime_231289 : Nat.Prime 231289 := by
  apply lucas_fast (a:=13) 18 [2, 2, 2, 3, 23, 419] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23, prime_419]
  · decide +kernel
  · decide +kernel
private lemma prime_234571 : Nat.Prime 234571 := by
  apply lucas_fast (a:=3) 18 [2, 3, 5, 7, 1117] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_1117]
  · decide +kernel
  · decide +kernel
private lemma prime_235489 : Nat.Prime 235489 := by
  apply lucas_fast (a:=13) 18 [2, 2, 2, 2, 2, 3, 11, 223] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_223]
  · decide +kernel
  · decide +kernel
private lemma prime_237409 : Nat.Prime 237409 := by
  apply lucas_fast (a:=11) 18 [2, 2, 2, 2, 2, 3, 2473] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2473]
  · decide +kernel
  · decide +kernel
private lemma prime_237619 : Nat.Prime 237619 := by
  apply lucas_fast (a:=7) 18 [2, 3, 3, 43, 307] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_43, prime_307]
  · decide +kernel
  · decide +kernel
private lemma prime_238151 : Nat.Prime 238151 := by
  apply lucas_fast (a:=7) 18 [2, 5, 5, 11, 433] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11, prime_433]
  · decide +kernel
  · decide +kernel
private lemma prime_238369 : Nat.Prime 238369 := by
  apply lucas_fast (a:=11) 18 [2, 2, 2, 2, 2, 3, 13, 191] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_191]
  · decide +kernel
  · decide +kernel
private lemma prime_240049 : Nat.Prime 240049 := by
  apply lucas_fast (a:=7) 18 [2, 2, 2, 2, 3, 3, 1667] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1667]
  · decide +kernel
  · decide +kernel
private lemma prime_244589 : Nat.Prime 244589 := by
  apply lucas_fast (a:=2) 18 [2, 2, 47, 1301] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_47, prime_1301]
  · decide +kernel
  · decide +kernel
private lemma prime_245629 : Nat.Prime 245629 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 3, 6823] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_6823]
  · decide +kernel
  · decide +kernel
private lemma prime_248869 : Nat.Prime 248869 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 3, 31, 223] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_31, prime_223]
  · decide +kernel
  · decide +kernel
private lemma prime_256643 : Nat.Prime 256643 := by
  apply lucas_fast (a:=2) 18 [2, 128321] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_128321]
  · decide +kernel
  · decide +kernel
private lemma prime_257713 : Nat.Prime 257713 := by
  apply lucas_fast (a:=5) 18 [2, 2, 2, 2, 3, 7, 13, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_13, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_258127 : Nat.Prime 258127 := by
  apply lucas_fast (a:=5) 18 [2, 3, 11, 3911] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_3911]
  · decide +kernel
  · decide +kernel
private lemma prime_260213 : Nat.Prime 260213 := by
  apply lucas_fast (a:=2) 18 [2, 2, 65053] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_65053]
  · decide +kernel
  · decide +kernel
private lemma prime_261101 : Nat.Prime 261101 := by
  apply lucas_fast (a:=10) 18 [2, 2, 5, 5, 7, 373] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_373]
  · decide +kernel
  · decide +kernel
private lemma prime_261379 : Nat.Prime 261379 := by
  apply lucas_fast (a:=2) 18 [2, 3, 3, 13, 1117] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_1117]
  · decide +kernel
  · decide +kernel
private lemma prime_266993 : Nat.Prime 266993 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 2, 11, 37, 41] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_37, prime_41]
  · decide +kernel
  · decide +kernel
private lemma prime_271097 : Nat.Prime 271097 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 7, 47, 103] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_47, prime_103]
  · decide +kernel
  · decide +kernel
private lemma prime_275573 : Nat.Prime 275573 := by
  apply lucas_fast (a:=2) 19 [2, 2, 11, 6263] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_6263]
  · decide +kernel
  · decide +kernel
private lemma prime_278809 : Nat.Prime 278809 := by
  apply lucas_fast (a:=13) 19 [2, 2, 2, 3, 11617] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11617]
  · decide +kernel
  · decide +kernel
private lemma prime_280253 : Nat.Prime 280253 := by
  apply lucas_fast (a:=2) 19 [2, 2, 7, 10009] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_10009]
  · decide +kernel
  · decide +kernel
private lemma prime_281273 : Nat.Prime 281273 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 35159] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_35159]
  · decide +kernel
  · decide +kernel
private lemma prime_288413 : Nat.Prime 288413 := by
  apply lucas_fast (a:=2) 19 [2, 2, 72103] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_72103]
  · decide +kernel
  · decide +kernel
private lemma prime_289193 : Nat.Prime 289193 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 37, 977] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37, prime_977]
  · decide +kernel
  · decide +kernel
private lemma prime_289603 : Nat.Prime 289603 := by
  apply lucas_fast (a:=2) 19 [2, 3, 3, 3, 31, 173] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_31, prime_173]
  · decide +kernel
  · decide +kernel
private lemma prime_290963 : Nat.Prime 290963 := by
  apply lucas_fast (a:=2) 19 [2, 7, 7, 2969] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_2969]
  · decide +kernel
  · decide +kernel
private lemma prime_291983 : Nat.Prime 291983 := by
  apply lucas_fast (a:=5) 19 [2, 145991] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_145991]
  · decide +kernel
  · decide +kernel
private lemma prime_296213 : Nat.Prime 296213 := by
  apply lucas_fast (a:=2) 19 [2, 2, 7, 71, 149] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_71, prime_149]
  · decide +kernel
  · decide +kernel
private lemma prime_297779 : Nat.Prime 297779 := by
  apply lucas_fast (a:=2) 19 [2, 13, 13, 881] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_881]
  · decide +kernel
  · decide +kernel
private lemma prime_298283 : Nat.Prime 298283 := by
  apply lucas_fast (a:=5) 19 [2, 17, 31, 283] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_31, prime_283]
  · decide +kernel
  · decide +kernel
private lemma prime_298307 : Nat.Prime 298307 := by
  apply lucas_fast (a:=2) 19 [2, 149153] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_149153]
  · decide +kernel
  · decide +kernel
private lemma prime_302189 : Nat.Prime 302189 := by
  apply lucas_fast (a:=2) 19 [2, 2, 31, 2437] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_31, prime_2437]
  · decide +kernel
  · decide +kernel
private lemma prime_302459 : Nat.Prime 302459 := by
  apply lucas_fast (a:=10) 19 [2, 13, 11633] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_11633]
  · decide +kernel
  · decide +kernel
private lemma prime_303713 : Nat.Prime 303713 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 2, 2, 9491] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_9491]
  · decide +kernel
  · decide +kernel
private lemma prime_304193 : Nat.Prime 304193 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 2, 2, 2, 7, 7, 97] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_97]
  · decide +kernel
  · decide +kernel
private lemma prime_308303 : Nat.Prime 308303 := by
  apply lucas_fast (a:=5) 19 [2, 139, 1109] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_139, prime_1109]
  · decide +kernel
  · decide +kernel
private lemma prime_308573 : Nat.Prime 308573 := by
  apply lucas_fast (a:=2) 19 [2, 2, 11, 7013] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_7013]
  · decide +kernel
  · decide +kernel
private lemma prime_312773 : Nat.Prime 312773 := by
  apply lucas_fast (a:=2) 19 [2, 2, 78193] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_78193]
  · decide +kernel
  · decide +kernel
private lemma prime_315599 : Nat.Prime 315599 := by
  apply lucas_fast (a:=7) 19 [2, 157799] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_157799]
  · decide +kernel
  · decide +kernel
private lemma prime_315803 : Nat.Prime 315803 := by
  apply lucas_fast (a:=2) 19 [2, 157901] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_157901]
  · decide +kernel
  · decide +kernel
private lemma prime_317003 : Nat.Prime 317003 := by
  apply lucas_fast (a:=5) 19 [2, 7, 22643] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_22643]
  · decide +kernel
  · decide +kernel
private lemma prime_318023 : Nat.Prime 318023 := by
  apply lucas_fast (a:=10) 19 [2, 19, 8369] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_8369]
  · decide +kernel
  · decide +kernel
private lemma prime_321193 : Nat.Prime 321193 := by
  apply lucas_fast (a:=5) 19 [2, 2, 2, 3, 3, 3, 1487] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1487]
  · decide +kernel
  · decide +kernel
private lemma prime_322559 : Nat.Prime 322559 := by
  apply lucas_fast (a:=29) 19 [2, 17, 53, 179] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_53, prime_179]
  · decide +kernel
  · decide +kernel
private lemma prime_323467 : Nat.Prime 323467 := by
  apply lucas_fast (a:=2) 19 [2, 3, 11, 13, 13, 29] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_13, prime_29]
  · decide +kernel
  · decide +kernel
private lemma prime_323903 : Nat.Prime 323903 := by
  apply lucas_fast (a:=5) 19 [2, 71, 2281] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_71, prime_2281]
  · decide +kernel
  · decide +kernel
private lemma prime_324113 : Nat.Prime 324113 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 2, 47, 431] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_47, prime_431]
  · decide +kernel
  · decide +kernel
private lemma prime_325463 : Nat.Prime 325463 := by
  apply lucas_fast (a:=5) 19 [2, 162731] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_162731]
  · decide +kernel
  · decide +kernel
private lemma prime_328891 : Nat.Prime 328891 := by
  apply lucas_fast (a:=2) 19 [2, 3, 5, 19, 577] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_19, prime_577]
  · decide +kernel
  · decide +kernel
private lemma prime_330233 : Nat.Prime 330233 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 7, 5897] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_5897]
  · decide +kernel
  · decide +kernel
private lemma prime_342803 : Nat.Prime 342803 := by
  apply lucas_fast (a:=2) 19 [2, 171401] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_171401]
  · decide +kernel
  · decide +kernel
private lemma prime_346961 : Nat.Prime 346961 := by
  apply lucas_fast (a:=6) 19 [2, 2, 2, 2, 5, 4337] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_4337]
  · decide +kernel
  · decide +kernel
private lemma prime_348083 : Nat.Prime 348083 := by
  apply lucas_fast (a:=2) 19 [2, 7, 23, 23, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_23, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_348587 : Nat.Prime 348587 := by
  apply lucas_fast (a:=2) 19 [2, 7, 7, 3557] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_3557]
  · decide +kernel
  · decide +kernel
private lemma prime_352909 : Nat.Prime 352909 := by
  apply lucas_fast (a:=2) 19 [2, 2, 3, 3, 9803] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_9803]
  · decide +kernel
  · decide +kernel
private lemma prime_354353 : Nat.Prime 354353 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 2, 22147] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_22147]
  · decide +kernel
  · decide +kernel
private lemma prime_354743 : Nat.Prime 354743 := by
  apply lucas_fast (a:=5) 19 [2, 83, 2137] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_83, prime_2137]
  · decide +kernel
  · decide +kernel
private lemma prime_354971 : Nat.Prime 354971 := by
  apply lucas_fast (a:=2) 19 [2, 5, 7, 11, 461] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_11, prime_461]
  · decide +kernel
  · decide +kernel
private lemma prime_354983 : Nat.Prime 354983 := by
  apply lucas_fast (a:=5) 19 [2, 23, 7717] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_23, prime_7717]
  · decide +kernel
  · decide +kernel
private lemma prime_356819 : Nat.Prime 356819 := by
  apply lucas_fast (a:=2) 19 [2, 7, 7, 11, 331] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_11, prime_331]
  · decide +kernel
  · decide +kernel
private lemma prime_358243 : Nat.Prime 358243 := by
  apply lucas_fast (a:=2) 19 [2, 3, 59707] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_59707]
  · decide +kernel
  · decide +kernel
private lemma prime_360863 : Nat.Prime 360863 := by
  apply lucas_fast (a:=5) 19 [2, 67, 2693] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_67, prime_2693]
  · decide +kernel
  · decide +kernel
private lemma prime_362093 : Nat.Prime 362093 := by
  apply lucas_fast (a:=2) 19 [2, 2, 90523] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_90523]
  · decide +kernel
  · decide +kernel
private lemma prime_364607 : Nat.Prime 364607 := by
  apply lucas_fast (a:=5) 19 [2, 11, 16573] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_16573]
  · decide +kernel
  · decide +kernel
private lemma prime_365423 : Nat.Prime 365423 := by
  apply lucas_fast (a:=5) 19 [2, 182711] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_182711]
  · decide +kernel
  · decide +kernel
private lemma prime_365933 : Nat.Prime 365933 := by
  apply lucas_fast (a:=2) 19 [2, 2, 7, 7, 1867] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_1867]
  · decide +kernel
  · decide +kernel
private lemma prime_368129 : Nat.Prime 368129 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 719] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_719]
  · decide +kernel
  · decide +kernel
private lemma prime_368323 : Nat.Prime 368323 := by
  apply lucas_fast (a:=2) 19 [2, 3, 17, 23, 157] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_17, prime_23, prime_157]
  · decide +kernel
  · decide +kernel
private lemma prime_369293 : Nat.Prime 369293 := by
  apply lucas_fast (a:=2) 19 [2, 2, 7, 11, 11, 109] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_11, prime_109]
  · decide +kernel
  · decide +kernel
private lemma prime_372293 : Nat.Prime 372293 := by
  apply lucas_fast (a:=2) 19 [2, 2, 163, 571] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_163, prime_571]
  · decide +kernel
  · decide +kernel
private lemma prime_372803 : Nat.Prime 372803 := by
  apply lucas_fast (a:=2) 19 [2, 53, 3517] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_53, prime_3517]
  · decide +kernel
  · decide +kernel
private lemma prime_374123 : Nat.Prime 374123 := by
  apply lucas_fast (a:=6) 19 [2, 7, 26723] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_26723]
  · decide +kernel
  · decide +kernel
private lemma prime_375113 : Nat.Prime 375113 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 46889] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_46889]
  · decide +kernel
  · decide +kernel
private lemma prime_375773 : Nat.Prime 375773 := by
  apply lucas_fast (a:=2) 19 [2, 2, 37, 2539] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37, prime_2539]
  · decide +kernel
  · decide +kernel
private lemma prime_376583 : Nat.Prime 376583 := by
  apply lucas_fast (a:=5) 19 [2, 188291] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_188291]
  · decide +kernel
  · decide +kernel
private lemma prime_378083 : Nat.Prime 378083 := by
  apply lucas_fast (a:=2) 19 [2, 189041] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_189041]
  · decide +kernel
  · decide +kernel
private lemma prime_382267 : Nat.Prime 382267 := by
  apply lucas_fast (a:=3) 19 [2, 3, 3, 3, 7079] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7079]
  · decide +kernel
  · decide +kernel
private lemma prime_382661 : Nat.Prime 382661 := by
  apply lucas_fast (a:=2) 19 [2, 2, 5, 19, 19, 53] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_19, prime_53]
  · decide +kernel
  · decide +kernel
private lemma prime_383417 : Nat.Prime 383417 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 11, 4357] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_4357]
  · decide +kernel
  · decide +kernel
private lemma prime_383723 : Nat.Prime 383723 := by
  apply lucas_fast (a:=2) 19 [2, 191861] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_191861]
  · decide +kernel
  · decide +kernel
private lemma prime_384383 : Nat.Prime 384383 := by
  apply lucas_fast (a:=5) 19 [2, 192191] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_192191]
  · decide +kernel
  · decide +kernel
private lemma prime_387077 : Nat.Prime 387077 := by
  apply lucas_fast (a:=2) 19 [2, 2, 96769] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_96769]
  · decide +kernel
  · decide +kernel
private lemma prime_387743 : Nat.Prime 387743 := by
  apply lucas_fast (a:=5) 19 [2, 193871] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_193871]
  · decide +kernel
  · decide +kernel
private lemma prime_388673 : Nat.Prime 388673 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 2, 2, 2, 6073] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_6073]
  · decide +kernel
  · decide +kernel
private lemma prime_389911 : Nat.Prime 389911 := by
  apply lucas_fast (a:=3) 19 [2, 3, 5, 41, 317] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_41, prime_317]
  · decide +kernel
  · decide +kernel
private lemma prime_392963 : Nat.Prime 392963 := by
  apply lucas_fast (a:=2) 19 [2, 61, 3221] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_61, prime_3221]
  · decide +kernel
  · decide +kernel
private lemma prime_447439 : Nat.Prime 447439 := by
  apply lucas_fast (a:=6) 19 [2, 3, 74573] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_74573]
  · decide +kernel
  · decide +kernel
private lemma prime_450643 : Nat.Prime 450643 := by
  apply lucas_fast (a:=3) 19 [2, 3, 19, 59, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_19, prime_59, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_486797 : Nat.Prime 486797 := by
  apply lucas_fast (a:=2) 19 [2, 2, 131, 929] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_131, prime_929]
  · decide +kernel
  · decide +kernel
private lemma prime_489179 : Nat.Prime 489179 := by
  apply lucas_fast (a:=2) 19 [2, 244589] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_244589]
  · decide +kernel
  · decide +kernel
private lemma prime_509867 : Nat.Prime 509867 := by
  apply lucas_fast (a:=2) 19 [2, 7, 79, 461] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_79, prime_461]
  · decide +kernel
  · decide +kernel
private lemma prime_539129 : Nat.Prime 539129 := by
  apply lucas_fast (a:=3) 20 [2, 2, 2, 67391] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_67391]
  · decide +kernel
  · decide +kernel
private lemma prime_543929 : Nat.Prime 543929 := by
  apply lucas_fast (a:=3) 20 [2, 2, 2, 7, 11, 883] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_11, prime_883]
  · decide +kernel
  · decide +kernel
private lemma prime_563561 : Nat.Prime 563561 := by
  apply lucas_fast (a:=3) 20 [2, 2, 2, 5, 73, 193] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_73, prime_193]
  · decide +kernel
  · decide +kernel
private lemma prime_564229 : Nat.Prime 564229 := by
  apply lucas_fast (a:=2) 20 [2, 2, 3, 3, 7, 2239] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_2239]
  · decide +kernel
  · decide +kernel
private lemma prime_566821 : Nat.Prime 566821 := by
  apply lucas_fast (a:=2) 20 [2, 2, 3, 3, 5, 47, 67] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_47, prime_67]
  · decide +kernel
  · decide +kernel
private lemma prime_583147 : Nat.Prime 583147 := by
  apply lucas_fast (a:=2) 20 [2, 3, 3, 3, 10799] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_10799]
  · decide +kernel
  · decide +kernel
private lemma prime_586801 : Nat.Prime 586801 := by
  apply lucas_fast (a:=7) 20 [2, 2, 2, 2, 3, 3, 5, 5, 163] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_163]
  · decide +kernel
  · decide +kernel
private lemma prime_612407 : Nat.Prime 612407 := by
  apply lucas_fast (a:=5) 20 [2, 43, 7121] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_43, prime_7121]
  · decide +kernel
  · decide +kernel
private lemma prime_614849 : Nat.Prime 614849 := by
  apply lucas_fast (a:=3) 20 [2, 2, 2, 2, 2, 2, 13, 739] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_739]
  · decide +kernel
  · decide +kernel
private lemma prime_616171 : Nat.Prime 616171 := by
  apply lucas_fast (a:=3) 20 [2, 3, 5, 19, 23, 47] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_19, prime_23, prime_47]
  · decide +kernel
  · decide +kernel
private lemma prime_620999 : Nat.Prime 620999 := by
  apply lucas_fast (a:=7) 20 [2, 7, 44357] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_44357]
  · decide +kernel
  · decide +kernel
private lemma prime_632609 : Nat.Prime 632609 := by
  apply lucas_fast (a:=3) 20 [2, 2, 2, 2, 2, 53, 373] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_53, prime_373]
  · decide +kernel
  · decide +kernel
private lemma prime_632941 : Nat.Prime 632941 := by
  apply lucas_fast (a:=2) 20 [2, 2, 3, 5, 7, 11, 137] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_11, prime_137]
  · decide +kernel
  · decide +kernel
private lemma prime_637831 : Nat.Prime 637831 := by
  apply lucas_fast (a:=3) 20 [2, 3, 3, 5, 19, 373] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_19, prime_373]
  · decide +kernel
  · decide +kernel
private lemma prime_638527 : Nat.Prime 638527 := by
  apply lucas_fast (a:=3) 20 [2, 3, 7, 23, 661] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_23, prime_661]
  · decide +kernel
  · decide +kernel
private lemma prime_638587 : Nat.Prime 638587 := by
  apply lucas_fast (a:=2) 20 [2, 3, 3, 13, 2729] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_2729]
  · decide +kernel
  · decide +kernel
private lemma prime_646927 : Nat.Prime 646927 := by
  apply lucas_fast (a:=5) 20 [2, 3, 7, 73, 211] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_73, prime_211]
  · decide +kernel
  · decide +kernel
private lemma prime_653707 : Nat.Prime 653707 := by
  apply lucas_fast (a:=2) 20 [2, 3, 3, 23, 1579] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23, prime_1579]
  · decide +kernel
  · decide +kernel
private lemma prime_731933 : Nat.Prime 731933 := by
  apply lucas_fast (a:=2) 20 [2, 2, 41, 4463] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_41, prime_4463]
  · decide +kernel
  · decide +kernel
private lemma prime_845969 : Nat.Prime 845969 := by
  apply lucas_fast (a:=3) 20 [2, 2, 2, 2, 37, 1429] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37, prime_1429]
  · decide +kernel
  · decide +kernel
private lemma prime_894109 : Nat.Prime 894109 := by
  apply lucas_fast (a:=6) 20 [2, 2, 3, 74509] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_74509]
  · decide +kernel
  · decide +kernel
private lemma prime_1052563 : Nat.Prime 1052563 := by
  apply lucas_fast (a:=2) 21 [2, 3, 7, 19, 1319] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_19, prime_1319]
  · decide +kernel
  · decide +kernel
private lemma prime_1054363 : Nat.Prime 1054363 := by
  apply lucas_fast (a:=3) 21 [2, 3, 175727] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_175727]
  · decide +kernel
  · decide +kernel
private lemma prime_1063319 : Nat.Prime 1063319 := by
  apply lucas_fast (a:=11) 21 [2, 73, 7283] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_73, prime_7283]
  · decide +kernel
  · decide +kernel
private lemma prime_1070411 : Nat.Prime 1070411 := by
  apply lucas_fast (a:=2) 21 [2, 5, 11, 37, 263] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11, prime_37, prime_263]
  · decide +kernel
  · decide +kernel
private lemma prime_1071337 : Nat.Prime 1071337 := by
  apply lucas_fast (a:=5) 21 [2, 2, 2, 3, 7, 7, 911] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_911]
  · decide +kernel
  · decide +kernel
private lemma prime_1083497 : Nat.Prime 1083497 := by
  apply lucas_fast (a:=3) 21 [2, 2, 2, 167, 811] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_167, prime_811]
  · decide +kernel
  · decide +kernel
private lemma prime_1084267 : Nat.Prime 1084267 := by
  apply lucas_fast (a:=3) 21 [2, 3, 3, 3, 3, 3, 23, 97] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23, prime_97]
  · decide +kernel
  · decide +kernel
private lemma prime_1095229 : Nat.Prime 1095229 := by
  apply lucas_fast (a:=6) 21 [2, 2, 3, 3, 3, 10141] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_10141]
  · decide +kernel
  · decide +kernel
private lemma prime_1097539 : Nat.Prime 1097539 := by
  apply lucas_fast (a:=2) 21 [2, 3, 13, 14071] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_14071]
  · decide +kernel
  · decide +kernel
private lemma prime_1104791 : Nat.Prime 1104791 := by
  apply lucas_fast (a:=7) 21 [2, 5, 110479] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_110479]
  · decide +kernel
  · decide +kernel
private lemma prime_1110727 : Nat.Prime 1110727 := by
  apply lucas_fast (a:=5) 21 [2, 3, 3, 3, 67, 307] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_67, prime_307]
  · decide +kernel
  · decide +kernel
private lemma prime_1114577 : Nat.Prime 1114577 := by
  apply lucas_fast (a:=3) 21 [2, 2, 2, 2, 69661] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_69661]
  · decide +kernel
  · decide +kernel
private lemma prime_1115237 : Nat.Prime 1115237 := by
  apply lucas_fast (a:=2) 21 [2, 2, 278809] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_278809]
  · decide +kernel
  · decide +kernel
private lemma prime_1125857 : Nat.Prime 1125857 := by
  apply lucas_fast (a:=3) 21 [2, 2, 2, 2, 2, 151, 233] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_151, prime_233]
  · decide +kernel
  · decide +kernel
private lemma prime_1141871 : Nat.Prime 1141871 := by
  apply lucas_fast (a:=11) 21 [2, 5, 89, 1283] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_89, prime_1283]
  · decide +kernel
  · decide +kernel
private lemma prime_1145537 : Nat.Prime 1145537 := by
  apply lucas_fast (a:=3) 21 [2, 2, 2, 2, 2, 2, 7, 2557] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_2557]
  · decide +kernel
  · decide +kernel
private lemma prime_1174049 : Nat.Prime 1174049 := by
  apply lucas_fast (a:=3) 21 [2, 2, 2, 2, 2, 19, 1931] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_1931]
  · decide +kernel
  · decide +kernel
private lemma prime_1179467 : Nat.Prime 1179467 := by
  apply lucas_fast (a:=2) 21 [2, 277, 2129] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_277, prime_2129]
  · decide +kernel
  · decide +kernel
private lemma prime_1242827 : Nat.Prime 1242827 := by
  apply lucas_fast (a:=2) 21 [2, 13, 13, 3677] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_3677]
  · decide +kernel
  · decide +kernel
private lemma prime_1454953 : Nat.Prime 1454953 := by
  apply lucas_fast (a:=10) 21 [2, 2, 2, 3, 60623] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_60623]
  · decide +kernel
  · decide +kernel
private lemma prime_1657021 : Nat.Prime 1657021 := by
  apply lucas_fast (a:=2) 21 [2, 2, 3, 5, 27617] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_27617]
  · decide +kernel
  · decide +kernel
private lemma prime_1864801 : Nat.Prime 1864801 := by
  apply lucas_fast (a:=17) 21 [2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 37] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_37]
  · decide +kernel
  · decide +kernel
private lemma prime_1870723 : Nat.Prime 1870723 := by
  apply lucas_fast (a:=3) 21 [2, 3, 3, 3, 7, 7, 7, 101] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_101]
  · decide +kernel
  · decide +kernel
private lemma prime_1890793 : Nat.Prime 1890793 := by
  apply lucas_fast (a:=13) 21 [2, 2, 2, 3, 3, 26261] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_26261]
  · decide +kernel
  · decide +kernel
private lemma prime_2105119 : Nat.Prime 2105119 := by
  apply lucas_fast (a:=6) 22 [2, 3, 3, 107, 1093] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_107, prime_1093]
  · decide +kernel
  · decide +kernel
private lemma prime_2121011 : Nat.Prime 2121011 := by
  apply lucas_fast (a:=6) 22 [2, 5, 113, 1877] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_113, prime_1877]
  · decide +kernel
  · decide +kernel
private lemma prime_2124319 : Nat.Prime 2124319 := by
  apply lucas_fast (a:=3) 22 [2, 3, 7, 37, 1367] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_37, prime_1367]
  · decide +kernel
  · decide +kernel
private lemma prime_2125009 : Nat.Prime 2125009 := by
  apply lucas_fast (a:=7) 22 [2, 2, 2, 2, 3, 3, 3, 4919] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_4919]
  · decide +kernel
  · decide +kernel
private lemma prime_2126639 : Nat.Prime 2126639 := by
  apply lucas_fast (a:=7) 22 [2, 1063319] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1063319]
  · decide +kernel
  · decide +kernel
private lemma prime_2140823 : Nat.Prime 2140823 := by
  apply lucas_fast (a:=5) 22 [2, 1070411] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1070411]
  · decide +kernel
  · decide +kernel
private lemma prime_2141749 : Nat.Prime 2141749 := by
  apply lucas_fast (a:=6) 22 [2, 2, 3, 3, 3, 7, 2833] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_2833]
  · decide +kernel
  · decide +kernel
private lemma prime_2150411 : Nat.Prime 2150411 := by
  apply lucas_fast (a:=2) 22 [2, 5, 359, 599] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_359, prime_599]
  · decide +kernel
  · decide +kernel
private lemma prime_2153059 : Nat.Prime 2153059 := by
  apply lucas_fast (a:=2) 22 [2, 3, 229, 1567] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_229, prime_1567]
  · decide +kernel
  · decide +kernel
private lemma prime_2159329 : Nat.Prime 2159329 := by
  apply lucas_fast (a:=11) 22 [2, 2, 2, 2, 2, 3, 83, 271] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_83, prime_271]
  · decide +kernel
  · decide +kernel
private lemma prime_2161301 : Nat.Prime 2161301 := by
  apply lucas_fast (a:=2) 22 [2, 2, 5, 5, 21613] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_21613]
  · decide +kernel
  · decide +kernel
private lemma prime_2165929 : Nat.Prime 2165929 := by
  apply lucas_fast (a:=7) 22 [2, 2, 2, 3, 90247] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_90247]
  · decide +kernel
  · decide +kernel
private lemma prime_2172559 : Nat.Prime 2172559 := by
  apply lucas_fast (a:=3) 22 [2, 3, 362093] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_362093]
  · decide +kernel
  · decide +kernel
private lemma prime_2172949 : Nat.Prime 2172949 := by
  apply lucas_fast (a:=10) 22 [2, 2, 3, 23, 7873] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23, prime_7873]
  · decide +kernel
  · decide +kernel
private lemma prime_2176939 : Nat.Prime 2176939 := by
  apply lucas_fast (a:=2) 22 [2, 3, 3, 120941] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_120941]
  · decide +kernel
  · decide +kernel
private lemma prime_2178271 : Nat.Prime 2178271 := by
  apply lucas_fast (a:=3) 22 [2, 3, 3, 5, 24203] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_24203]
  · decide +kernel
  · decide +kernel
private lemma prime_2181889 : Nat.Prime 2181889 := by
  apply lucas_fast (a:=7) 22 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 947] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_947]
  · decide +kernel
  · decide +kernel
private lemma prime_2182703 : Nat.Prime 2182703 := by
  apply lucas_fast (a:=5) 22 [2, 61, 17891] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_61, prime_17891]
  · decide +kernel
  · decide +kernel
private lemma prime_2190031 : Nat.Prime 2190031 := by
  apply lucas_fast (a:=6) 22 [2, 3, 5, 37, 1973] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_37, prime_1973]
  · decide +kernel
  · decide +kernel
private lemma prime_2190499 : Nat.Prime 2190499 := by
  apply lucas_fast (a:=2) 22 [2, 3, 67, 5449] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_67, prime_5449]
  · decide +kernel
  · decide +kernel
private lemma prime_2193259 : Nat.Prime 2193259 := by
  apply lucas_fast (a:=2) 22 [2, 3, 43, 8501] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_43, prime_8501]
  · decide +kernel
  · decide +kernel
private lemma prime_2193769 : Nat.Prime 2193769 := by
  apply lucas_fast (a:=11) 22 [2, 2, 2, 3, 3, 30469] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_30469]
  · decide +kernel
  · decide +kernel
private lemma prime_2196889 : Nat.Prime 2196889 := by
  apply lucas_fast (a:=11) 22 [2, 2, 2, 3, 239, 383] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_239, prime_383]
  · decide +kernel
  · decide +kernel
private lemma prime_2200459 : Nat.Prime 2200459 := by
  apply lucas_fast (a:=3) 22 [2, 3, 13, 28211] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_28211]
  · decide +kernel
  · decide +kernel
private lemma prime_2208343 : Nat.Prime 2208343 := by
  apply lucas_fast (a:=3) 22 [2, 3, 41, 47, 191] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_41, prime_47, prime_191]
  · decide +kernel
  · decide +kernel
private lemma prime_2209939 : Nat.Prime 2209939 := by
  apply lucas_fast (a:=3) 22 [2, 3, 368323] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_368323]
  · decide +kernel
  · decide +kernel
private lemma prime_2221249 : Nat.Prime 2221249 := by
  apply lucas_fast (a:=11) 22 [2, 2, 2, 2, 2, 2, 3, 23, 503] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23, prime_503]
  · decide +kernel
  · decide +kernel
private lemma prime_2222929 : Nat.Prime 2222929 := by
  apply lucas_fast (a:=13) 22 [2, 2, 2, 2, 3, 3, 43, 359] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_43, prime_359]
  · decide +kernel
  · decide +kernel
private lemma prime_2337677 : Nat.Prime 2337677 := by
  apply lucas_fast (a:=2) 22 [2, 2, 11, 53129] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_53129]
  · decide +kernel
  · decide +kernel
private lemma prime_2459909 : Nat.Prime 2459909 := by
  apply lucas_fast (a:=2) 22 [2, 2, 11, 37, 1511] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_37, prime_1511]
  · decide +kernel
  · decide +kernel
private lemma prime_3355747 : Nat.Prime 3355747 := by
  apply lucas_fast (a:=2) 22 [2, 3, 23, 24317] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_23, prime_24317]
  · decide +kernel
  · decide +kernel
private lemma prime_3576437 : Nat.Prime 3576437 := by
  apply lucas_fast (a:=2) 22 [2, 2, 894109] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_894109]
  · decide +kernel
  · decide +kernel
private lemma prime_4207883 : Nat.Prime 4207883 := by
  apply lucas_fast (a:=2) 23 [2, 7, 53, 53, 107] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_53, prime_107]
  · decide +kernel
  · decide +kernel
private lemma prime_4210253 : Nat.Prime 4210253 := by
  apply lucas_fast (a:=2) 23 [2, 2, 1052563] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1052563]
  · decide +kernel
  · decide +kernel
private lemma prime_4217453 : Nat.Prime 4217453 := by
  apply lucas_fast (a:=2) 23 [2, 2, 1054363] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1054363]
  · decide +kernel
  · decide +kernel
private lemma prime_4218563 : Nat.Prime 4218563 := by
  apply lucas_fast (a:=2) 23 [2, 1367, 1543] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1367, prime_1543]
  · decide +kernel
  · decide +kernel
private lemma prime_4223699 : Nat.Prime 4223699 := by
  apply lucas_fast (a:=2) 23 [2, 37, 57077] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37, prime_57077]
  · decide +kernel
  · decide +kernel
private lemma prime_4239761 : Nat.Prime 4239761 := by
  apply lucas_fast (a:=6) 23 [2, 2, 2, 2, 5, 7, 67, 113] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_67, prime_113]
  · decide +kernel
  · decide +kernel
private lemma prime_4242023 : Nat.Prime 4242023 := by
  apply lucas_fast (a:=5) 23 [2, 2121011] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_2121011]
  · decide +kernel
  · decide +kernel
private lemma prime_4247561 : Nat.Prime 4247561 := by
  apply lucas_fast (a:=3) 23 [2, 2, 2, 5, 106189] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_106189]
  · decide +kernel
  · decide +kernel
private lemma prime_4249793 : Nat.Prime 4249793 := by
  apply lucas_fast (a:=3) 23 [2, 2, 2, 2, 2, 2, 66403] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_66403]
  · decide +kernel
  · decide +kernel
private lemma prime_4251773 : Nat.Prime 4251773 := by
  apply lucas_fast (a:=2) 23 [2, 2, 7, 151849] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_151849]
  · decide +kernel
  · decide +kernel
private lemma prime_4262303 : Nat.Prime 4262303 := by
  apply lucas_fast (a:=5) 23 [2, 11, 193741] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_193741]
  · decide +kernel
  · decide +kernel
private lemma prime_4268543 : Nat.Prime 4268543 := by
  apply lucas_fast (a:=5) 23 [2, 37, 37, 1559] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37, prime_1559]
  · decide +kernel
  · decide +kernel
private lemma prime_4281413 : Nat.Prime 4281413 := by
  apply lucas_fast (a:=2) 23 [2, 2, 409, 2617] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_409, prime_2617]
  · decide +kernel
  · decide +kernel
private lemma prime_4282973 : Nat.Prime 4282973 := by
  apply lucas_fast (a:=2) 23 [2, 2, 37, 43, 673] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37, prime_43, prime_673]
  · decide +kernel
  · decide +kernel
private lemma prime_4285349 : Nat.Prime 4285349 := by
  apply lucas_fast (a:=2) 23 [2, 2, 1071337] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1071337]
  · decide +kernel
  · decide +kernel
private lemma prime_4294529 : Nat.Prime 4294529 := by
  apply lucas_fast (a:=6) 23 [2, 2, 2, 2, 2, 2, 2, 7, 4793] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_4793]
  · decide +kernel
  · decide +kernel
private lemma prime_4300823 : Nat.Prime 4300823 := by
  apply lucas_fast (a:=5) 23 [2, 2150411] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_2150411]
  · decide +kernel
  · decide +kernel
private lemma prime_4303763 : Nat.Prime 4303763 := by
  apply lucas_fast (a:=2) 23 [2, 79, 27239] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_79, prime_27239]
  · decide +kernel
  · decide +kernel
private lemma prime_4313033 : Nat.Prime 4313033 := by
  apply lucas_fast (a:=3) 23 [2, 2, 2, 539129] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_539129]
  · decide +kernel
  · decide +kernel
private lemma prime_4322603 : Nat.Prime 4322603 := by
  apply lucas_fast (a:=2) 23 [2, 2161301] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_2161301]
  · decide +kernel
  · decide +kernel
private lemma prime_5425477 : Nat.Prime 5425477 := by
  apply lucas_fast (a:=14) 23 [2, 2, 3, 7, 7, 9227] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_9227]
  · decide +kernel
  · decide +kernel
private lemma prime_5601503 : Nat.Prime 5601503 := by
  apply lucas_fast (a:=5) 23 [2, 41, 68311] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_41, prime_68311]
  · decide +kernel
  · decide +kernel
private lemma prime_5819813 : Nat.Prime 5819813 := by
  apply lucas_fast (a:=2) 23 [2, 2, 1454953] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1454953]
  · decide +kernel
  · decide +kernel
private lemma prime_5838331 : Nat.Prime 5838331 := by
  apply lucas_fast (a:=11) 23 [2, 3, 5, 71, 2741] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_71, prime_2741]
  · decide +kernel
  · decide +kernel
private lemma prime_5940553 : Nat.Prime 5940553 := by
  apply lucas_fast (a:=10) 23 [2, 2, 2, 3, 127, 1949] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_127, prime_1949]
  · decide +kernel
  · decide +kernel
private lemma prime_6381863 : Nat.Prime 6381863 := by
  apply lucas_fast (a:=5) 23 [2, 941, 3391] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_941, prime_3391]
  · decide +kernel
  · decide +kernel
private lemma prime_7399771 : Nat.Prime 7399771 := by
  apply lucas_fast (a:=11) 23 [2, 3, 5, 7, 167, 211] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_167, prime_211]
  · decide +kernel
  · decide +kernel
private lemma prime_7891987 : Nat.Prime 7891987 := by
  apply lucas_fast (a:=3) 23 [2, 3, 89, 14779] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_89, prime_14779]
  · decide +kernel
  · decide +kernel
private lemma prime_8418313 : Nat.Prime 8418313 := by
  apply lucas_fast (a:=5) 24 [2, 2, 2, 3, 3, 7, 16703] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_16703]
  · decide +kernel
  · decide +kernel
private lemma prime_8423153 : Nat.Prime 8423153 := by
  apply lucas_fast (a:=3) 24 [2, 2, 2, 2, 23, 47, 487] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_23, prime_47, prime_487]
  · decide +kernel
  · decide +kernel
private lemma prime_8447399 : Nat.Prime 8447399 := by
  apply lucas_fast (a:=7) 24 [2, 4223699] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_4223699]
  · decide +kernel
  · decide +kernel
private lemma prime_8460097 : Nat.Prime 8460097 := by
  apply lucas_fast (a:=5) 24 [2, 2, 2, 2, 2, 2, 3, 139, 317] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_139, prime_317]
  · decide +kernel
  · decide +kernel
private lemma prime_8464237 : Nat.Prime 8464237 := by
  apply lucas_fast (a:=6) 24 [2, 2, 3, 11, 64123] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_64123]
  · decide +kernel
  · decide +kernel
private lemma prime_8469239 : Nat.Prime 8469239 := by
  apply lucas_fast (a:=7) 24 [2, 167, 25357] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_167, prime_25357]
  · decide +kernel
  · decide +kernel
private lemma prime_8518709 : Nat.Prime 8518709 := by
  apply lucas_fast (a:=2) 24 [2, 2, 11, 193607] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_193607]
  · decide +kernel
  · decide +kernel
private lemma prime_9177607 : Nat.Prime 9177607 := by
  apply lucas_fast (a:=3) 24 [2, 3, 3, 509867] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_509867]
  · decide +kernel
  · decide +kernel
private lemma prime_9942617 : Nat.Prime 9942617 := by
  apply lucas_fast (a:=3) 24 [2, 2, 2, 1242827] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1242827]
  · decide +kernel
  · decide +kernel
private lemma prime_12763727 : Nat.Prime 12763727 := by
  apply lucas_fast (a:=5) 24 [2, 6381863] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_6381863]
  · decide +kernel
  · decide +kernel
private lemma prime_13071923 : Nat.Prime 13071923 := by
  apply lucas_fast (a:=2) 24 [2, 47, 59, 2357] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_47, prime_59, prime_2357]
  · decide +kernel
  · decide +kernel
private lemma prime_14913529 : Nat.Prime 14913529 := by
  apply lucas_fast (a:=17) 24 [2, 2, 2, 3, 7, 88771] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_88771]
  · decide +kernel
  · decide +kernel
private lemma prime_16804363 : Nat.Prime 16804363 := by
  apply lucas_fast (a:=2) 25 [2, 3, 281, 9967] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_281, prime_9967]
  · decide +kernel
  · decide +kernel
private lemma prime_16846307 : Nat.Prime 16846307 := by
  apply lucas_fast (a:=2) 25 [2, 8423153] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_8423153]
  · decide +kernel
  · decide +kernel
private lemma prime_16873721 : Nat.Prime 16873721 := by
  apply lucas_fast (a:=3) 25 [2, 2, 2, 5, 23, 18341] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_23, prime_18341]
  · decide +kernel
  · decide +kernel
private lemma prime_16877741 : Nat.Prime 16877741 := by
  apply lucas_fast (a:=7) 25 [2, 2, 5, 11, 76717] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11, prime_76717]
  · decide +kernel
  · decide +kernel
private lemma prime_16893911 : Nat.Prime 16893911 := by
  apply lucas_fast (a:=13) 25 [2, 5, 11, 109, 1409] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11, prime_109, prime_1409]
  · decide +kernel
  · decide +kernel
private lemma prime_17897839 : Nat.Prime 17897839 := by
  apply lucas_fast (a:=3) 25 [2, 3, 7, 7, 17, 3581] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_17, prime_3581]
  · decide +kernel
  · decide +kernel
private lemma prime_23050243 : Nat.Prime 23050243 := by
  apply lucas_fast (a:=2) 25 [2, 3, 3, 811, 1579] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_811, prime_1579]
  · decide +kernel
  · decide +kernel
private lemma prime_23480593 : Nat.Prime 23480593 := by
  apply lucas_fast (a:=5) 25 [2, 2, 2, 2, 3, 489179] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_489179]
  · decide +kernel
  · decide +kernel
private lemma prime_33557471 : Nat.Prime 33557471 := by
  apply lucas_fast (a:=59) 26 [2, 5, 3355747] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_3355747]
  · decide +kernel
  · decide +kernel
private lemma prime_33566419 : Nat.Prime 33566419 := by
  apply lucas_fast (a:=2) 26 [2, 3, 3, 1864801] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1864801]
  · decide +kernel
  · decide +kernel
private lemma prime_33599149 : Nat.Prime 33599149 := by
  apply lucas_fast (a:=2) 26 [2, 2, 3, 11, 331, 769] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_331, prime_769]
  · decide +kernel
  · decide +kernel
private lemma prime_33609019 : Nat.Prime 33609019 := by
  apply lucas_fast (a:=2) 26 [2, 3, 5601503] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5601503]
  · decide +kernel
  · decide +kernel
private lemma prime_33615229 : Nat.Prime 33615229 := by
  apply lucas_fast (a:=2) 26 [2, 2, 3, 1609, 1741] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1609, prime_1741]
  · decide +kernel
  · decide +kernel
private lemma prime_33634819 : Nat.Prime 33634819 := by
  apply lucas_fast (a:=2) 26 [2, 3, 3, 3, 7, 101, 881] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_101, prime_881]
  · decide +kernel
  · decide +kernel
private lemma prime_33640759 : Nat.Prime 33640759 := by
  apply lucas_fast (a:=19) 26 [2, 3, 3, 3, 3, 281, 739] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_281, prime_739]
  · decide +kernel
  · decide +kernel
private lemma prime_33650569 : Nat.Prime 33650569 := by
  apply lucas_fast (a:=11) 26 [2, 2, 2, 3, 3, 7, 179, 373] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_179, prime_373]
  · decide +kernel
  · decide +kernel
private lemma prime_33650839 : Nat.Prime 33650839 := by
  apply lucas_fast (a:=6) 26 [2, 3, 3, 13, 143807] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_143807]
  · decide +kernel
  · decide +kernel
private lemma prime_33659029 : Nat.Prime 33659029 := by
  apply lucas_fast (a:=6) 26 [2, 2, 3, 3, 13, 23, 53, 59] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_23, prime_53, prime_59]
  · decide +kernel
  · decide +kernel
private lemma prime_33665581 : Nat.Prime 33665581 := by
  apply lucas_fast (a:=7) 26 [2, 2, 3, 3, 5, 13, 14387] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_13, prime_14387]
  · decide +kernel
  · decide +kernel
private lemma prime_33666799 : Nat.Prime 33666799 := by
  apply lucas_fast (a:=6) 26 [2, 3, 11, 11, 79, 587] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_79, prime_587]
  · decide +kernel
  · decide +kernel
private lemma prime_33667099 : Nat.Prime 33667099 := by
  apply lucas_fast (a:=3) 26 [2, 3, 67, 89, 941] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_67, prime_89, prime_941]
  · decide +kernel
  · decide +kernel
private lemma prime_33673253 : Nat.Prime 33673253 := by
  apply lucas_fast (a:=2) 26 [2, 2, 8418313] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_8418313]
  · decide +kernel
  · decide +kernel
private lemma prime_33679111 : Nat.Prime 33679111 := by
  apply lucas_fast (a:=3) 26 [2, 3, 5, 569, 1973] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_569, prime_1973]
  · decide +kernel
  · decide +kernel
private lemma prime_33681409 : Nat.Prime 33681409 := by
  apply lucas_fast (a:=17) 26 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2741] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2741]
  · decide +kernel
  · decide +kernel
private lemma prime_34141901 : Nat.Prime 34141901 := by
  apply lucas_fast (a:=2) 26 [2, 2, 5, 5, 13, 26263] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_13, prime_26263]
  · decide +kernel
  · decide +kernel
private lemma prime_35366927 : Nat.Prime 35366927 := by
  apply lucas_fast (a:=5) 26 [2, 7, 7, 167, 2161] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_167, prime_2161]
  · decide +kernel
  · decide +kernel
private lemma prime_44392427 : Nat.Prime 44392427 := by
  apply lucas_fast (a:=2) 26 [2, 13, 43, 59, 673] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_43, prime_59, prime_673]
  · decide +kernel
  · decide +kernel
private lemma prime_67115753 : Nat.Prime 67115753 := by
  apply lucas_fast (a:=3) 27 [2, 2, 2, 11, 19, 137, 293] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_19, prime_137, prime_293]
  · decide +kernel
  · decide +kernel
private lemma prime_67154513 : Nat.Prime 67154513 := by
  apply lucas_fast (a:=3) 27 [2, 2, 2, 2, 19, 220903] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_19, prime_220903]
  · decide +kernel
  · decide +kernel
private lemma prime_67217453 : Nat.Prime 67217453 := by
  apply lucas_fast (a:=2) 27 [2, 2, 16804363] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_16804363]
  · decide +kernel
  · decide +kernel
private lemma prime_79537009 : Nat.Prime 79537009 := by
  apply lucas_fast (a:=7) 27 [2, 2, 2, 2, 3, 1657021] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1657021]
  · decide +kernel
  · decide +kernel
private lemma prime_81991919 : Nat.Prime 81991919 := by
  apply lucas_fast (a:=7) 27 [2, 17, 23, 104849] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_23, prime_104849]
  · decide +kernel
  · decide +kernel
private lemma prime_89487403 : Nat.Prime 89487403 := by
  apply lucas_fast (a:=5) 27 [2, 3, 1607, 9281] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1607, prime_9281]
  · decide +kernel
  · decide +kernel
private lemma prime_134231701 : Nat.Prime 134231701 := by
  apply lucas_fast (a:=6) 28 [2, 2, 3, 5, 5, 447439] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_447439]
  · decide +kernel
  · decide +kernel
private lemma prime_134303467 : Nat.Prime 134303467 := by
  apply lucas_fast (a:=5) 28 [2, 3, 11, 11, 29, 6379] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_29, prime_6379]
  · decide +kernel
  · decide +kernel
private lemma prime_147809369 : Nat.Prime 147809369 := by
  apply lucas_fast (a:=3) 28 [2, 2, 2, 7, 53, 49801] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_53, prime_49801]
  · decide +kernel
  · decide +kernel
private lemma prime_163983839 : Nat.Prime 163983839 := by
  apply lucas_fast (a:=13) 28 [2, 81991919] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_81991919]
  · decide +kernel
  · decide +kernel
private lemma prime_266354563 : Nat.Prime 266354563 := by
  apply lucas_fast (a:=2) 28 [2, 3, 44392427] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_44392427]
  · decide +kernel
  · decide +kernel
private lemma prime_268450631 : Nat.Prime 268450631 := by
  apply lucas_fast (a:=7) 29 [2, 5, 7, 61, 62869] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_61, prime_62869]
  · decide +kernel
  · decide +kernel
private lemma prime_268475651 : Nat.Prime 268475651 := by
  apply lucas_fast (a:=2) 29 [2, 5, 5, 149, 36037] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_149, prime_36037]
  · decide +kernel
  · decide +kernel
private lemma prime_268492607 : Nat.Prime 268492607 := by
  apply lucas_fast (a:=5) 29 [2, 71, 1890793] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_71, prime_1890793]
  · decide +kernel
  · decide +kernel
private lemma prime_268563227 : Nat.Prime 268563227 := by
  apply lucas_fast (a:=2) 29 [2, 23, 5838331] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_23, prime_5838331]
  · decide +kernel
  · decide +kernel
private lemma prime_536901319 : Nat.Prime 536901319 := by
  apply lucas_fast (a:=3) 30 [2, 3, 3, 3, 9942617] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_9942617]
  · decide +kernel
  · decide +kernel
private lemma prime_536924419 : Nat.Prime 536924419 := by
  apply lucas_fast (a:=2) 30 [2, 3, 89487403] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_89487403]
  · decide +kernel
  · decide +kernel
private lemma prime_536931649 : Nat.Prime 536931649 := by
  apply lucas_fast (a:=17) 30 [2, 2, 2, 2, 2, 2, 3, 3, 11, 83, 1021] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_83, prime_1021]
  · decide +kernel
  · decide +kernel
private lemma prime_536935171 : Nat.Prime 536935171 := by
  apply lucas_fast (a:=2) 30 [2, 3, 5, 17897839] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_17897839]
  · decide +kernel
  · decide +kernel
private lemma prime_536974729 : Nat.Prime 536974729 := by
  apply lucas_fast (a:=26) 30 [2, 2, 2, 3, 2039, 10973] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2039, prime_10973]
  · decide +kernel
  · decide +kernel
private lemma prime_548609183 : Nat.Prime 548609183 := by
  apply lucas_fast (a:=5) 30 [2, 11, 29, 157, 5477] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_29, prime_157, prime_5477]
  · decide +kernel
  · decide +kernel
private lemma prime_1051472479 : Nat.Prime 1051472479 := by
  apply lucas_fast (a:=7) 30 [2, 3, 7, 7, 3576437] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_3576437]
  · decide +kernel
  · decide +kernel
private lemma prime_1073795003 : Nat.Prime 1073795003 := by
  apply lucas_fast (a:=5) 31 [2, 7, 41, 1870723] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_41, prime_1870723]
  · decide +kernel
  · decide +kernel
private lemma prime_1073839073 : Nat.Prime 1073839073 := by
  apply lucas_fast (a:=3) 31 [2, 2, 2, 2, 2, 33557471] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_33557471]
  · decide +kernel
  · decide +kernel
private lemma prime_1073872253 : Nat.Prime 1073872253 := by
  apply lucas_fast (a:=2) 31 [2, 2, 17, 383, 41233] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_383, prime_41233]
  · decide +kernel
  · decide +kernel
private lemma prime_1197725149 : Nat.Prime 1197725149 := by
  apply lucas_fast (a:=2) 31 [2, 2, 3, 3, 2647, 12569] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_2647, prime_12569]
  · decide +kernel
  · decide +kernel
private lemma prime_1420557661 : Nat.Prime 1420557661 := by
  apply lucas_fast (a:=2) 31 [2, 2, 3, 3, 5, 7891987] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7891987]
  · decide +kernel
  · decide +kernel
private lemma prime_1431666163 : Nat.Prime 1431666163 := by
  apply lucas_fast (a:=5) 31 [2, 3, 3, 79537009] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_79537009]
  · decide +kernel
  · decide +kernel
private lemma prime_1864742293 : Nat.Prime 1864742293 := by
  apply lucas_fast (a:=13) 31 [2, 2, 3, 3, 7, 7399771] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_7399771]
  · decide +kernel
  · decide +kernel
private lemma prime_1942286063 : Nat.Prime 1942286063 := by
  apply lucas_fast (a:=5) 31 [2, 27277, 35603] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_27277, prime_35603]
  · decide +kernel
  · decide +kernel
private lemma prime_2147530001 : Nat.Prime 2147530001 := by
  apply lucas_fast (a:=12) 32 [2, 2, 2, 2, 5, 5, 5, 5, 7, 11, 2789] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_11, prime_2789]
  · decide +kernel
  · decide +kernel
private lemma prime_2147548177 : Nat.Prime 2147548177 := by
  apply lucas_fast (a:=17) 32 [2, 2, 2, 2, 3, 3, 14913529] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_14913529]
  · decide +kernel
  · decide +kernel
private lemma prime_2290839517 : Nat.Prime 2290839517 := by
  apply lucas_fast (a:=2) 32 [2, 2, 3, 3, 3, 7, 1373, 2207] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_1373, prime_2207]
  · decide +kernel
  · decide +kernel
private lemma prime_2617152599 : Nat.Prime 2617152599 := by
  apply lucas_fast (a:=29) 32 [2, 37, 35366927] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_37, prime_35366927]
  · decide +kernel
  · decide +kernel
private lemma prime_3472305281 : Nat.Prime 3472305281 := by
  apply lucas_fast (a:=3) 32 [2, 2, 2, 2, 2, 2, 2, 5, 5425477] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_5, prime_5425477]
  · decide +kernel
  · decide +kernel
private lemma prime_4294992797 : Nat.Prime 4294992797 := by
  apply lucas_fast (a:=2) 33 [2, 2, 3343, 321193] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3343, prime_321193]
  · decide +kernel
  · decide +kernel
private lemma prime_8589965689 : Nat.Prime 8589965689 := by
  apply lucas_fast (a:=11) 34 [2, 2, 2, 3, 3, 163, 731933] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_163, prime_731933]
  · decide +kernel
  · decide +kernel
private lemma prime_8589975139 : Nat.Prime 8589975139 := by
  apply lucas_fast (a:=2) 34 [2, 3, 3, 1451, 328891] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1451, prime_328891]
  · decide +kernel
  · decide +kernel
private lemma prime_8589996979 : Nat.Prime 8589996979 := by
  apply lucas_fast (a:=2) 34 [2, 3, 1431666163] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1431666163]
  · decide +kernel
  · decide +kernel
private lemma prime_8590002229 : Nat.Prime 8590002229 := by
  apply lucas_fast (a:=6) 34 [2, 2, 3, 3, 97, 2459909] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_97, prime_2459909]
  · decide +kernel
  · decide +kernel
private lemma prime_8590029769 : Nat.Prime 8590029769 := by
  apply lucas_fast (a:=11) 34 [2, 2, 2, 3, 3, 167, 181, 3947] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_167, prime_181, prime_3947]
  · decide +kernel
  · decide +kernel
private lemma prime_8590039639 : Nat.Prime 8590039639 := by
  apply lucas_fast (a:=3) 34 [2, 3, 241, 5940553] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_241, prime_5940553]
  · decide +kernel
  · decide +kernel
private lemma prime_8590043989 : Nat.Prime 8590043989 := by
  apply lucas_fast (a:=2) 34 [2, 2, 3, 3, 41, 5819813] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_41, prime_5819813]
  · decide +kernel
  · decide +kernel
private lemma prime_15638074939 : Nat.Prime 15638074939 := by
  apply lucas_fast (a:=2) 34 [2, 3, 3, 37, 23480593] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_37, prime_23480593]
  · decide +kernel
  · decide +kernel
private lemma prime_17179877107 : Nat.Prime 17179877107 := by
  apply lucas_fast (a:=5) 35 [2, 3, 3, 7, 197, 227, 3049] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_197, prime_227, prime_3049]
  · decide +kernel
  · decide +kernel
private lemma prime_17179976543 : Nat.Prime 17179976543 := by
  apply lucas_fast (a:=5) 35 [2, 673, 12763727] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_673, prime_12763727]
  · decide +kernel
  · decide +kernel
private lemma prime_26903817989 : Nat.Prime 26903817989 := by
  apply lucas_fast (a:=2) 35 [2, 2, 197, 34141901] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_197, prime_34141901]
  · decide +kernel
  · decide +kernel
private lemma prime_30614443667 : Nat.Prime 30614443667 := by
  apply lucas_fast (a:=2) 35 [2, 1171, 13071923] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1171, prime_13071923]
  · decide +kernel
  · decide +kernel
private lemma prime_40722655067 : Nat.Prime 40722655067 := by
  apply lucas_fast (a:=2) 36 [2, 17, 1197725149] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_1197725149]
  · decide +kernel
  · decide +kernel
private lemma prime_68719496743 : Nat.Prime 68719496743 := by
  apply lucas_fast (a:=5) 37 [2, 3, 3, 3, 13, 19, 137, 37607] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_13, prime_19, prime_137, prime_37607]
  · decide +kernel
  · decide +kernel
private lemma prime_137439053839 : Nat.Prime 137439053839 := by
  apply lucas_fast (a:=6) 38 [2, 3, 3, 43, 103, 809, 2131] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_43, prime_103, prime_809, prime_2131]
  · decide +kernel
  · decide +kernel
private lemma prime_137439062689 : Nat.Prime 137439062689 := by
  apply lucas_fast (a:=7) 38 [2, 2, 2, 2, 2, 3, 109, 127, 103421] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_109, prime_127, prime_103421]
  · decide +kernel
  · decide +kernel
private lemma prime_274877986973 : Nat.Prime 274877986973 := by
  apply lucas_fast (a:=2) 39 [2, 2, 68719496743] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_68719496743]
  · decide +kernel
  · decide +kernel
private lemma prime_274878033713 : Nat.Prime 274878033713 := by
  apply lucas_fast (a:=3) 39 [2, 2, 2, 2, 17179877107] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17179877107]
  · decide +kernel
  · decide +kernel
private lemma prime_541819011959 : Nat.Prime 541819011959 := by
  apply lucas_fast (a:=7) 39 [2, 7, 23, 73, 23050243] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_7, prime_23, prime_73, prime_23050243]
  · decide +kernel
  · decide +kernel
private lemma prime_1177025354179 : Nat.Prime 1177025354179 := by
  apply lucas_fast (a:=2) 41 [2, 3, 101, 1942286063] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_101, prime_1942286063]
  · decide +kernel
  · decide +kernel
private lemma prime_1466015520661 : Nat.Prime 1466015520661 := by
  apply lucas_fast (a:=2) 41 [2, 2, 3, 5, 149, 163983839] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_149, prime_163983839]
  · decide +kernel
  · decide +kernel
private lemma prime_2199023272129 : Nat.Prime 2199023272129 := by
  apply lucas_fast (a:=7) 42 [2, 2, 2, 2, 2, 2, 3, 43, 266354563] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_43, prime_266354563]
  · decide +kernel
  · decide +kernel
private lemma prime_2199023361949 : Nat.Prime 2199023361949 := by
  apply lucas_fast (a:=2) 42 [2, 2, 3, 7, 211, 3833, 32369] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_211, prime_3833, prime_32369]
  · decide +kernel
  · decide +kernel
private lemma prime_2199023373619 : Nat.Prime 2199023373619 := by
  apply lucas_fast (a:=10) 42 [2, 3, 3, 3, 40722655067] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_40722655067]
  · decide +kernel
  · decide +kernel
private lemma prime_2199023376679 : Nat.Prime 2199023376679 := by
  apply lucas_fast (a:=3) 42 [2, 3, 3, 450643, 271097] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_271097, prime_450643]
  · decide +kernel
  · decide +kernel
private lemma prime_5412980321893 : Nat.Prime 5412980321893 := by
  apply lucas_fast (a:=5) 43 [2, 2, 3, 3, 11, 13, 1051472479] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11, prime_13, prime_1051472479]
  · decide +kernel
  · decide +kernel
private lemma prime_8796093120391 : Nat.Prime 8796093120391 := by
  apply lucas_fast (a:=3) 44 [2, 3, 5, 257, 3527, 323467] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_257, prime_3527, prime_323467]
  · decide +kernel
  · decide +kernel
private lemma prime_8796093123967 : Nat.Prime 8796093123967 := by
  apply lucas_fast (a:=3) 44 [2, 3, 1466015520661] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_1466015520661]
  · decide +kernel
  · decide +kernel
private lemma prime_35184372103789 : Nat.Prime 35184372103789 := by
  apply lucas_fast (a:=2) 46 [2, 2, 3, 43, 61, 83, 569, 23669] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_43, prime_61, prime_83, prime_569, prime_23669]
  · decide +kernel
  · decide +kernel
private lemma prime_35184372147649 : Nat.Prime 35184372147649 := by
  apply lucas_fast (a:=11) 46 [2, 2, 2, 2, 2, 2, 3, 3, 43, 1420557661] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_43, prime_1420557661]
  · decide +kernel
  · decide +kernel
private lemma prime_281474976738437 : Nat.Prime 281474976738437 := by
  apply lucas_fast (a:=2) 49 [2, 2, 13, 5412980321893] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_13, prime_5412980321893]
  · decide +kernel
  · decide +kernel
private lemma prime_1511857808952643 : Nat.Prime 1511857808952643 := by
  apply lucas_fast (a:=2) 51 [2, 3, 3, 41, 131, 15638074939] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_41, prime_131, prime_15638074939]
  · decide +kernel
  · decide +kernel
private lemma prime_9007199254800979 : Nat.Prime 9007199254800979 := by
  apply lucas_fast (a:=2) 54 [2, 3, 7, 7, 7, 11, 11, 15473, 2337677] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_11, prime_15473, prime_2337677]
  · decide +kernel
  · decide +kernel
private lemma prime_18014398509612833 : Nat.Prime 18014398509612833 := by
  apply lucas_fast (a:=3) 55 [2, 2, 2, 2, 2, 1039, 541819011959] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_1039, prime_541819011959]
  · decide +kernel
  · decide +kernel
private lemma prime_29379957243697559 : Nat.Prime 29379957243697559 := by
  apply lucas_fast (a:=7) 55 [2, 139, 46133, 2290839517] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_139, prime_46133, prime_2290839517]
  · decide +kernel
  · decide +kernel
private lemma prime_144115188075903559 : Nat.Prime 144115188075903559 := by
  apply lucas_fast (a:=7) 58 [2, 3, 2617152599, 9177607] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_9177607, prime_2617152599]
  · decide +kernel
  · decide +kernel
private lemma prime_277192404276650033 : Nat.Prime 277192404276650033 := by
  apply lucas_fast (a:=3) 58 [2, 2, 2, 2, 17, 37879, 26903817989] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_17, prime_37879, prime_26903817989]
  · decide +kernel
  · decide +kernel
private lemma prime_6522350508100858099 : Nat.Prime 6522350508100858099 := by
  apply lucas_fast (a:=2) 63 [2, 3, 37, 29379957243697559] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_37, prime_29379957243697559]
  · decide +kernel
  · decide +kernel
private lemma prime_98382635059784290583 : Nat.Prime 98382635059784290583 := by
  apply lucas_fast (a:=5) 67 [2, 32537, 1511857808952643] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_32537, prime_1511857808952643]
  · decide +kernel
  · decide +kernel
private lemma prime_590295810358705743499 : Nat.Prime 590295810358705743499 := by
  apply lucas_fast (a:=2) 70 [2, 3, 98382635059784290583] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_98382635059784290583]
  · decide +kernel
  · decide +kernel
private lemma prime_9671406556917033397778191 : Nat.Prime 9671406556917033397778191 := by
  apply lucas_fast (a:=3) 84 [2, 3, 5, 7, 23, 307, 6522350508100858099] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_23, prime_307, prime_6522350508100858099]
  · decide +kernel
  · decide +kernel
private lemma prime_999205940265243397470522439 : Nat.Prime 999205940265243397470522439 := by
  apply lucas_fast (a:=3) 90 [2, 3, 7, 7, 202357, 548609183, 30614443667] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_202357, prime_548609183, prime_30614443667]
  · decide +kernel
  · decide +kernel
private lemma prime_1237940039285380274899241003 : Nat.Prime 1237940039285380274899241003 := by
  apply lucas_fast (a:=2) 91 [2, 113, 845969, 1864742293, 3472305281] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_113, prime_845969, prime_1864742293, prime_3472305281]
  · decide +kernel
  · decide +kernel
private lemma prime_36348404307619481046500450393 : Nat.Prime 36348404307619481046500450393 := by
  apply lucas_fast (a:=3) 95 [2, 2, 2, 11, 23, 83, 89, 4243, 486797, 1177025354179] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_11, prime_23, prime_83, prime_89, prime_4243, prime_486797, prime_1177025354179]
  · decide +kernel
  · decide +kernel
private lemma prime_158456325028528675187088031459 : Nat.Prime 158456325028528675187088031459 := by
  apply lucas_fast (a:=2) 98 [2, 3, 3, 7, 12781, 354971, 277192404276650033] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_12781, prime_354971, prime_277192404276650033]
  · decide +kernel
  · decide +kernel
private lemma prime_40564819207303340847894502638589 : Nat.Prime 40564819207303340847894502638589 := by
  apply lucas_fast (a:=6) 106 [2, 2, 3, 3, 31, 36348404307619481046500450393] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_31, prime_36348404307619481046500450393]
  · decide +kernel
  · decide +kernel
private lemma prime_2658455991569831745807614120560757839 : Nat.Prime 2658455991569831745807614120560757839 := by
  apply lucas_fast (a:=11) 122 [2, 3, 3, 147809369, 999205940265243397470522439] (by decide) (by decide) (by decide)
  · simp [prime_2, prime_3, prime_147809369, prime_999205940265243397470522439]
  · decide +kernel
  · decide +kernel
lemma w_1338 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (1338+2^k-1) ∨ Nat.Prime (1338+2^k+1)) := ⟨17, by decide, Or.inl prime_132409⟩
lemma w_4848 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (4848+2^k-1) ∨ Nat.Prime (4848+2^k+1)) := ⟨18, by decide, Or.inr prime_266993⟩
lemma w_5928 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (5928+2^k-1) ∨ Nat.Prime (5928+2^k+1)) := ⟨17, by decide, Or.inl prime_136999⟩
lemma w_6888 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (6888+2^k-1) ∨ Nat.Prime (6888+2^k+1)) := ⟨26, by decide, Or.inr prime_67115753⟩
lemma w_7968 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (7968+2^k-1) ∨ Nat.Prime (7968+2^k+1)) := ⟨21, by decide, Or.inl prime_2105119⟩
lemma w_7970 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (7970+2^k-1) ∨ Nat.Prime (7970+2^k+1)) := ⟨15, by decide, Or.inr prime_40739⟩
lemma w_10578 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (10578+2^k-1) ∨ Nat.Prime (10578+2^k+1)) := ⟨17, by decide, Or.inl prime_141649⟩
lemma w_11988 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (11988+2^k-1) ∨ Nat.Prime (11988+2^k+1)) := ⟨25, by decide, Or.inl prime_33566419⟩
lemma w_12052 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (12052+2^k-1) ∨ Nat.Prime (12052+2^k+1)) := ⟨15, by decide, Or.inl prime_44819⟩
lemma w_13428 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (13428+2^k-1) ∨ Nat.Prime (13428+2^k+1)) := ⟨18, by decide, Or.inr prime_275573⟩
lemma w_13578 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (13578+2^k-1) ∨ Nat.Prime (13578+2^k+1)) := ⟨22, by decide, Or.inr prime_4207883⟩
lemma w_13972 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (13972+2^k-1) ∨ Nat.Prime (13972+2^k+1)) := ⟨17, by decide, Or.inl prime_145043⟩
lemma w_13974 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (13974+2^k-1) ∨ Nat.Prime (13974+2^k+1)) := ⟨27, by decide, Or.inl prime_134231701⟩
lemma w_14910 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (14910+2^k-1) ∨ Nat.Prime (14910+2^k+1)) := ⟨16, by decide, Or.inr prime_80447⟩
lemma w_14958 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (14958+2^k-1) ∨ Nat.Prime (14958+2^k+1)) := ⟨45, by decide, Or.inl prime_35184372103789⟩
lemma w_15174 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (15174+2^k-1) ∨ Nat.Prime (15174+2^k+1)) := ⟨28, by decide, Or.inr prime_268450631⟩
lemma w_15948 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (15948+2^k-1) ∨ Nat.Prime (15948+2^k+1)) := ⟨22, by decide, Or.inr prime_4210253⟩
lemma w_16116 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (16116+2^k-1) ∨ Nat.Prime (16116+2^k+1)) := ⟨15, by decide, Or.inl prime_48883⟩
lemma w_16578 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (16578+2^k-1) ∨ Nat.Prime (16578+2^k+1)) := ⟨41, by decide, Or.inl prime_2199023272129⟩
lemma w_18108 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (18108+2^k-1) ∨ Nat.Prime (18108+2^k+1)) := ⟨18, by decide, Or.inr prime_280253⟩
lemma w_18618 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (18618+2^k-1) ∨ Nat.Prime (18618+2^k+1)) := ⟨17, by decide, Or.inl prime_149689⟩
lemma w_19128 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (19128+2^k-1) ∨ Nat.Prime (19128+2^k+1)) := ⟨18, by decide, Or.inr prime_281273⟩
lemma w_19620 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (19620+2^k-1) ∨ Nat.Prime (19620+2^k+1)) := ⟨15, by decide, Or.inl prime_52387⟩
lemma w_19642 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (19642+2^k-1) ∨ Nat.Prime (19642+2^k+1)) := ⟨19, by decide, Or.inl prime_543929⟩
lemma w_20190 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (20190+2^k-1) ∨ Nat.Prime (20190+2^k+1)) := ⟨15, by decide, Or.inl prime_52957⟩
lemma w_22818 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (22818+2^k-1) ∨ Nat.Prime (22818+2^k+1)) := ⟨17, by decide, Or.inl prime_153889⟩
lemma w_22950 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (22950+2^k-1) ∨ Nat.Prime (22950+2^k+1)) := ⟨15, by decide, Or.inl prime_55717⟩
lemma w_23148 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (23148+2^k-1) ∨ Nat.Prime (23148+2^k+1)) := ⟨22, by decide, Or.inr prime_4217453⟩
lemma w_23650 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (23650+2^k-1) ∨ Nat.Prime (23650+2^k+1)) := ⟨15, by decide, Or.inl prime_56417⟩
lemma w_24258 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (24258+2^k-1) ∨ Nat.Prime (24258+2^k+1)) := ⟨22, by decide, Or.inr prime_4218563⟩
lemma w_25038 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (25038+2^k-1) ∨ Nat.Prime (25038+2^k+1)) := ⟨17, by decide, Or.inl prime_156109⟩
lemma w_25500 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (25500+2^k-1) ∨ Nat.Prime (25500+2^k+1)) := ⟨32, by decide, Or.inr prime_4294992797⟩
lemma w_26030 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (26030+2^k-1) ∨ Nat.Prime (26030+2^k+1)) := ⟨17, by decide, Or.inr prime_157103⟩
lemma w_26268 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (26268+2^k-1) ∨ Nat.Prime (26268+2^k+1)) := ⟨18, by decide, Or.inr prime_288413⟩
lemma w_27048 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (27048+2^k-1) ∨ Nat.Prime (27048+2^k+1)) := ⟨18, by decide, Or.inr prime_289193⟩
lemma w_27168 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (27168+2^k-1) ∨ Nat.Prime (27168+2^k+1)) := ⟨21, by decide, Or.inl prime_2124319⟩
lemma w_27198 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (27198+2^k-1) ∨ Nat.Prime (27198+2^k+1)) := ⟨17, by decide, Or.inl prime_158269⟩
lemma w_27348 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (27348+2^k-1) ∨ Nat.Prime (27348+2^k+1)) := ⟨17, by decide, Or.inl prime_158419⟩
lemma w_27458 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (27458+2^k-1) ∨ Nat.Prime (27458+2^k+1)) := ⟨16, by decide, Or.inl prime_92993⟩
lemma w_27460 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (27460+2^k-1) ∨ Nat.Prime (27460+2^k+1)) := ⟨18, by decide, Or.inl prime_289603⟩
lemma w_27780 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (27780+2^k-1) ∨ Nat.Prime (27780+2^k+1)) := ⟨48, by decide, Or.inr prime_281474976738437⟩
lemma w_27858 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (27858+2^k-1) ∨ Nat.Prime (27858+2^k+1)) := ⟨21, by decide, Or.inl prime_2125009⟩
lemma w_28818 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (28818+2^k-1) ∨ Nat.Prime (28818+2^k+1)) := ⟨18, by decide, Or.inr prime_290963⟩
lemma w_28938 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (28938+2^k-1) ∨ Nat.Prime (28938+2^k+1)) := ⟨17, by decide, Or.inl prime_160009⟩
lemma w_28982 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (28982+2^k-1) ∨ Nat.Prime (28982+2^k+1)) := ⟨15, by decide, Or.inr prime_61751⟩
lemma w_29488 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (29488+2^k-1) ∨ Nat.Prime (29488+2^k+1)) := ⟨21, by decide, Or.inl prime_2126639⟩
lemma w_29838 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (29838+2^k-1) ∨ Nat.Prime (29838+2^k+1)) := ⟨18, by decide, Or.inr prime_291983⟩
lemma w_29898 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (29898+2^k-1) ∨ Nat.Prime (29898+2^k+1)) := ⟨17, by decide, Or.inl prime_160969⟩
lemma w_30000 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (30000+2^k-1) ∨ Nat.Prime (30000+2^k+1)) := ⟨17, by decide, Or.inl prime_161071⟩
lemma w_30408 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (30408+2^k-1) ∨ Nat.Prime (30408+2^k+1)) := ⟨29, by decide, Or.inl prime_536901319⟩
lemma w_31098 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (31098+2^k-1) ∨ Nat.Prime (31098+2^k+1)) := ⟨33, by decide, Or.inl prime_8589965689⟩
lemma w_31368 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (31368+2^k-1) ∨ Nat.Prime (31368+2^k+1)) := ⟨17, by decide, Or.inl prime_162439⟩
lemma w_32550 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (32550+2^k-1) ∨ Nat.Prime (32550+2^k+1)) := ⟨17, by decide, Or.inl prime_163621⟩
lemma w_32722 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (32722+2^k-1) ∨ Nat.Prime (32722+2^k+1)) := ⟨16, by decide, Or.inl prime_98257⟩
lemma w_33984 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (33984+2^k-1) ∨ Nat.Prime (33984+2^k+1)) := ⟨15, by decide, Or.inl prime_66751⟩
lemma w_34068 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (34068+2^k-1) ∨ Nat.Prime (34068+2^k+1)) := ⟨18, by decide, Or.inr prime_296213⟩
lemma w_34920 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (34920+2^k-1) ∨ Nat.Prime (34920+2^k+1)) := ⟨20, by decide, Or.inr prime_1083497⟩
lemma w_35172 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (35172+2^k-1) ∨ Nat.Prime (35172+2^k+1)) := ⟨15, by decide, Or.inl prime_67939⟩
lemma w_35232 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (35232+2^k-1) ∨ Nat.Prime (35232+2^k+1)) := ⟨16, by decide, Or.inr prime_100769⟩
lemma w_35634 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (35634+2^k-1) ∨ Nat.Prime (35634+2^k+1)) := ⟨18, by decide, Or.inr prime_297779⟩
lemma w_35692 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (35692+2^k-1) ∨ Nat.Prime (35692+2^k+1)) := ⟨20, by decide, Or.inl prime_1084267⟩
lemma w_36110 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (36110+2^k-1) ∨ Nat.Prime (36110+2^k+1)) := ⟨15, by decide, Or.inr prime_68879⟩
lemma w_36138 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (36138+2^k-1) ∨ Nat.Prime (36138+2^k+1)) := ⟨18, by decide, Or.inr prime_298283⟩
lemma w_36162 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (36162+2^k-1) ∨ Nat.Prime (36162+2^k+1)) := ⟨18, by decide, Or.inr prime_298307⟩
lemma w_37914 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (37914+2^k-1) ∨ Nat.Prime (37914+2^k+1)) := ⟨16, by decide, Or.inr prime_103451⟩
lemma w_38012 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (38012+2^k-1) ∨ Nat.Prime (38012+2^k+1)) := ⟨16, by decide, Or.inr prime_103549⟩
lemma w_38520 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (38520+2^k-1) ∨ Nat.Prime (38520+2^k+1)) := ⟨15, by decide, Or.inl prime_71287⟩
lemma w_39272 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (39272+2^k-1) ∨ Nat.Prime (39272+2^k+1)) := ⟨19, by decide, Or.inr prime_563561⟩
lemma w_39274 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (39274+2^k-1) ∨ Nat.Prime (39274+2^k+1)) := ⟨15, by decide, Or.inr prime_72043⟩
lemma w_39942 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (39942+2^k-1) ∨ Nat.Prime (39942+2^k+1)) := ⟨19, by decide, Or.inl prime_564229⟩
lemma w_40044 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (40044+2^k-1) ∨ Nat.Prime (40044+2^k+1)) := ⟨18, by decide, Or.inr prime_302189⟩
lemma w_40194 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (40194+2^k-1) ∨ Nat.Prime (40194+2^k+1)) := ⟨28, by decide, Or.inr prime_268475651⟩
lemma w_40314 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (40314+2^k-1) ∨ Nat.Prime (40314+2^k+1)) := ⟨18, by decide, Or.inr prime_302459⟩
lemma w_40548 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (40548+2^k-1) ∨ Nat.Prime (40548+2^k+1)) := ⟨33, by decide, Or.inl prime_8589975139⟩
lemma w_41568 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (41568+2^k-1) ∨ Nat.Prime (41568+2^k+1)) := ⟨18, by decide, Or.inr prime_303713⟩
lemma w_42048 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (42048+2^k-1) ∨ Nat.Prime (42048+2^k+1)) := ⟨18, by decide, Or.inr prime_304193⟩
lemma w_42534 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (42534+2^k-1) ∨ Nat.Prime (42534+2^k+1)) := ⟨19, by decide, Or.inl prime_566821⟩
lemma w_43670 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (43670+2^k-1) ∨ Nat.Prime (43670+2^k+1)) := ⟨21, by decide, Or.inr prime_2140823⟩
lemma w_43810 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (43810+2^k-1) ∨ Nat.Prime (43810+2^k+1)) := ⟨15, by decide, Or.inr prime_76579⟩
lemma w_43812 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (43812+2^k-1) ∨ Nat.Prime (43812+2^k+1)) := ⟨15, by decide, Or.inl prime_76579⟩
lemma w_44598 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (44598+2^k-1) ∨ Nat.Prime (44598+2^k+1)) := ⟨21, by decide, Or.inl prime_2141749⟩
lemma w_44718 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (44718+2^k-1) ∨ Nat.Prime (44718+2^k+1)) := ⟨25, by decide, Or.inl prime_33599149⟩
lemma w_45016 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (45016+2^k-1) ∨ Nat.Prime (45016+2^k+1)) := ⟨15, by decide, Or.inl prime_77783⟩
lemma w_45092 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (45092+2^k-1) ∨ Nat.Prime (45092+2^k+1)) := ⟨16, by decide, Or.inr prime_110629⟩
lemma w_45390 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (45390+2^k-1) ∨ Nat.Prime (45390+2^k+1)) := ⟨15, by decide, Or.inl prime_78157⟩
lemma w_45456 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (45456+2^k-1) ∨ Nat.Prime (45456+2^k+1)) := ⟨22, by decide, Or.inr prime_4239761⟩
lemma w_45648 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (45648+2^k-1) ∨ Nat.Prime (45648+2^k+1)) := ⟨26, by decide, Or.inr prime_67154513⟩
lemma w_45738 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (45738+2^k-1) ∨ Nat.Prime (45738+2^k+1)) := ⟨17, by decide, Or.inl prime_176809⟩
lemma w_45874 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (45874+2^k-1) ∨ Nat.Prime (45874+2^k+1)) := ⟨15, by decide, Or.inr prime_78643⟩
lemma w_46158 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (46158+2^k-1) ∨ Nat.Prime (46158+2^k+1)) := ⟨18, by decide, Or.inr prime_308303⟩
lemma w_46160 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (46160+2^k-1) ∨ Nat.Prime (46160+2^k+1)) := ⟨15, by decide, Or.inr prime_78929⟩
lemma w_46352 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (46352+2^k-1) ∨ Nat.Prime (46352+2^k+1)) := ⟨31, by decide, Or.inr prime_2147530001⟩
lemma w_46428 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (46428+2^k-1) ∨ Nat.Prime (46428+2^k+1)) := ⟨18, by decide, Or.inr prime_308573⟩
lemma w_46652 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (46652+2^k-1) ∨ Nat.Prime (46652+2^k+1)) := ⟨20, by decide, Or.inr prime_1095229⟩
lemma w_46668 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (46668+2^k-1) ∨ Nat.Prime (46668+2^k+1)) := ⟨17, by decide, Or.inl prime_177739⟩
lemma w_47178 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (47178+2^k-1) ∨ Nat.Prime (47178+2^k+1)) := ⟨17, by decide, Or.inl prime_178249⟩
lemma w_47688 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (47688+2^k-1) ∨ Nat.Prime (47688+2^k+1)) := ⟨57, by decide, Or.inl prime_144115188075903559⟩
lemma w_47718 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (47718+2^k-1) ∨ Nat.Prime (47718+2^k+1)) := ⟨22, by decide, Or.inr prime_4242023⟩
lemma w_47750 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (47750+2^k-1) ∨ Nat.Prime (47750+2^k+1)) := ⟨16, by decide, Or.inr prime_113287⟩
lemma w_48300 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (48300+2^k-1) ∨ Nat.Prime (48300+2^k+1)) := ⟨16, by decide, Or.inr prime_113837⟩
lemma w_48684 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (48684+2^k-1) ∨ Nat.Prime (48684+2^k+1)) := ⟨16, by decide, Or.inr prime_114221⟩
lemma w_48708 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (48708+2^k-1) ∨ Nat.Prime (48708+2^k+1)) := ⟨17, by decide, Or.inl prime_179779⟩
lemma w_48834 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (48834+2^k-1) ∨ Nat.Prime (48834+2^k+1)) := ⟨16, by decide, Or.inr prime_114371⟩
lemma w_48962 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (48962+2^k-1) ∨ Nat.Prime (48962+2^k+1)) := ⟨20, by decide, Or.inr prime_1097539⟩
lemma w_50604 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (50604+2^k-1) ∨ Nat.Prime (50604+2^k+1)) := ⟨16, by decide, Or.inr prime_116141⟩
lemma w_50628 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (50628+2^k-1) ∨ Nat.Prime (50628+2^k+1)) := ⟨18, by decide, Or.inr prime_312773⟩
lemma w_52278 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (52278+2^k-1) ∨ Nat.Prime (52278+2^k+1)) := ⟨17, by decide, Or.inl prime_183349⟩
lemma w_53178 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (53178+2^k-1) ∨ Nat.Prime (53178+2^k+1)) := ⟨30, by decide, Or.inr prime_1073795003⟩
lemma w_53256 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (53256+2^k-1) ∨ Nat.Prime (53256+2^k+1)) := ⟨22, by decide, Or.inr prime_4247561⟩
lemma w_53456 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (53456+2^k-1) ∨ Nat.Prime (53456+2^k+1)) := ⟨18, by decide, Or.inl prime_315599⟩
lemma w_53508 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (53508+2^k-1) ∨ Nat.Prime (53508+2^k+1)) := ⟨29, by decide, Or.inl prime_536924419⟩
lemma w_53658 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (53658+2^k-1) ∨ Nat.Prime (53658+2^k+1)) := ⟨18, by decide, Or.inr prime_315803⟩
lemma w_54170 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (54170+2^k-1) ∨ Nat.Prime (54170+2^k+1)) := ⟨15, by decide, Or.inr prime_86939⟩
lemma w_54588 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (54588+2^k-1) ∨ Nat.Prime (54588+2^k+1)) := ⟨25, by decide, Or.inl prime_33609019⟩
lemma w_54858 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (54858+2^k-1) ∨ Nat.Prime (54858+2^k+1)) := ⟨18, by decide, Or.inr prime_317003⟩
lemma w_55134 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (55134+2^k-1) ∨ Nat.Prime (55134+2^k+1)) := ⟨16, by decide, Or.inr prime_120671⟩
lemma w_55488 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (55488+2^k-1) ∨ Nat.Prime (55488+2^k+1)) := ⟨22, by decide, Or.inr prime_4249793⟩
lemma w_55878 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (55878+2^k-1) ∨ Nat.Prime (55878+2^k+1)) := ⟨18, by decide, Or.inr prime_318023⟩
lemma w_55908 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (55908+2^k-1) ∨ Nat.Prime (55908+2^k+1)) := ⟨21, by decide, Or.inl prime_2153059⟩
lemma w_56214 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (56214+2^k-1) ∨ Nat.Prime (56214+2^k+1)) := ⟨20, by decide, Or.inr prime_1104791⟩
lemma w_56754 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (56754+2^k-1) ∨ Nat.Prime (56754+2^k+1)) := ⟨15, by decide, Or.inl prime_89521⟩
lemma w_57000 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (57000+2^k-1) ∨ Nat.Prime (57000+2^k+1)) := ⟨15, by decide, Or.inl prime_89767⟩
lemma w_57152 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (57152+2^k-1) ∨ Nat.Prime (57152+2^k+1)) := ⟨28, by decide, Or.inl prime_268492607⟩
lemma w_57468 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (57468+2^k-1) ∨ Nat.Prime (57468+2^k+1)) := ⟨22, by decide, Or.inr prime_4251773⟩
lemma w_57504 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (57504+2^k-1) ∨ Nat.Prime (57504+2^k+1)) := ⟨15, by decide, Or.inl prime_90271⟩
lemma w_58482 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (58482+2^k-1) ∨ Nat.Prime (58482+2^k+1)) := ⟨15, by decide, Or.inl prime_91249⟩
lemma w_58524 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (58524+2^k-1) ∨ Nat.Prime (58524+2^k+1)) := ⟨15, by decide, Or.inl prime_91291⟩
lemma w_58620 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (58620+2^k-1) ∨ Nat.Prime (58620+2^k+1)) := ⟨15, by decide, Or.inl prime_91387⟩
lemma w_58790 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (58790+2^k-1) ∨ Nat.Prime (58790+2^k+1)) := ⟨23, by decide, Or.inr prime_8447399⟩
lemma w_58804 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (58804+2^k-1) ∨ Nat.Prime (58804+2^k+1)) := ⟨15, by decide, Or.inl prime_91571⟩
lemma w_58818 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (58818+2^k-1) ∨ Nat.Prime (58818+2^k+1)) := ⟨45, by decide, Or.inl prime_35184372147649⟩
lemma w_58860 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (58860+2^k-1) ∨ Nat.Prime (58860+2^k+1)) := ⟨19, by decide, Or.inl prime_583147⟩
lemma w_59838 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (59838+2^k-1) ∨ Nat.Prime (59838+2^k+1)) := ⟨17, by decide, Or.inl prime_190909⟩
lemma w_59988 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (59988+2^k-1) ∨ Nat.Prime (59988+2^k+1)) := ⟨53, by decide, Or.inl prime_9007199254800979⟩
lemma w_60114 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (60114+2^k-1) ∨ Nat.Prime (60114+2^k+1)) := ⟨16, by decide, Or.inr prime_125651⟩
lemma w_60414 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (60414+2^k-1) ∨ Nat.Prime (60414+2^k+1)) := ⟨18, by decide, Or.inr prime_322559⟩
lemma w_60738 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (60738+2^k-1) ∨ Nat.Prime (60738+2^k+1)) := ⟨29, by decide, Or.inl prime_536931649⟩
lemma w_60798 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (60798+2^k-1) ∨ Nat.Prime (60798+2^k+1)) := ⟨25, by decide, Or.inl prime_33615229⟩
lemma w_61242 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (61242+2^k-1) ∨ Nat.Prime (61242+2^k+1)) := ⟨15, by decide, Or.inl prime_94009⟩
lemma w_61758 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (61758+2^k-1) ∨ Nat.Prime (61758+2^k+1)) := ⟨18, by decide, Or.inr prime_323903⟩
lemma w_61968 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (61968+2^k-1) ∨ Nat.Prime (61968+2^k+1)) := ⟨18, by decide, Or.inr prime_324113⟩
lemma w_62152 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (62152+2^k-1) ∨ Nat.Prime (62152+2^k+1)) := ⟨20, by decide, Or.inl prime_1110727⟩
lemma w_62178 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (62178+2^k-1) ∨ Nat.Prime (62178+2^k+1)) := ⟨21, by decide, Or.inl prime_2159329⟩
lemma w_62388 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (62388+2^k-1) ∨ Nat.Prime (62388+2^k+1)) := ⟨33, by decide, Or.inl prime_8589996979⟩
lemma w_62514 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (62514+2^k-1) ∨ Nat.Prime (62514+2^k+1)) := ⟨19, by decide, Or.inl prime_586801⟩
lemma w_63318 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (63318+2^k-1) ∨ Nat.Prime (63318+2^k+1)) := ⟨18, by decide, Or.inr prime_325463⟩
lemma w_64260 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (64260+2^k-1) ∨ Nat.Prime (64260+2^k+1)) := ⟨29, by decide, Or.inl prime_536935171⟩
lemma w_64530 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (64530+2^k-1) ∨ Nat.Prime (64530+2^k+1)) := ⟨31, by decide, Or.inl prime_2147548177⟩
lemma w_66000 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (66000+2^k-1) ∨ Nat.Prime (66000+2^k+1)) := ⟨20, by decide, Or.inr prime_1114577⟩
lemma w_66150 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (66150+2^k-1) ∨ Nat.Prime (66150+2^k+1)) := ⟨16, by decide, Or.inr prime_131687⟩
lemma w_66198 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (66198+2^k-1) ∨ Nat.Prime (66198+2^k+1)) := ⟨17, by decide, Or.inl prime_197269⟩
lemma w_66480 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (66480+2^k-1) ∨ Nat.Prime (66480+2^k+1)) := ⟨17, by decide, Or.inl prime_197551⟩
lemma w_66558 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (66558+2^k-1) ∨ Nat.Prime (66558+2^k+1)) := ⟨105, by decide, Or.inl prime_40564819207303340847894502638589⟩
lemma w_66660 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (66660+2^k-1) ∨ Nat.Prime (66660+2^k+1)) := ⟨20, by decide, Or.inr prime_1115237⟩
lemma w_67638 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (67638+2^k-1) ∨ Nat.Prime (67638+2^k+1)) := ⟨33, by decide, Or.inl prime_8590002229⟩
lemma w_67652 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (67652+2^k-1) ∨ Nat.Prime (67652+2^k+1)) := ⟨16, by decide, Or.inl prime_133187⟩
lemma w_67998 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (67998+2^k-1) ∨ Nat.Prime (67998+2^k+1)) := ⟨22, by decide, Or.inr prime_4262303⟩
lemma w_68000 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (68000+2^k-1) ∨ Nat.Prime (68000+2^k+1)) := ⟨15, by decide, Or.inr prime_100769⟩
lemma w_68088 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (68088+2^k-1) ∨ Nat.Prime (68088+2^k+1)) := ⟨18, by decide, Or.inr prime_330233⟩
lemma w_68544 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (68544+2^k-1) ∨ Nat.Prime (68544+2^k+1)) := ⟨16, by decide, Or.inr prime_134081⟩
lemma w_68688 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (68688+2^k-1) ∨ Nat.Prime (68688+2^k+1)) := ⟨121, by decide, Or.inl prime_2658455991569831745807614120560757839⟩
lemma w_68778 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (68778+2^k-1) ∨ Nat.Prime (68778+2^k+1)) := ⟨21, by decide, Or.inl prime_2165929⟩
lemma w_69090 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (69090+2^k-1) ∨ Nat.Prime (69090+2^k+1)) := ⟨24, by decide, Or.inr prime_16846307⟩
lemma w_69962 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (69962+2^k-1) ∨ Nat.Prime (69962+2^k+1)) := ⟨16, by decide, Or.inl prime_135497⟩
lemma w_71046 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (71046+2^k-1) ∨ Nat.Prime (71046+2^k+1)) := ⟨15, by decide, Or.inl prime_103813⟩
lemma w_71100 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (71100+2^k-1) ∨ Nat.Prime (71100+2^k+1)) := ⟨15, by decide, Or.inl prime_103867⟩
lemma w_71490 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (71490+2^k-1) ∨ Nat.Prime (71490+2^k+1)) := ⟨23, by decide, Or.inl prime_8460097⟩
lemma w_72200 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (72200+2^k-1) ∨ Nat.Prime (72200+2^k+1)) := ⟨16, by decide, Or.inr prime_137737⟩
lemma w_72594 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (72594+2^k-1) ∨ Nat.Prime (72594+2^k+1)) := ⟨15, by decide, Or.inl prime_105361⟩
lemma w_73080 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (73080+2^k-1) ∨ Nat.Prime (73080+2^k+1)) := ⟨16, by decide, Or.inr prime_138617⟩
lemma w_73914 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (73914+2^k-1) ∨ Nat.Prime (73914+2^k+1)) := ⟨15, by decide, Or.inl prime_106681⟩
lemma w_74238 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (74238+2^k-1) ∨ Nat.Prime (74238+2^k+1)) := ⟨22, by decide, Or.inr prime_4268543⟩
lemma w_74334 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (74334+2^k-1) ∨ Nat.Prime (74334+2^k+1)) := ⟨15, by decide, Or.inl prime_107101⟩
lemma w_74662 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (74662+2^k-1) ∨ Nat.Prime (74662+2^k+1)) := ⟨16, by decide, Or.inl prime_140197⟩
lemma w_75294 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (75294+2^k-1) ∨ Nat.Prime (75294+2^k+1)) := ⟨15, by decide, Or.inl prime_108061⟩
lemma w_75408 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (75408+2^k-1) ∨ Nat.Prime (75408+2^k+1)) := ⟨21, by decide, Or.inl prime_2172559⟩
lemma w_75630 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (75630+2^k-1) ∨ Nat.Prime (75630+2^k+1)) := ⟨23, by decide, Or.inl prime_8464237⟩
lemma w_75798 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (75798+2^k-1) ∨ Nat.Prime (75798+2^k+1)) := ⟨21, by decide, Or.inl prime_2172949⟩
lemma w_76042 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (76042+2^k-1) ∨ Nat.Prime (76042+2^k+1)) := ⟨17, by decide, Or.inl prime_207113⟩
lemma w_76170 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (76170+2^k-1) ∨ Nat.Prime (76170+2^k+1)) := ⟨16, by decide, Or.inr prime_141707⟩
lemma w_76612 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (76612+2^k-1) ∨ Nat.Prime (76612+2^k+1)) := ⟨15, by decide, Or.inl prime_109379⟩
lemma w_76638 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (76638+2^k-1) ∨ Nat.Prime (76638+2^k+1)) := ⟨17, by decide, Or.inl prime_207709⟩
lemma w_76860 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (76860+2^k-1) ∨ Nat.Prime (76860+2^k+1)) := ⟨17, by decide, Or.inl prime_207931⟩
lemma w_77280 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (77280+2^k-1) ∨ Nat.Prime (77280+2^k+1)) := ⟨20, by decide, Or.inr prime_1125857⟩
lemma w_77396 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (77396+2^k-1) ∨ Nat.Prime (77396+2^k+1)) := ⟨17, by decide, Or.inr prime_208469⟩
lemma w_78288 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (78288+2^k-1) ∨ Nat.Prime (78288+2^k+1)) := ⟨17, by decide, Or.inl prime_209359⟩
lemma w_78810 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (78810+2^k-1) ∨ Nat.Prime (78810+2^k+1)) := ⟨15, by decide, Or.inl prime_111577⟩
lemma w_79788 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (79788+2^k-1) ∨ Nat.Prime (79788+2^k+1)) := ⟨21, by decide, Or.inl prime_2176939⟩
lemma w_80010 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (80010+2^k-1) ∨ Nat.Prime (80010+2^k+1)) := ⟨16, by decide, Or.inr prime_145547⟩
lemma w_80028 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (80028+2^k-1) ∨ Nat.Prime (80028+2^k+1)) := ⟨38, by decide, Or.inr prime_274877986973⟩
lemma w_80154 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (80154+2^k-1) ∨ Nat.Prime (80154+2^k+1)) := ⟨15, by decide, Or.inl prime_112921⟩
lemma w_80388 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (80388+2^k-1) ∨ Nat.Prime (80388+2^k+1)) := ⟨25, by decide, Or.inl prime_33634819⟩
lemma w_80516 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (80516+2^k-1) ∨ Nat.Prime (80516+2^k+1)) := ⟨16, by decide, Or.inl prime_146051⟩
lemma w_80630 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (80630+2^k-1) ∨ Nat.Prime (80630+2^k+1)) := ⟨23, by decide, Or.inr prime_8469239⟩
lemma w_80658 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (80658+2^k-1) ∨ Nat.Prime (80658+2^k+1)) := ⟨18, by decide, Or.inr prime_342803⟩
lemma w_81120 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (81120+2^k-1) ∨ Nat.Prime (81120+2^k+1)) := ⟨21, by decide, Or.inl prime_2178271⟩
lemma w_81778 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (81778+2^k-1) ∨ Nat.Prime (81778+2^k+1)) := ⟨15, by decide, Or.inr prime_114547⟩
lemma w_82680 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (82680+2^k-1) ∨ Nat.Prime (82680+2^k+1)) := ⟨17, by decide, Or.inl prime_213751⟩
lemma w_83148 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (83148+2^k-1) ∨ Nat.Prime (83148+2^k+1)) := ⟨17, by decide, Or.inl prime_214219⟩
lemma w_83244 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (83244+2^k-1) ∨ Nat.Prime (83244+2^k+1)) := ⟨16, by decide, Or.inr prime_148781⟩
lemma w_83568 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (83568+2^k-1) ∨ Nat.Prime (83568+2^k+1)) := ⟨17, by decide, Or.inl prime_214639⟩
lemma w_84606 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (84606+2^k-1) ∨ Nat.Prime (84606+2^k+1)) := ⟨15, by decide, Or.inl prime_117373⟩
lemma w_84738 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (84738+2^k-1) ∨ Nat.Prime (84738+2^k+1)) := ⟨21, by decide, Or.inl prime_2181889⟩
lemma w_84816 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (84816+2^k-1) ∨ Nat.Prime (84816+2^k+1)) := ⟨18, by decide, Or.inr prime_346961⟩
lemma w_85122 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (85122+2^k-1) ∨ Nat.Prime (85122+2^k+1)) := ⟨15, by decide, Or.inl prime_117889⟩
lemma w_85552 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (85552+2^k-1) ∨ Nat.Prime (85552+2^k+1)) := ⟨21, by decide, Or.inl prime_2182703⟩
lemma w_85740 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (85740+2^k-1) ∨ Nat.Prime (85740+2^k+1)) := ⟨27, by decide, Or.inl prime_134303467⟩
lemma w_85938 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (85938+2^k-1) ∨ Nat.Prime (85938+2^k+1)) := ⟨18, by decide, Or.inr prime_348083⟩
lemma w_86328 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (86328+2^k-1) ∨ Nat.Prime (86328+2^k+1)) := ⟨25, by decide, Or.inl prime_33640759⟩
lemma w_86400 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (86400+2^k-1) ∨ Nat.Prime (86400+2^k+1)) := ⟨16, by decide, Or.inr prime_151937⟩
lemma w_86442 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (86442+2^k-1) ∨ Nat.Prime (86442+2^k+1)) := ⟨18, by decide, Or.inr prime_348587⟩
lemma w_87108 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (87108+2^k-1) ∨ Nat.Prime (87108+2^k+1)) := ⟨22, by decide, Or.inr prime_4281413⟩
lemma w_87602 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (87602+2^k-1) ∨ Nat.Prime (87602+2^k+1)) := ⟨15, by decide, Or.inr prime_120371⟩
lemma w_87840 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (87840+2^k-1) ∨ Nat.Prime (87840+2^k+1)) := ⟨15, by decide, Or.inl prime_120607⟩
lemma w_87918 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (87918+2^k-1) ∨ Nat.Prime (87918+2^k+1)) := ⟨17, by decide, Or.inl prime_218989⟩
lemma w_87932 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (87932+2^k-1) ∨ Nat.Prime (87932+2^k+1)) := ⟨16, by decide, Or.inr prime_153469⟩
lemma w_87948 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (87948+2^k-1) ∨ Nat.Prime (87948+2^k+1)) := ⟨17, by decide, Or.inl prime_219019⟩
lemma w_88118 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (88118+2^k-1) ∨ Nat.Prime (88118+2^k+1)) := ⟨19, by decide, Or.inr prime_612407⟩
lemma w_88182 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (88182+2^k-1) ∨ Nat.Prime (88182+2^k+1)) := ⟨16, by decide, Or.inr prime_153719⟩
lemma w_88668 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (88668+2^k-1) ∨ Nat.Prime (88668+2^k+1)) := ⟨22, by decide, Or.inr prime_4282973⟩
lemma w_88908 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (88908+2^k-1) ∨ Nat.Prime (88908+2^k+1)) := ⟨17, by decide, Or.inl prime_219979⟩
lemma w_89698 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (89698+2^k-1) ∨ Nat.Prime (89698+2^k+1)) := ⟨17, by decide, Or.inr prime_220771⟩
lemma w_89700 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (89700+2^k-1) ∨ Nat.Prime (89700+2^k+1)) := ⟨17, by decide, Or.inl prime_220771⟩
lemma w_90426 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (90426+2^k-1) ∨ Nat.Prime (90426+2^k+1)) := ⟨17, by decide, Or.inl prime_221497⟩
lemma w_90562 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (90562+2^k-1) ∨ Nat.Prime (90562+2^k+1)) := ⟨19, by decide, Or.inl prime_614849⟩
lemma w_90766 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (90766+2^k-1) ∨ Nat.Prime (90766+2^k+1)) := ⟨18, by decide, Or.inl prime_352909⟩
lemma w_91020 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (91020+2^k-1) ∨ Nat.Prime (91020+2^k+1)) := ⟨15, by decide, Or.inl prime_123787⟩
lemma w_91038 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (91038+2^k-1) ∨ Nat.Prime (91038+2^k+1)) := ⟨17, by decide, Or.inl prime_222109⟩
lemma w_91044 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (91044+2^k-1) ∨ Nat.Prime (91044+2^k+1)) := ⟨22, by decide, Or.inr prime_4285349⟩
lemma w_91548 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (91548+2^k-1) ∨ Nat.Prime (91548+2^k+1)) := ⟨17, by decide, Or.inl prime_222619⟩
lemma w_91592 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (91592+2^k-1) ∨ Nat.Prime (91592+2^k+1)) := ⟨16, by decide, Or.inl prime_157127⟩
lemma w_91734 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (91734+2^k-1) ∨ Nat.Prime (91734+2^k+1)) := ⟨16, by decide, Or.inr prime_157271⟩
lemma w_91788 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (91788+2^k-1) ∨ Nat.Prime (91788+2^k+1)) := ⟨69, by decide, Or.inl prime_590295810358705743499⟩
lemma w_91884 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (91884+2^k-1) ∨ Nat.Prime (91884+2^k+1)) := ⟨19, by decide, Or.inl prime_616171⟩
lemma w_92208 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (92208+2^k-1) ∨ Nat.Prime (92208+2^k+1)) := ⟨18, by decide, Or.inr prime_354353⟩
lemma w_92598 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (92598+2^k-1) ∨ Nat.Prime (92598+2^k+1)) := ⟨18, by decide, Or.inr prime_354743⟩
lemma w_92838 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (92838+2^k-1) ∨ Nat.Prime (92838+2^k+1)) := ⟨18, by decide, Or.inr prime_354983⟩
lemma w_92880 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (92880+2^k-1) ∨ Nat.Prime (92880+2^k+1)) := ⟨21, by decide, Or.inl prime_2190031⟩
lemma w_92964 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (92964+2^k-1) ∨ Nat.Prime (92964+2^k+1)) := ⟨15, by decide, Or.inl prime_125731⟩
lemma w_93294 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (93294+2^k-1) ∨ Nat.Prime (93294+2^k+1)) := ⟨20, by decide, Or.inr prime_1141871⟩
lemma w_93348 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (93348+2^k-1) ∨ Nat.Prime (93348+2^k+1)) := ⟨21, by decide, Or.inl prime_2190499⟩
lemma w_93384 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (93384+2^k-1) ∨ Nat.Prime (93384+2^k+1)) := ⟨15, by decide, Or.inl prime_126151⟩
lemma w_93442 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (93442+2^k-1) ∨ Nat.Prime (93442+2^k+1)) := ⟨15, by decide, Or.inr prime_126211⟩
lemma w_93720 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (93720+2^k-1) ∨ Nat.Prime (93720+2^k+1)) := ⟨15, by decide, Or.inl prime_126487⟩
lemma w_93790 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (93790+2^k-1) ∨ Nat.Prime (93790+2^k+1)) := ⟨17, by decide, Or.inr prime_224863⟩
lemma w_94674 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (94674+2^k-1) ∨ Nat.Prime (94674+2^k+1)) := ⟨18, by decide, Or.inr prime_356819⟩
lemma w_94914 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (94914+2^k-1) ∨ Nat.Prime (94914+2^k+1)) := ⟨15, by decide, Or.inl prime_127681⟩
lemma w_95178 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (95178+2^k-1) ∨ Nat.Prime (95178+2^k+1)) := ⟨33, by decide, Or.inl prime_8590029769⟩
lemma w_96060 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (96060+2^k-1) ∨ Nat.Prime (96060+2^k+1)) := ⟨17, by decide, Or.inl prime_227131⟩
lemma w_96100 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (96100+2^k-1) ∨ Nat.Prime (96100+2^k+1)) := ⟨18, by decide, Or.inl prime_358243⟩
lemma w_96108 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (96108+2^k-1) ∨ Nat.Prime (96108+2^k+1)) := ⟨21, by decide, Or.inl prime_2193259⟩
lemma w_96138 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (96138+2^k-1) ∨ Nat.Prime (96138+2^k+1)) := ⟨25, by decide, Or.inl prime_33650569⟩
lemma w_96408 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (96408+2^k-1) ∨ Nat.Prime (96408+2^k+1)) := ⟨25, by decide, Or.inl prime_33650839⟩
lemma w_96504 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (96504+2^k-1) ∨ Nat.Prime (96504+2^k+1)) := ⟨24, by decide, Or.inr prime_16873721⟩
lemma w_96618 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (96618+2^k-1) ∨ Nat.Prime (96618+2^k+1)) := ⟨21, by decide, Or.inl prime_2193769⟩
lemma w_96712 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (96712+2^k-1) ∨ Nat.Prime (96712+2^k+1)) := ⟨19, by decide, Or.inl prime_620999⟩
lemma w_96960 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (96960+2^k-1) ∨ Nat.Prime (96960+2^k+1)) := ⟨20, by decide, Or.inr prime_1145537⟩
lemma w_97248 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (97248+2^k-1) ∨ Nat.Prime (97248+2^k+1)) := ⟨30, by decide, Or.inr prime_1073839073⟩
lemma w_97402 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (97402+2^k-1) ∨ Nat.Prime (97402+2^k+1)) := ⟨15, by decide, Or.inr prime_130171⟩
lemma w_98184 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (98184+2^k-1) ∨ Nat.Prime (98184+2^k+1)) := ⟨43, by decide, Or.inl prime_8796093120391⟩
lemma w_98334 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (98334+2^k-1) ∨ Nat.Prime (98334+2^k+1)) := ⟨15, by decide, Or.inl prime_131101⟩
lemma w_98520 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (98520+2^k-1) ∨ Nat.Prime (98520+2^k+1)) := ⟨16, by decide, Or.inr prime_164057⟩
lemma w_98718 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (98718+2^k-1) ∨ Nat.Prime (98718+2^k+1)) := ⟨18, by decide, Or.inr prime_360863⟩
lemma w_99030 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (99030+2^k-1) ∨ Nat.Prime (99030+2^k+1)) := ⟨15, by decide, Or.inl prime_131797⟩
lemma w_99738 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (99738+2^k-1) ∨ Nat.Prime (99738+2^k+1)) := ⟨21, by decide, Or.inl prime_2196889⟩
lemma w_100218 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (100218+2^k-1) ∨ Nat.Prime (100218+2^k+1)) := ⟨17, by decide, Or.inl prime_231289⟩
lemma w_100224 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (100224+2^k-1) ∨ Nat.Prime (100224+2^k+1)) := ⟨22, by decide, Or.inr prime_4294529⟩
lemma w_100368 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (100368+2^k-1) ∨ Nat.Prime (100368+2^k+1)) := ⟨37, by decide, Or.inl prime_137439053839⟩
lemma w_100524 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (100524+2^k-1) ∨ Nat.Prime (100524+2^k+1)) := ⟨24, by decide, Or.inr prime_16877741⟩
lemma w_101760 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (101760+2^k-1) ∨ Nat.Prime (101760+2^k+1)) := ⟨43, by decide, Or.inl prime_8796093123967⟩
lemma w_101964 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (101964+2^k-1) ∨ Nat.Prime (101964+2^k+1)) := ⟨15, by decide, Or.inl prime_134731⟩
lemma w_102462 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (102462+2^k-1) ∨ Nat.Prime (102462+2^k+1)) := ⟨18, by decide, Or.inr prime_364607⟩
lemma w_102510 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (102510+2^k-1) ∨ Nat.Prime (102510+2^k+1)) := ⟨15, by decide, Or.inl prime_135277⟩
lemma w_102892 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (102892+2^k-1) ∨ Nat.Prime (102892+2^k+1)) := ⟨15, by decide, Or.inr prime_135661⟩
lemma w_102932 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (102932+2^k-1) ∨ Nat.Prime (102932+2^k+1)) := ⟨15, by decide, Or.inr prime_135701⟩
lemma w_103278 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (103278+2^k-1) ∨ Nat.Prime (103278+2^k+1)) := ⟨18, by decide, Or.inr prime_365423⟩
lemma w_103308 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (103308+2^k-1) ∨ Nat.Prime (103308+2^k+1)) := ⟨21, by decide, Or.inl prime_2200459⟩
lemma w_103472 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (103472+2^k-1) ∨ Nat.Prime (103472+2^k+1)) := ⟨16, by decide, Or.inl prime_169007⟩
lemma w_103500 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (103500+2^k-1) ∨ Nat.Prime (103500+2^k+1)) := ⟨17, by decide, Or.inl prime_234571⟩
lemma w_103788 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (103788+2^k-1) ∨ Nat.Prime (103788+2^k+1)) := ⟨18, by decide, Or.inr prime_365933⟩
lemma w_103818 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (103818+2^k-1) ∨ Nat.Prime (103818+2^k+1)) := ⟨29, by decide, Or.inl prime_536974729⟩
lemma w_104418 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (104418+2^k-1) ∨ Nat.Prime (104418+2^k+1)) := ⟨17, by decide, Or.inl prime_235489⟩
lemma w_104598 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (104598+2^k-1) ∨ Nat.Prime (104598+2^k+1)) := ⟨25, by decide, Or.inl prime_33659029⟩
lemma w_104604 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (104604+2^k-1) ∨ Nat.Prime (104604+2^k+1)) := ⟨16, by decide, Or.inr prime_170141⟩
lemma w_105048 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (105048+2^k-1) ∨ Nat.Prime (105048+2^k+1)) := ⟨33, by decide, Or.inl prime_8590039639⟩
lemma w_105060 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (105060+2^k-1) ∨ Nat.Prime (105060+2^k+1)) := ⟨15, by decide, Or.inl prime_137827⟩
lemma w_105630 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (105630+2^k-1) ∨ Nat.Prime (105630+2^k+1)) := ⟨16, by decide, Or.inr prime_171167⟩
lemma w_105804 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (105804+2^k-1) ∨ Nat.Prime (105804+2^k+1)) := ⟨15, by decide, Or.inl prime_138571⟩
lemma w_105984 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (105984+2^k-1) ∨ Nat.Prime (105984+2^k+1)) := ⟨18, by decide, Or.inr prime_368129⟩
lemma w_106338 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (106338+2^k-1) ∨ Nat.Prime (106338+2^k+1)) := ⟨17, by decide, Or.inl prime_237409⟩
lemma w_106398 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (106398+2^k-1) ∨ Nat.Prime (106398+2^k+1)) := ⟨41, by decide, Or.inl prime_2199023361949⟩
lemma w_106518 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (106518+2^k-1) ∨ Nat.Prime (106518+2^k+1)) := ⟨22, by decide, Or.inr prime_4300823⟩
lemma w_106548 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (106548+2^k-1) ∨ Nat.Prime (106548+2^k+1)) := ⟨17, by decide, Or.inl prime_237619⟩
lemma w_106980 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (106980+2^k-1) ∨ Nat.Prime (106980+2^k+1)) := ⟨15, by decide, Or.inl prime_139747⟩
lemma w_107078 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (107078+2^k-1) ∨ Nat.Prime (107078+2^k+1)) := ⟨17, by decide, Or.inr prime_238151⟩
lemma w_107148 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (107148+2^k-1) ∨ Nat.Prime (107148+2^k+1)) := ⟨18, by decide, Or.inr prime_369293⟩
lemma w_107296 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (107296+2^k-1) ∨ Nat.Prime (107296+2^k+1)) := ⟨17, by decide, Or.inr prime_238369⟩
lemma w_107298 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (107298+2^k-1) ∨ Nat.Prime (107298+2^k+1)) := ⟨17, by decide, Or.inl prime_238369⟩
lemma w_107358 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (107358+2^k-1) ∨ Nat.Prime (107358+2^k+1)) := ⟨34, by decide, Or.inr prime_17179976543⟩
lemma w_107552 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (107552+2^k-1) ∨ Nat.Prime (107552+2^k+1)) := ⟨15, by decide, Or.inr prime_140321⟩
lemma w_108304 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (108304+2^k-1) ∨ Nat.Prime (108304+2^k+1)) := ⟨15, by decide, Or.inr prime_141073⟩
lemma w_108322 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (108322+2^k-1) ∨ Nat.Prime (108322+2^k+1)) := ⟨19, by decide, Or.inl prime_632609⟩
lemma w_108324 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (108324+2^k-1) ∨ Nat.Prime (108324+2^k+1)) := ⟨16, by decide, Or.inr prime_173861⟩
lemma w_108588 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (108588+2^k-1) ∨ Nat.Prime (108588+2^k+1)) := ⟨26, by decide, Or.inr prime_67217453⟩
lemma w_108654 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (108654+2^k-1) ∨ Nat.Prime (108654+2^k+1)) := ⟨19, by decide, Or.inl prime_632941⟩
lemma w_108978 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (108978+2^k-1) ∨ Nat.Prime (108978+2^k+1)) := ⟨17, by decide, Or.inl prime_240049⟩
lemma w_109172 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (109172+2^k-1) ∨ Nat.Prime (109172+2^k+1)) := ⟨15, by decide, Or.inr prime_141941⟩
lemma w_109218 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (109218+2^k-1) ∨ Nat.Prime (109218+2^k+1)) := ⟨37, by decide, Or.inl prime_137439062689⟩
lemma w_109398 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (109398+2^k-1) ∨ Nat.Prime (109398+2^k+1)) := ⟨33, by decide, Or.inl prime_8590043989⟩
lemma w_109458 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (109458+2^k-1) ∨ Nat.Prime (109458+2^k+1)) := ⟨22, by decide, Or.inr prime_4303763⟩
lemma w_109962 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (109962+2^k-1) ∨ Nat.Prime (109962+2^k+1)) := ⟨16, by decide, Or.inr prime_175499⟩
lemma w_110148 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (110148+2^k-1) ∨ Nat.Prime (110148+2^k+1)) := ⟨18, by decide, Or.inr prime_372293⟩
lemma w_110656 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (110656+2^k-1) ∨ Nat.Prime (110656+2^k+1)) := ⟨16, by decide, Or.inl prime_176191⟩
lemma w_110658 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (110658+2^k-1) ∨ Nat.Prime (110658+2^k+1)) := ⟨18, by decide, Or.inr prime_372803⟩
lemma w_111150 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (111150+2^k-1) ∨ Nat.Prime (111150+2^k+1)) := ⟨25, by decide, Or.inl prime_33665581⟩
lemma w_111192 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (111192+2^k-1) ∨ Nat.Prime (111192+2^k+1)) := ⟨21, by decide, Or.inl prime_2208343⟩
lemma w_111978 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (111978+2^k-1) ∨ Nat.Prime (111978+2^k+1)) := ⟨18, by decide, Or.inr prime_374123⟩
lemma w_112368 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (112368+2^k-1) ∨ Nat.Prime (112368+2^k+1)) := ⟨25, by decide, Or.inl prime_33666799⟩
lemma w_112668 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (112668+2^k-1) ∨ Nat.Prime (112668+2^k+1)) := ⟨25, by decide, Or.inl prime_33667099⟩
lemma w_112718 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (112718+2^k-1) ∨ Nat.Prime (112718+2^k+1)) := ⟨15, by decide, Or.inr prime_145487⟩
lemma w_112788 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (112788+2^k-1) ∨ Nat.Prime (112788+2^k+1)) := ⟨21, by decide, Or.inl prime_2209939⟩
lemma w_112968 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (112968+2^k-1) ∨ Nat.Prime (112968+2^k+1)) := ⟨18, by decide, Or.inr prime_375113⟩
lemma w_113544 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (113544+2^k-1) ∨ Nat.Prime (113544+2^k+1)) := ⟨19, by decide, Or.inl prime_637831⟩
lemma w_113628 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (113628+2^k-1) ∨ Nat.Prime (113628+2^k+1)) := ⟨18, by decide, Or.inr prime_375773⟩
lemma w_114174 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114174+2^k-1) ∨ Nat.Prime (114174+2^k+1)) := ⟨15, by decide, Or.inl prime_146941⟩
lemma w_114240 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114240+2^k-1) ∨ Nat.Prime (114240+2^k+1)) := ⟨19, by decide, Or.inl prime_638527⟩
lemma w_114300 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114300+2^k-1) ∨ Nat.Prime (114300+2^k+1)) := ⟨19, by decide, Or.inl prime_638587⟩
lemma w_114330 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114330+2^k-1) ∨ Nat.Prime (114330+2^k+1)) := ⟨15, by decide, Or.inl prime_147097⟩
lemma w_114380 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114380+2^k-1) ∨ Nat.Prime (114380+2^k+1)) := ⟨16, by decide, Or.inr prime_179917⟩
lemma w_114382 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114382+2^k-1) ∨ Nat.Prime (114382+2^k+1)) := ⟨15, by decide, Or.inr prime_147151⟩
lemma w_114438 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114438+2^k-1) ∨ Nat.Prime (114438+2^k+1)) := ⟨18, by decide, Or.inr prime_376583⟩
lemma w_114496 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114496+2^k-1) ∨ Nat.Prime (114496+2^k+1)) := ⟨15, by decide, Or.inl prime_147263⟩
lemma w_114558 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114558+2^k-1) ∨ Nat.Prime (114558+2^k+1)) := ⟨17, by decide, Or.inl prime_245629⟩
lemma w_114714 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (114714+2^k-1) ∨ Nat.Prime (114714+2^k+1)) := ⟨15, by decide, Or.inl prime_147481⟩
lemma w_115430 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (115430+2^k-1) ∨ Nat.Prime (115430+2^k+1)) := ⟨15, by decide, Or.inr prime_148199⟩
lemma w_115938 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (115938+2^k-1) ∨ Nat.Prime (115938+2^k+1)) := ⟨18, by decide, Or.inr prime_378083⟩
lemma w_116694 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (116694+2^k-1) ∨ Nat.Prime (116694+2^k+1)) := ⟨24, by decide, Or.inr prime_16893911⟩
lemma w_116778 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (116778+2^k-1) ∨ Nat.Prime (116778+2^k+1)) := ⟨90, by decide, Or.inr prime_1237940039285380274899241003⟩
lemma w_117090 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (117090+2^k-1) ∨ Nat.Prime (117090+2^k+1)) := ⟨16, by decide, Or.inr prime_182627⟩
lemma w_117294 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (117294+2^k-1) ∨ Nat.Prime (117294+2^k+1)) := ⟨15, by decide, Or.inl prime_150061⟩
lemma w_117798 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (117798+2^k-1) ∨ Nat.Prime (117798+2^k+1)) := ⟨17, by decide, Or.inl prime_248869⟩
lemma w_118068 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (118068+2^k-1) ∨ Nat.Prime (118068+2^k+1)) := ⟨41, by decide, Or.inl prime_2199023373619⟩
lemma w_118102 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (118102+2^k-1) ∨ Nat.Prime (118102+2^k+1)) := ⟨15, by decide, Or.inl prime_150869⟩
lemma w_118192 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (118192+2^k-1) ∨ Nat.Prime (118192+2^k+1)) := ⟨15, by decide, Or.inl prime_150959⟩
lemma w_118696 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (118696+2^k-1) ∨ Nat.Prime (118696+2^k+1)) := ⟨16, by decide, Or.inl prime_184231⟩
lemma w_118728 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (118728+2^k-1) ∨ Nat.Prime (118728+2^k+1)) := ⟨22, by decide, Or.inr prime_4313033⟩
lemma w_118820 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (118820+2^k-1) ∨ Nat.Prime (118820+2^k+1)) := ⟨25, by decide, Or.inr prime_33673253⟩
lemma w_119136 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (119136+2^k-1) ∨ Nat.Prime (119136+2^k+1)) := ⟨15, by decide, Or.inl prime_151903⟩
lemma w_120122 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (120122+2^k-1) ∨ Nat.Prime (120122+2^k+1)) := ⟨18, by decide, Or.inr prime_382267⟩
lemma w_120516 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (120516+2^k-1) ∨ Nat.Prime (120516+2^k+1)) := ⟨18, by decide, Or.inr prime_382661⟩
lemma w_121082 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (121082+2^k-1) ∨ Nat.Prime (121082+2^k+1)) := ⟨16, by decide, Or.inr prime_186619⟩
lemma w_121128 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (121128+2^k-1) ∨ Nat.Prime (121128+2^k+1)) := ⟨41, by decide, Or.inl prime_2199023376679⟩
lemma w_121272 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (121272+2^k-1) ∨ Nat.Prime (121272+2^k+1)) := ⟨18, by decide, Or.inr prime_383417⟩
lemma w_121580 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (121580+2^k-1) ∨ Nat.Prime (121580+2^k+1)) := ⟨18, by decide, Or.inl prime_383723⟩
lemma w_121734 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (121734+2^k-1) ∨ Nat.Prime (121734+2^k+1)) := ⟨15, by decide, Or.inl prime_154501⟩
lemma w_122238 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (122238+2^k-1) ∨ Nat.Prime (122238+2^k+1)) := ⟨18, by decide, Or.inr prime_384383⟩
lemma w_122280 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (122280+2^k-1) ∨ Nat.Prime (122280+2^k+1)) := ⟨15, by decide, Or.inl prime_155047⟩
lemma w_122640 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (122640+2^k-1) ∨ Nat.Prime (122640+2^k+1)) := ⟨19, by decide, Or.inl prime_646927⟩
lemma w_124098 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (124098+2^k-1) ∨ Nat.Prime (124098+2^k+1)) := ⟨21, by decide, Or.inl prime_2221249⟩
lemma w_124680 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (124680+2^k-1) ∨ Nat.Prime (124680+2^k+1)) := ⟨25, by decide, Or.inl prime_33679111⟩
lemma w_124868 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (124868+2^k-1) ∨ Nat.Prime (124868+2^k+1)) := ⟨15, by decide, Or.inr prime_157637⟩
lemma w_124932 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (124932+2^k-1) ∨ Nat.Prime (124932+2^k+1)) := ⟨18, by decide, Or.inr prime_387077⟩
lemma w_125064 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (125064+2^k-1) ∨ Nat.Prime (125064+2^k+1)) := ⟨15, by decide, Or.inl prime_157831⟩
lemma w_125162 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (125162+2^k-1) ∨ Nat.Prime (125162+2^k+1)) := ⟨15, by decide, Or.inr prime_157931⟩
lemma w_125472 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (125472+2^k-1) ∨ Nat.Prime (125472+2^k+1)) := ⟨20, by decide, Or.inr prime_1174049⟩
lemma w_125570 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (125570+2^k-1) ∨ Nat.Prime (125570+2^k+1)) := ⟨17, by decide, Or.inr prime_256643⟩
lemma w_125572 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (125572+2^k-1) ∨ Nat.Prime (125572+2^k+1)) := ⟨15, by decide, Or.inr prime_158341⟩
lemma w_125598 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (125598+2^k-1) ∨ Nat.Prime (125598+2^k+1)) := ⟨18, by decide, Or.inr prime_387743⟩
lemma w_125778 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (125778+2^k-1) ∨ Nat.Prime (125778+2^k+1)) := ⟨21, by decide, Or.inl prime_2222929⟩
lemma w_125844 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (125844+2^k-1) ∨ Nat.Prime (125844+2^k+1)) := ⟨15, by decide, Or.inl prime_158611⟩
lemma w_126528 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (126528+2^k-1) ∨ Nat.Prime (126528+2^k+1)) := ⟨18, by decide, Or.inr prime_388673⟩
lemma w_126642 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (126642+2^k-1) ∨ Nat.Prime (126642+2^k+1)) := ⟨17, by decide, Or.inl prime_257713⟩
lemma w_126662 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (126662+2^k-1) ∨ Nat.Prime (126662+2^k+1)) := ⟨15, by decide, Or.inr prime_159431⟩
lemma w_126768 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (126768+2^k-1) ∨ Nat.Prime (126768+2^k+1)) := ⟨38, by decide, Or.inr prime_274878033713⟩
lemma w_126800 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (126800+2^k-1) ∨ Nat.Prime (126800+2^k+1)) := ⟨15, by decide, Or.inr prime_159569⟩
lemma w_126802 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (126802+2^k-1) ∨ Nat.Prime (126802+2^k+1)) := ⟨15, by decide, Or.inl prime_159569⟩
lemma w_126804 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (126804+2^k-1) ∨ Nat.Prime (126804+2^k+1)) := ⟨15, by decide, Or.inl prime_159571⟩
lemma w_126870 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (126870+2^k-1) ∨ Nat.Prime (126870+2^k+1)) := ⟨16, by decide, Or.inr prime_192407⟩
lemma w_126978 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (126978+2^k-1) ∨ Nat.Prime (126978+2^k+1)) := ⟨25, by decide, Or.inl prime_33681409⟩
lemma w_127056 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (127056+2^k-1) ∨ Nat.Prime (127056+2^k+1)) := ⟨17, by decide, Or.inl prime_258127⟩
lemma w_127556 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (127556+2^k-1) ∨ Nat.Prime (127556+2^k+1)) := ⟨16, by decide, Or.inr prime_193093⟩
lemma w_127768 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (127768+2^k-1) ∨ Nat.Prime (127768+2^k+1)) := ⟨18, by decide, Or.inl prime_389911⟩
lemma w_127770 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (127770+2^k-1) ∨ Nat.Prime (127770+2^k+1)) := ⟨28, by decide, Or.inr prime_268563227⟩
lemma w_127884 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (127884+2^k-1) ∨ Nat.Prime (127884+2^k+1)) := ⟨15, by decide, Or.inl prime_160651⟩
lemma w_128298 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (128298+2^k-1) ∨ Nat.Prime (128298+2^k+1)) := ⟨22, by decide, Or.inr prime_4322603⟩
lemma w_128496 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (128496+2^k-1) ∨ Nat.Prime (128496+2^k+1)) := ⟨15, by decide, Or.inl prime_161263⟩
lemma w_128784 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (128784+2^k-1) ∨ Nat.Prime (128784+2^k+1)) := ⟨83, by decide, Or.inl prime_9671406556917033397778191⟩
lemma w_129140 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (129140+2^k-1) ∨ Nat.Prime (129140+2^k+1)) := ⟨17, by decide, Or.inr prime_260213⟩
lemma w_129142 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (129142+2^k-1) ∨ Nat.Prime (129142+2^k+1)) := ⟨15, by decide, Or.inr prime_161911⟩
lemma w_129210 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (129210+2^k-1) ∨ Nat.Prime (129210+2^k+1)) := ⟨15, by decide, Or.inl prime_161977⟩
lemma w_129420 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (129420+2^k-1) ∨ Nat.Prime (129420+2^k+1)) := ⟨19, by decide, Or.inl prime_653707⟩
lemma w_130030 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (130030+2^k-1) ∨ Nat.Prime (130030+2^k+1)) := ⟨17, by decide, Or.inl prime_261101⟩
lemma w_130100 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (130100+2^k-1) ∨ Nat.Prime (130100+2^k+1)) := ⟨23, by decide, Or.inr prime_8518709⟩
lemma w_130308 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (130308+2^k-1) ∨ Nat.Prime (130308+2^k+1)) := ⟨17, by decide, Or.inl prime_261379⟩
lemma w_130428 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (130428+2^k-1) ∨ Nat.Prime (130428+2^k+1)) := ⟨30, by decide, Or.inr prime_1073872253⟩
lemma w_130596 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (130596+2^k-1) ∨ Nat.Prime (130596+2^k+1)) := ⟨15, by decide, Or.inl prime_163363⟩
lemma w_130788 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (130788+2^k-1) ∨ Nat.Prime (130788+2^k+1)) := ⟨97, by decide, Or.inl prime_158456325028528675187088031459⟩
lemma w_130818 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (130818+2^k-1) ∨ Nat.Prime (130818+2^k+1)) := ⟨18, by decide, Or.inr prime_392963⟩
lemma w_130848 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (130848+2^k-1) ∨ Nat.Prime (130848+2^k+1)) := ⟨54, by decide, Or.inr prime_18014398509612833⟩
lemma w_130890 : ∃ k : ℕ, 1 ≤ k ∧ (Nat.Prime (130890+2^k-1) ∨ Nat.Prime (130890+2^k+1)) := ⟨20, by decide, Or.inr prime_1179467⟩
end OMA.T86Bank

namespace OMA.T86Bank

private lemma extra_prime_2 : Nat.Prime 2 := by decide +kernel
private lemma extra_prime_3 : Nat.Prime 3 := by decide +kernel
private lemma extra_prime_5 : Nat.Prime 5 := by decide +kernel
private lemma extra_prime_7 : Nat.Prime 7 := by decide +kernel
private lemma extra_prime_11 : Nat.Prime 11 := by decide +kernel
private lemma extra_prime_13 : Nat.Prime 13 := by decide +kernel
private lemma extra_prime_17 : Nat.Prime 17 := by decide +kernel
private lemma extra_prime_19 : Nat.Prime 19 := by decide +kernel
private lemma extra_prime_23 : Nat.Prime 23 := by decide +kernel
private lemma extra_prime_29 : Nat.Prime 29 := by decide +kernel
private lemma extra_prime_31 : Nat.Prime 31 := by decide +kernel
private lemma extra_prime_37 : Nat.Prime 37 := by decide +kernel
private lemma extra_prime_41 : Nat.Prime 41 := by decide +kernel
private lemma extra_prime_43 : Nat.Prime 43 := by decide +kernel
private lemma extra_prime_47 : Nat.Prime 47 := by decide +kernel
private lemma extra_prime_59 : Nat.Prime 59 := by decide +kernel
private lemma extra_prime_61 : Nat.Prime 61 := by decide +kernel
private lemma extra_prime_67 : Nat.Prime 67 := by decide +kernel
private lemma extra_prime_71 : Nat.Prime 71 := by decide +kernel
private lemma extra_prime_73 : Nat.Prime 73 := by decide +kernel
private lemma extra_prime_83 : Nat.Prime 83 := by decide +kernel
private lemma extra_prime_89 : Nat.Prime 89 := by decide +kernel
private lemma extra_prime_97 : Nat.Prime 97 := by decide +kernel
private lemma extra_prime_101 : Nat.Prime 101 := by decide +kernel
private lemma extra_prime_103 : Nat.Prime 103 := by decide +kernel
private lemma extra_prime_109 : Nat.Prime 109 := by decide +kernel
private lemma extra_prime_113 : Nat.Prime 113 := by decide +kernel
private lemma extra_prime_127 : Nat.Prime 127 := by decide +kernel
private lemma extra_prime_137 : Nat.Prime 137 := by decide +kernel
private lemma extra_prime_139 : Nat.Prime 139 := by decide +kernel
private lemma extra_prime_149 : Nat.Prime 149 := by decide +kernel
private lemma extra_prime_151 : Nat.Prime 151 := by decide +kernel
private lemma extra_prime_157 : Nat.Prime 157 := by decide +kernel
private lemma extra_prime_163 : Nat.Prime 163 := by decide +kernel
private lemma extra_prime_167 : Nat.Prime 167 := by decide +kernel
private lemma extra_prime_173 : Nat.Prime 173 := by decide +kernel
private lemma extra_prime_179 : Nat.Prime 179 := by decide +kernel
private lemma extra_prime_191 : Nat.Prime 191 := by decide +kernel
private lemma extra_prime_193 : Nat.Prime 193 := by decide +kernel
private lemma extra_prime_197 : Nat.Prime 197 := by decide +kernel
private lemma extra_prime_199 : Nat.Prime 199 := by
  apply lucas_fast (a:=3) 8 [2, 3, 3, 11] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_227 : Nat.Prime 227 := by
  apply lucas_fast (a:=2) 8 [2, 113] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_113]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_233 : Nat.Prime 233 := by
  apply lucas_fast (a:=3) 8 [2, 2, 2, 29] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_29]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_239 : Nat.Prime 239 := by
  apply lucas_fast (a:=7) 8 [2, 7, 17] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_17]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_241 : Nat.Prime 241 := by
  apply lucas_fast (a:=7) 8 [2, 2, 2, 2, 3, 5] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_251 : Nat.Prime 251 := by
  apply lucas_fast (a:=6) 8 [2, 5, 5, 5] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_257 : Nat.Prime 257 := by
  apply lucas_fast (a:=3) 9 [2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide) (by decide)
  · simp [extra_prime_2]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_269 : Nat.Prime 269 := by
  apply lucas_fast (a:=2) 9 [2, 2, 67] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_67]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_271 : Nat.Prime 271 := by
  apply lucas_fast (a:=6) 9 [2, 3, 3, 3, 5] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_277 : Nat.Prime 277 := by
  apply lucas_fast (a:=5) 9 [2, 2, 3, 23] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_23]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_281 : Nat.Prime 281 := by
  apply lucas_fast (a:=3) 9 [2, 2, 2, 5, 7] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_7]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_283 : Nat.Prime 283 := by
  apply lucas_fast (a:=3) 9 [2, 3, 47] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_47]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_293 : Nat.Prime 293 := by
  apply lucas_fast (a:=2) 9 [2, 2, 73] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_73]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_307 : Nat.Prime 307 := by
  apply lucas_fast (a:=5) 9 [2, 3, 3, 17] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_17]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_311 : Nat.Prime 311 := by
  apply lucas_fast (a:=17) 9 [2, 5, 31] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_31]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_313 : Nat.Prime 313 := by
  apply lucas_fast (a:=10) 9 [2, 2, 2, 3, 13] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_13]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_331 : Nat.Prime 331 := by
  apply lucas_fast (a:=3) 9 [2, 3, 5, 11] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_11]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_347 : Nat.Prime 347 := by
  apply lucas_fast (a:=2) 9 [2, 173] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_173]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_349 : Nat.Prime 349 := by
  apply lucas_fast (a:=2) 9 [2, 2, 3, 29] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_29]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_367 : Nat.Prime 367 := by
  apply lucas_fast (a:=6) 9 [2, 3, 61] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_61]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_419 : Nat.Prime 419 := by
  apply lucas_fast (a:=2) 9 [2, 11, 19] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_11, extra_prime_19]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_431 : Nat.Prime 431 := by
  apply lucas_fast (a:=7) 9 [2, 5, 43] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_43]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_433 : Nat.Prime 433 := by
  apply lucas_fast (a:=5) 9 [2, 2, 2, 2, 3, 3, 3] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_449 : Nat.Prime 449 := by
  apply lucas_fast (a:=3) 9 [2, 2, 2, 2, 2, 2, 7] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_461 : Nat.Prime 461 := by
  apply lucas_fast (a:=2) 9 [2, 2, 5, 23] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_23]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_467 : Nat.Prime 467 := by
  apply lucas_fast (a:=2) 9 [2, 233] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_233]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_479 : Nat.Prime 479 := by
  apply lucas_fast (a:=13) 9 [2, 239] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_239]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_509 : Nat.Prime 509 := by
  apply lucas_fast (a:=2) 9 [2, 2, 127] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_127]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_523 : Nat.Prime 523 := by
  apply lucas_fast (a:=2) 10 [2, 3, 3, 29] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_29]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_541 : Nat.Prime 541 := by
  apply lucas_fast (a:=2) 10 [2, 2, 3, 3, 3, 5] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_569 : Nat.Prime 569 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 71] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_71]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_601 : Nat.Prime 601 := by
  apply lucas_fast (a:=7) 10 [2, 2, 2, 3, 5, 5] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_773 : Nat.Prime 773 := by
  apply lucas_fast (a:=2) 10 [2, 2, 193] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_193]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_809 : Nat.Prime 809 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 101] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_101]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_811 : Nat.Prime 811 := by
  apply lucas_fast (a:=3) 10 [2, 3, 3, 3, 3, 5] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_821 : Nat.Prime 821 := by
  apply lucas_fast (a:=2) 10 [2, 2, 5, 41] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_41]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_829 : Nat.Prime 829 := by
  apply lucas_fast (a:=2) 10 [2, 2, 3, 3, 23] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_23]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_839 : Nat.Prime 839 := by
  apply lucas_fast (a:=11) 10 [2, 419] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_419]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_863 : Nat.Prime 863 := by
  apply lucas_fast (a:=5) 10 [2, 431] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_431]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_929 : Nat.Prime 929 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 2, 2, 29] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_29]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_941 : Nat.Prime 941 := by
  apply lucas_fast (a:=2) 10 [2, 2, 5, 47] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_47]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_977 : Nat.Prime 977 := by
  apply lucas_fast (a:=3) 10 [2, 2, 2, 2, 61] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_61]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_997 : Nat.Prime 997 := by
  apply lucas_fast (a:=7) 10 [2, 2, 3, 83] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_83]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1091 : Nat.Prime 1091 := by
  apply lucas_fast (a:=2) 11 [2, 5, 109] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_109]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1151 : Nat.Prime 1151 := by
  apply lucas_fast (a:=17) 11 [2, 5, 5, 23] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_23]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1163 : Nat.Prime 1163 := by
  apply lucas_fast (a:=5) 11 [2, 7, 83] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_83]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1213 : Nat.Prime 1213 := by
  apply lucas_fast (a:=2) 11 [2, 2, 3, 101] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_101]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1429 : Nat.Prime 1429 := by
  apply lucas_fast (a:=6) 11 [2, 2, 3, 7, 17] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_17]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1433 : Nat.Prime 1433 := by
  apply lucas_fast (a:=3) 11 [2, 2, 2, 179] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_179]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1451 : Nat.Prime 1451 := by
  apply lucas_fast (a:=2) 11 [2, 5, 5, 29] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_29]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1483 : Nat.Prime 1483 := by
  apply lucas_fast (a:=2) 11 [2, 3, 13, 19] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_13, extra_prime_19]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1511 : Nat.Prime 1511 := by
  apply lucas_fast (a:=11) 11 [2, 5, 151] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_151]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1619 : Nat.Prime 1619 := by
  apply lucas_fast (a:=2) 11 [2, 809] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_809]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1621 : Nat.Prime 1621 := by
  apply lucas_fast (a:=2) 11 [2, 2, 3, 3, 3, 3, 5] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1889 : Nat.Prime 1889 := by
  apply lucas_fast (a:=3) 11 [2, 2, 2, 2, 2, 59] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_59]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1901 : Nat.Prime 1901 := by
  apply lucas_fast (a:=2) 11 [2, 2, 5, 5, 19] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_19]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1933 : Nat.Prime 1933 := by
  apply lucas_fast (a:=5) 11 [2, 2, 3, 7, 23] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_23]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_2029 : Nat.Prime 2029 := by
  apply lucas_fast (a:=2) 11 [2, 2, 3, 13, 13] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_13]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_2083 : Nat.Prime 2083 := by
  apply lucas_fast (a:=2) 12 [2, 3, 347] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_347]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_2143 : Nat.Prime 2143 := by
  apply lucas_fast (a:=3) 12 [2, 3, 3, 7, 17] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_17]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_2339 : Nat.Prime 2339 := by
  apply lucas_fast (a:=2) 12 [2, 7, 167] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_167]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_2803 : Nat.Prime 2803 := by
  apply lucas_fast (a:=2) 12 [2, 3, 467] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_467]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_3023 : Nat.Prime 3023 := by
  apply lucas_fast (a:=5) 12 [2, 1511] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_1511]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_3217 : Nat.Prime 3217 := by
  apply lucas_fast (a:=5) 12 [2, 2, 2, 2, 3, 67] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_67]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_3593 : Nat.Prime 3593 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 449] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_449]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_3803 : Nat.Prime 3803 := by
  apply lucas_fast (a:=2) 12 [2, 1901] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_1901]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_3889 : Nat.Prime 3889 := by
  apply lucas_fast (a:=11) 12 [2, 2, 2, 2, 3, 3, 3, 3, 3] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4073 : Nat.Prime 4073 := by
  apply lucas_fast (a:=3) 12 [2, 2, 2, 509] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_509]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4397 : Nat.Prime 4397 := by
  apply lucas_fast (a:=2) 13 [2, 2, 7, 157] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_157]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4481 : Nat.Prime 4481 := by
  apply lucas_fast (a:=3) 13 [2, 2, 2, 2, 2, 2, 2, 5, 7] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_7]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4603 : Nat.Prime 4603 := by
  apply lucas_fast (a:=2) 13 [2, 3, 13, 59] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_13, extra_prime_59]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4639 : Nat.Prime 4639 := by
  apply lucas_fast (a:=3) 13 [2, 3, 773] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_773]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4649 : Nat.Prime 4649 := by
  apply lucas_fast (a:=3) 13 [2, 2, 2, 7, 83] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_83]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4679 : Nat.Prime 4679 := by
  apply lucas_fast (a:=11) 13 [2, 2339] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_2339]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4969 : Nat.Prime 4969 := by
  apply lucas_fast (a:=11) 13 [2, 2, 2, 3, 3, 3, 23] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_23]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_5113 : Nat.Prime 5113 := by
  apply lucas_fast (a:=19) 13 [2, 2, 2, 3, 3, 71] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_71]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_5197 : Nat.Prime 5197 := by
  apply lucas_fast (a:=7) 13 [2, 2, 3, 433] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_433]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_5437 : Nat.Prime 5437 := by
  apply lucas_fast (a:=5) 13 [2, 2, 3, 3, 151] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_151]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_6047 : Nat.Prime 6047 := by
  apply lucas_fast (a:=5) 13 [2, 3023] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3023]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_6469 : Nat.Prime 6469 := by
  apply lucas_fast (a:=2) 13 [2, 2, 3, 7, 7, 11] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_11]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_7039 : Nat.Prime 7039 := by
  apply lucas_fast (a:=3) 13 [2, 3, 3, 17, 23] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_17, extra_prime_23]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_7057 : Nat.Prime 7057 := by
  apply lucas_fast (a:=5) 13 [2, 2, 2, 2, 3, 3, 7, 7] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_7129 : Nat.Prime 7129 := by
  apply lucas_fast (a:=7) 13 [2, 2, 2, 3, 3, 3, 3, 11] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_7151 : Nat.Prime 7151 := by
  apply lucas_fast (a:=7) 13 [2, 5, 5, 11, 13] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_11, extra_prime_13]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_7213 : Nat.Prime 7213 := by
  apply lucas_fast (a:=5) 13 [2, 2, 3, 601] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_601]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_7369 : Nat.Prime 7369 := by
  apply lucas_fast (a:=7) 13 [2, 2, 2, 3, 307] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_307]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_7549 : Nat.Prime 7549 := by
  apply lucas_fast (a:=2) 13 [2, 2, 3, 17, 37] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_17, extra_prime_37]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_8111 : Nat.Prime 8111 := by
  apply lucas_fast (a:=11) 13 [2, 5, 811] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_811]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_8311 : Nat.Prime 8311 := by
  apply lucas_fast (a:=3) 14 [2, 3, 5, 277] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_277]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_8419 : Nat.Prime 8419 := by
  apply lucas_fast (a:=3) 14 [2, 3, 23, 61] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_23, extra_prime_61]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_8641 : Nat.Prime 8641 := by
  apply lucas_fast (a:=17) 14 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_9629 : Nat.Prime 9629 := by
  apply lucas_fast (a:=2) 14 [2, 2, 29, 83] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_29, extra_prime_83]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_10223 : Nat.Prime 10223 := by
  apply lucas_fast (a:=5) 14 [2, 19, 269] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_19, extra_prime_269]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_11027 : Nat.Prime 11027 := by
  apply lucas_fast (a:=2) 14 [2, 37, 149] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_37, extra_prime_149]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_11299 : Nat.Prime 11299 := by
  apply lucas_fast (a:=3) 14 [2, 3, 7, 269] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_269]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_11497 : Nat.Prime 11497 := by
  apply lucas_fast (a:=7) 14 [2, 2, 2, 3, 479] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_479]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_14303 : Nat.Prime 14303 := by
  apply lucas_fast (a:=5) 14 [2, 7151] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7151]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_18787 : Nat.Prime 18787 := by
  apply lucas_fast (a:=2) 15 [2, 3, 31, 101] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_31, extra_prime_101]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_22079 : Nat.Prime 22079 := by
  apply lucas_fast (a:=7) 15 [2, 7, 19, 83] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_19, extra_prime_83]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_22679 : Nat.Prime 22679 := by
  apply lucas_fast (a:=13) 15 [2, 17, 23, 29] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_17, extra_prime_23, extra_prime_29]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_25147 : Nat.Prime 25147 := by
  apply lucas_fast (a:=2) 15 [2, 3, 3, 11, 127] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11, extra_prime_127]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_27109 : Nat.Prime 27109 := by
  apply lucas_fast (a:=7) 15 [2, 2, 3, 3, 3, 251] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_251]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_28517 : Nat.Prime 28517 := by
  apply lucas_fast (a:=2) 15 [2, 2, 7129] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7129]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_29021 : Nat.Prime 29021 := by
  apply lucas_fast (a:=2) 15 [2, 2, 5, 1451] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_1451]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_29423 : Nat.Prime 29423 := by
  apply lucas_fast (a:=5) 15 [2, 47, 313] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_47, extra_prime_313]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_30197 : Nat.Prime 30197 := by
  apply lucas_fast (a:=2) 15 [2, 2, 7549] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7549]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_30493 : Nat.Prime 30493 := by
  apply lucas_fast (a:=6) 15 [2, 2, 3, 3, 7, 11, 11] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_11]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_46273 : Nat.Prime 46273 := by
  apply lucas_fast (a:=5) 16 [2, 2, 2, 2, 2, 2, 3, 241] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_241]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_50051 : Nat.Prime 50051 := by
  apply lucas_fast (a:=2) 16 [2, 5, 5, 7, 11, 13] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_7, extra_prime_11, extra_prime_13]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_50423 : Nat.Prime 50423 := by
  apply lucas_fast (a:=5) 16 [2, 17, 1483] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_17, extra_prime_1483]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_54101 : Nat.Prime 54101 := by
  apply lucas_fast (a:=3) 16 [2, 2, 5, 5, 541] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_541]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_58043 : Nat.Prime 58043 := by
  apply lucas_fast (a:=2) 16 [2, 29021] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_29021]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_74779 : Nat.Prime 74779 := by
  apply lucas_fast (a:=2) 17 [2, 3, 11, 11, 103] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11, extra_prime_103]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_88919 : Nat.Prime 88919 := by
  apply lucas_fast (a:=23) 17 [2, 23, 1933] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_23, extra_prime_1933]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_99733 : Nat.Prime 99733 := by
  apply lucas_fast (a:=2) 17 [2, 2, 3, 8311] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_8311]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_131321 : Nat.Prime 131321 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 5, 7, 7, 67] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_7, extra_prime_67]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_164299 : Nat.Prime 164299 := by
  apply lucas_fast (a:=2) 18 [2, 3, 139, 197] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_139, extra_prime_197]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_167423 : Nat.Prime 167423 := by
  apply lucas_fast (a:=5) 18 [2, 97, 863] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_97, extra_prime_863]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_167521 : Nat.Prime 167521 := by
  apply lucas_fast (a:=11) 18 [2, 2, 2, 2, 2, 3, 5, 349] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_349]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_171637 : Nat.Prime 171637 := by
  apply lucas_fast (a:=2) 18 [2, 2, 3, 14303] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_14303]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_174091 : Nat.Prime 174091 := by
  apply lucas_fast (a:=3) 18 [2, 3, 5, 7, 829] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_7, extra_prime_829]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_176857 : Nat.Prime 176857 := by
  apply lucas_fast (a:=5) 18 [2, 2, 2, 3, 7369] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7369]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_177839 : Nat.Prime 177839 := by
  apply lucas_fast (a:=7) 18 [2, 88919] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_88919]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_181183 : Nat.Prime 181183 := by
  apply lucas_fast (a:=3) 18 [2, 3, 30197] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_30197]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_197597 : Nat.Prime 197597 := by
  apply lucas_fast (a:=2) 18 [2, 2, 7, 7057] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_7057]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_197711 : Nat.Prime 197711 := by
  apply lucas_fast (a:=13) 18 [2, 5, 17, 1163] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_17, extra_prime_1163]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_198941 : Nat.Prime 198941 := by
  apply lucas_fast (a:=3) 18 [2, 2, 5, 7, 7, 7, 29] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_7, extra_prime_29]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_202441 : Nat.Prime 202441 := by
  apply lucas_fast (a:=11) 18 [2, 2, 2, 3, 5, 7, 241] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_7, extra_prime_241]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_202577 : Nat.Prime 202577 := by
  apply lucas_fast (a:=3) 18 [2, 2, 2, 2, 11, 1151] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_11, extra_prime_1151]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_204461 : Nat.Prime 204461 := by
  apply lucas_fast (a:=3) 18 [2, 2, 5, 10223] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_10223]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_204557 : Nat.Prime 204557 := by
  apply lucas_fast (a:=2) 18 [2, 2, 11, 4649] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_11, extra_prime_4649]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_205297 : Nat.Prime 205297 := by
  apply lucas_fast (a:=10) 18 [2, 2, 2, 2, 3, 7, 13, 47] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_13, extra_prime_47]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_213827 : Nat.Prime 213827 := by
  apply lucas_fast (a:=2) 18 [2, 17, 19, 331] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_17, extra_prime_19, extra_prime_331]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_214087 : Nat.Prime 214087 := by
  apply lucas_fast (a:=3) 18 [2, 3, 31, 1151] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_31, extra_prime_1151]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_262643 : Nat.Prime 262643 := by
  apply lucas_fast (a:=2) 19 [2, 131321] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_131321]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_264949 : Nat.Prime 264949 := by
  apply lucas_fast (a:=2) 19 [2, 2, 3, 22079] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_22079]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_265459 : Nat.Prime 265459 := by
  apply lucas_fast (a:=2) 19 [2, 3, 151, 293] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_151, extra_prime_293]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_265729 : Nat.Prime 265729 := by
  apply lucas_fast (a:=19) 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 173] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_173]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_267829 : Nat.Prime 267829 := by
  apply lucas_fast (a:=10) 19 [2, 2, 3, 11, 2029] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11, extra_prime_2029]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_268819 : Nat.Prime 268819 := by
  apply lucas_fast (a:=2) 19 [2, 3, 11, 4073] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11, extra_prime_4073]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_269089 : Nat.Prime 269089 := by
  apply lucas_fast (a:=13) 19 [2, 2, 2, 2, 2, 3, 2803] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_2803]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_270229 : Nat.Prime 270229 := by
  apply lucas_fast (a:=13) 19 [2, 2, 3, 7, 3217] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_3217]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_272959 : Nat.Prime 272959 := by
  apply lucas_fast (a:=3) 19 [2, 3, 7, 67, 97] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_67, extra_prime_97]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_276181 : Nat.Prime 276181 := by
  apply lucas_fast (a:=10) 19 [2, 2, 3, 5, 4603] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_4603]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_277639 : Nat.Prime 277639 := by
  apply lucas_fast (a:=3) 19 [2, 3, 46273] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_46273]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_279949 : Nat.Prime 279949 := by
  apply lucas_fast (a:=6) 19 [2, 2, 3, 41, 569] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_41, extra_prime_569]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_280009 : Nat.Prime 280009 := by
  apply lucas_fast (a:=13) 19 [2, 2, 2, 3, 3, 3889] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_3889]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_280639 : Nat.Prime 280639 := by
  apply lucas_fast (a:=6) 19 [2, 3, 3, 3, 5197] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5197]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_317717 : Nat.Prime 317717 := by
  apply lucas_fast (a:=2) 19 [2, 2, 7, 7, 1621] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_1621]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_348259 : Nat.Prime 348259 := by
  apply lucas_fast (a:=2) 19 [2, 3, 58043] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_58043]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_395513 : Nat.Prime 395513 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 13, 3803] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_13, extra_prime_3803]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_397073 : Nat.Prime 397073 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 2, 13, 23, 83] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_13, extra_prime_23, extra_prime_83]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_398129 : Nat.Prime 398129 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 2, 149, 167] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_149, extra_prime_167]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_398933 : Nat.Prime 398933 := by
  apply lucas_fast (a:=2) 19 [2, 2, 99733] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_99733]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_399239 : Nat.Prime 399239 := by
  apply lucas_fast (a:=11) 19 [2, 7, 28517] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_28517]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_399937 : Nat.Prime 399937 := by
  apply lucas_fast (a:=5) 19 [2, 2, 2, 2, 2, 2, 3, 2083] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_2083]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_400291 : Nat.Prime 400291 := by
  apply lucas_fast (a:=2) 19 [2, 3, 5, 11, 1213] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_11, extra_prime_1213]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_400409 : Nat.Prime 400409 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 50051] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_50051]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_401993 : Nat.Prime 401993 := by
  apply lucas_fast (a:=3) 19 [2, 2, 2, 109, 461] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_109, extra_prime_461]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_408223 : Nat.Prime 408223 := by
  apply lucas_fast (a:=3) 19 [2, 3, 3, 22679] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_22679]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_408263 : Nat.Prime 408263 := by
  apply lucas_fast (a:=5) 19 [2, 29, 7039] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_29, extra_prime_7039]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_410789 : Nat.Prime 410789 := by
  apply lucas_fast (a:=12) 19 [2, 2, 7, 17, 863] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_17, extra_prime_863]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_411923 : Nat.Prime 411923 := by
  apply lucas_fast (a:=2) 19 [2, 7, 29423] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_29423]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_412253 : Nat.Prime 412253 := by
  apply lucas_fast (a:=2) 19 [2, 2, 23, 4481] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_23, extra_prime_4481]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_468049 : Nat.Prime 468049 := by
  apply lucas_fast (a:=11) 19 [2, 2, 2, 2, 3, 7, 7, 199] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_199]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_561667 : Nat.Prime 561667 := by
  apply lucas_fast (a:=3) 20 [2, 3, 7, 43, 311] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_43, extra_prime_311]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_604589 : Nat.Prime 604589 := by
  apply lucas_fast (a:=2) 20 [2, 2, 17, 17, 523] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_17, extra_prime_523]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_667351 : Nat.Prime 667351 := by
  apply lucas_fast (a:=3) 20 [2, 3, 3, 5, 5, 1483] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_1483]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_668617 : Nat.Prime 668617 := by
  apply lucas_fast (a:=5) 20 [2, 2, 2, 3, 13, 2143] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_13, extra_prime_2143]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_722243 : Nat.Prime 722243 := by
  apply lucas_fast (a:=2) 20 [2, 331, 1091] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_331, extra_prime_1091]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_751217 : Nat.Prime 751217 := by
  apply lucas_fast (a:=3) 20 [2, 2, 2, 2, 29, 1619] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_29, extra_prime_1619]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1186217 : Nat.Prime 1186217 := by
  apply lucas_fast (a:=3) 21 [2, 2, 2, 29, 5113] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_29, extra_prime_5113]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1191941 : Nat.Prime 1191941 := by
  apply lucas_fast (a:=2) 21 [2, 2, 5, 61, 977] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_61, extra_prime_977]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1271029 : Nat.Prime 1271029 := by
  apply lucas_fast (a:=10) 21 [2, 2, 3, 11, 9629] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11, extra_prime_9629]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1462627 : Nat.Prime 1462627 := by
  apply lucas_fast (a:=11) 21 [2, 3, 3, 11, 83, 89] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11, extra_prime_83, extra_prime_89]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_2247109 : Nat.Prime 2247109 := by
  apply lucas_fast (a:=6) 22 [2, 2, 3, 199, 941] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_199, extra_prime_941]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_2247439 : Nat.Prime 2247439 := by
  apply lucas_fast (a:=6) 22 [2, 3, 31, 43, 281] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_31, extra_prime_43, extra_prime_281]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4327283 : Nat.Prime 4327283 := by
  apply lucas_fast (a:=2) 23 [2, 17, 137, 929] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_17, extra_prime_137, extra_prime_929]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4328413 : Nat.Prime 4328413 := by
  apply lucas_fast (a:=2) 23 [2, 2, 3, 11, 11, 11, 271] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11, extra_prime_271]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4336379 : Nat.Prime 4336379 := by
  apply lucas_fast (a:=2) 23 [2, 43, 50423] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_43, extra_prime_50423]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4337183 : Nat.Prime 4337183 := by
  apply lucas_fast (a:=5) 23 [2, 29, 74779] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_29, extra_prime_74779]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_5084117 : Nat.Prime 5084117 := by
  apply lucas_fast (a:=2) 23 [2, 2, 1271029] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_1271029]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_8461793 : Nat.Prime 8461793 := by
  apply lucas_fast (a:=3) 24 [2, 2, 2, 2, 2, 23, 11497] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_23, extra_prime_11497]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_8529299 : Nat.Prime 8529299 := by
  apply lucas_fast (a:=2) 24 [2, 227, 18787] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_227, extra_prime_18787]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_16812223 : Nat.Prime 16812223 := by
  apply lucas_fast (a:=3) 25 [2, 3, 7, 400291] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_400291]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_16923587 : Nat.Prime 16923587 := by
  apply lucas_fast (a:=2) 25 [2, 8461793] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_8461793]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_26170057 : Nat.Prime 26170057 := by
  apply lucas_fast (a:=5) 25 [2, 2, 2, 3, 3, 11, 173, 191] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11, extra_prime_173, extra_prime_191]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_26856997 : Nat.Prime 26856997 := by
  apply lucas_fast (a:=5) 25 [2, 2, 3, 89, 25147] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_89, extra_prime_25147]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_33623231 : Nat.Prime 33623231 := by
  apply lucas_fast (a:=13) 26 [2, 5, 109, 109, 283] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_109, extra_prime_283]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_33687211 : Nat.Prime 33687211 := by
  apply lucas_fast (a:=2) 26 [2, 3, 5, 83, 83, 163] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_83, extra_prime_163]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_33692839 : Nat.Prime 33692839 := by
  apply lucas_fast (a:=13) 26 [2, 3, 23, 29, 8419] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_23, extra_prime_29, extra_prime_8419]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_33693619 : Nat.Prime 33693619 := by
  apply lucas_fast (a:=2) 26 [2, 3, 7, 71, 11299] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_71, extra_prime_11299]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_33699529 : Nat.Prime 33699529 := by
  apply lucas_fast (a:=7) 26 [2, 2, 2, 3, 3, 468049] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_468049]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_33700021 : Nat.Prime 33700021 := by
  apply lucas_fast (a:=2) 26 [2, 2, 3, 5, 561667] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_5, extra_prime_561667]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_33700039 : Nat.Prime 33700039 := by
  apply lucas_fast (a:=3) 26 [2, 3, 31, 181183] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_31, extra_prime_181183]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_44739587 : Nat.Prime 44739587 := by
  apply lucas_fast (a:=2) 26 [2, 37, 604589] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_37, extra_prime_604589]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_67109407 : Nat.Prime 67109407 := by
  apply lucas_fast (a:=3) 27 [2, 3, 7, 13, 19, 6469] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7, extra_prime_13, extra_prime_19, extra_prime_6469]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_67246463 : Nat.Prime 67246463 := by
  apply lucas_fast (a:=5) 27 [2, 33623231] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_33623231]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_67246589 : Nat.Prime 67246589 := by
  apply lucas_fast (a:=2) 27 [2, 2, 3593, 4679] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3593, extra_prime_4679]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_67248893 : Nat.Prime 67248893 := by
  apply lucas_fast (a:=2) 27 [2, 2, 16812223] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_16812223]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_67256513 : Nat.Prime 67256513 := by
  apply lucas_fast (a:=3) 27 [2, 2, 2, 2, 2, 2, 239, 4397] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_239, extra_prime_4397]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_79549573 : Nat.Prime 79549573 := by
  apply lucas_fast (a:=2) 27 [2, 2, 3, 1429, 4639] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_1429, extra_prime_4639]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_104680229 : Nat.Prime 104680229 := by
  apply lucas_fast (a:=2) 27 [2, 2, 26170057] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_26170057]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_118447853 : Nat.Prime 118447853 := by
  apply lucas_fast (a:=3) 27 [2, 2, 41, 722243] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_41, extra_prime_722243]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_134509469 : Nat.Prime 134509469 := by
  apply lucas_fast (a:=2) 28 [2, 2, 67, 83, 6047] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_67, extra_prime_83, extra_prime_6047]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_268437523 : Nat.Prime 268437523 := by
  apply lucas_fast (a:=2) 29 [2, 3, 44739587] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_44739587]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_268569971 : Nat.Prime 268569971 := by
  apply lucas_fast (a:=2) 29 [2, 5, 26856997] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_26856997]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_477297439 : Nat.Prime 477297439 := by
  apply lucas_fast (a:=21) 29 [2, 3, 79549573] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_79549573]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_537015379 : Nat.Prime 537015379 := by
  apply lucas_fast (a:=2) 30 [2, 3, 257, 348259] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_257, extra_prime_348259]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_4772974391 : Nat.Prime 4772974391 := by
  apply lucas_fast (a:=11) 33 [2, 5, 477297439] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_477297439]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_8590077109 : Nat.Prime 8590077109 := by
  apply lucas_fast (a:=2) 34 [2, 2, 3, 3, 3, 7213, 11027] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_7213, extra_prime_11027]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_8590083049 : Nat.Prime 8590083049 := by
  apply lucas_fast (a:=19) 34 [2, 2, 2, 3, 3, 3, 3, 3, 163, 27109] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_163, extra_prime_27109]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_17180001473 : Nat.Prime 17180001473 := by
  apply lucas_fast (a:=3) 35 [2, 2, 2, 2, 2, 2, 268437523] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_268437523]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_17180008193 : Nat.Prime 17180008193 := by
  apply lucas_fast (a:=3) 35 [2, 2, 2, 2, 2, 2, 2, 2, 67109407] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_67109407]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_17180016743 : Nat.Prime 17180016743 := by
  apply lucas_fast (a:=5) 35 [2, 7, 839, 1462627] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_7, extra_prime_839, extra_prime_1462627]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_1138292810147 : Nat.Prime 1138292810147 := by
  apply lucas_fast (a:=2) 41 [2, 5437, 104680229] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5437, extra_prime_104680229]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_16678068287921 : Nat.Prime 16678068287921 := by
  apply lucas_fast (a:=3) 44 [2, 2, 2, 2, 5, 13, 367, 1433, 30493] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_5, extra_prime_13, extra_prime_367, extra_prime_1433, extra_prime_30493]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_116521320055843 : Nat.Prime 116521320055843 := by
  apply lucas_fast (a:=2) 47 [2, 3, 3, 13, 23, 83, 821, 317717] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_13, extra_prime_23, extra_prime_83, extra_prime_821, extra_prime_317717]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_281474976850787 : Nat.Prime 281474976850787 := by
  apply lucas_fast (a:=2) 49 [2, 17, 37, 1889, 118447853] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_17, extra_prime_37, extra_prime_1889, extra_prime_118447853]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_288230376151850723 : Nat.Prime 288230376151850723 := by
  apply lucas_fast (a:=2) 59 [2, 8641, 16678068287921] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_8641, extra_prime_16678068287921]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_9223372036854922057 : Nat.Prime 9223372036854922057 := by
  apply lucas_fast (a:=13) 64 [2, 2, 2, 3, 11, 173, 4969, 54101, 751217] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_11, extra_prime_173, extra_prime_4969, extra_prime_54101, extra_prime_751217]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_590295810358705790299 : Nat.Prime 590295810358705790299 := by
  apply lucas_fast (a:=2) 70 [2, 3, 17, 5084117, 1138292810147] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_17, extra_prime_5084117, extra_prime_1138292810147]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_14518714321960041107770649917088777027977 : Nat.Prime 14518714321960041107770649917088777027977 := by
  apply lucas_fast (a:=10) 134 [2, 2, 2, 3, 997, 8111, 134509469, 4772974391, 116521320055843] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_997, extra_prime_8111, extra_prime_134509469, extra_prime_4772974391, extra_prime_116521320055843]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_87112285931760246646623899502532662167863 : Nat.Prime 87112285931760246646623899502532662167863 := by
  apply lucas_fast (a:=5) 137 [2, 3, 14518714321960041107770649917088777027977] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_3, extra_prime_14518714321960041107770649917088777027977]
  · decide +kernel
  · decide +kernel
private lemma extra_prime_348449143727040986586495598010130648671453 : Nat.Prime 348449143727040986586495598010130648671453 := by
  apply lucas_fast (a:=2) 139 [2, 2, 87112285931760246646623899502532662167863] (by decide) (by decide) (by decide)
  · simp [extra_prime_2, extra_prime_87112285931760246646623899502532662167863]
  · decide +kernel
  · decide +kernel
lemma w_131532 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (131532+2^k-1) ∨ Nat.Prime (131532+2^k+1)) := ⟨15, by decide, Or.inl extra_prime_164299⟩
lemma w_131570 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (131570+2^k-1) ∨ Nat.Prime (131570+2^k+1)) := ⟨17, by decide, Or.inr extra_prime_262643⟩
lemma w_132060 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (132060+2^k-1) ∨ Nat.Prime (132060+2^k+1)) := ⟨16, by decide, Or.inr extra_prime_197597⟩
lemma w_132174 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (132174+2^k-1) ∨ Nat.Prime (132174+2^k+1)) := ⟨16, by decide, Or.inr extra_prime_197711⟩
lemma w_132288 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (132288+2^k-1) ∨ Nat.Prime (132288+2^k+1)) := ⟨34, by decide, Or.inr extra_prime_17180001473⟩
lemma w_132780 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (132780+2^k-1) ∨ Nat.Prime (132780+2^k+1)) := ⟨25, by decide, Or.inl extra_prime_33687211⟩
lemma w_132978 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (132978+2^k-1) ∨ Nat.Prime (132978+2^k+1)) := ⟨22, by decide, Or.inr extra_prime_4327283⟩
lemma w_133368 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (133368+2^k-1) ∨ Nat.Prime (133368+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_395513⟩
lemma w_133404 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (133404+2^k-1) ∨ Nat.Prime (133404+2^k+1)) := ⟨16, by decide, Or.inr extra_prime_198941⟩
lemma w_133878 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (133878+2^k-1) ∨ Nat.Prime (133878+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_264949⟩
lemma w_134110 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (134110+2^k-1) ∨ Nat.Prime (134110+2^k+1)) := ⟨22, by decide, Or.inl extra_prime_4328413⟩
lemma w_134388 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (134388+2^k-1) ∨ Nat.Prime (134388+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_265459⟩
lemma w_134514 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (134514+2^k-1) ∨ Nat.Prime (134514+2^k+1)) := ⟨28, by decide, Or.inr extra_prime_268569971⟩
lemma w_134656 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (134656+2^k-1) ∨ Nat.Prime (134656+2^k+1)) := ⟨15, by decide, Or.inl extra_prime_167423⟩
lemma w_134658 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (134658+2^k-1) ∨ Nat.Prime (134658+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_265729⟩
lemma w_134754 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (134754+2^k-1) ∨ Nat.Prime (134754+2^k+1)) := ⟨15, by decide, Or.inl extra_prime_167521⟩
lemma w_134928 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (134928+2^k-1) ∨ Nat.Prime (134928+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_397073⟩
lemma w_135986 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (135986+2^k-1) ∨ Nat.Prime (135986+2^k+1)) := ⟨18, by decide, Or.inl extra_prime_398129⟩
lemma w_136758 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (136758+2^k-1) ∨ Nat.Prime (136758+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_267829⟩
lemma w_136788 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (136788+2^k-1) ∨ Nat.Prime (136788+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_398933⟩
lemma w_136906 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (136906+2^k-1) ∨ Nat.Prime (136906+2^k+1)) := ⟨16, by decide, Or.inl extra_prime_202441⟩
lemma w_137040 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (137040+2^k-1) ∨ Nat.Prime (137040+2^k+1)) := ⟨16, by decide, Or.inr extra_prime_202577⟩
lemma w_137094 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (137094+2^k-1) ∨ Nat.Prime (137094+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_399239⟩
lemma w_137598 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (137598+2^k-1) ∨ Nat.Prime (137598+2^k+1)) := ⟨26, by decide, Or.inr extra_prime_67246463⟩
lemma w_137640 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (137640+2^k-1) ∨ Nat.Prime (137640+2^k+1)) := ⟨20, by decide, Or.inr extra_prime_1186217⟩
lemma w_137724 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (137724+2^k-1) ∨ Nat.Prime (137724+2^k+1)) := ⟨26, by decide, Or.inr extra_prime_67246589⟩
lemma w_137748 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (137748+2^k-1) ∨ Nat.Prime (137748+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_268819⟩
lemma w_137792 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (137792+2^k-1) ∨ Nat.Prime (137792+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_399937⟩
lemma w_138018 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (138018+2^k-1) ∨ Nat.Prime (138018+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_269089⟩
lemma w_138264 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (138264+2^k-1) ∨ Nat.Prime (138264+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_400409⟩
lemma w_138408 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (138408+2^k-1) ∨ Nat.Prime (138408+2^k+1)) := ⟨25, by decide, Or.inl extra_prime_33692839⟩
lemma w_138588 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (138588+2^k-1) ∨ Nat.Prime (138588+2^k+1)) := ⟨69, by decide, Or.inl extra_prime_590295810358705790299⟩
lemma w_138870 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (138870+2^k-1) ∨ Nat.Prime (138870+2^k+1)) := ⟨15, by decide, Or.inl extra_prime_171637⟩
lemma w_138924 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (138924+2^k-1) ∨ Nat.Prime (138924+2^k+1)) := ⟨16, by decide, Or.inr extra_prime_204461⟩
lemma w_138978 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (138978+2^k-1) ∨ Nat.Prime (138978+2^k+1)) := ⟨58, by decide, Or.inr extra_prime_288230376151850723⟩
lemma w_139008 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (139008+2^k-1) ∨ Nat.Prime (139008+2^k+1)) := ⟨34, by decide, Or.inr extra_prime_17180008193⟩
lemma w_139022 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (139022+2^k-1) ∨ Nat.Prime (139022+2^k+1)) := ⟨16, by decide, Or.inl extra_prime_204557⟩
lemma w_139158 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (139158+2^k-1) ∨ Nat.Prime (139158+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_270229⟩
lemma w_139188 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (139188+2^k-1) ∨ Nat.Prime (139188+2^k+1)) := ⟨25, by decide, Or.inl extra_prime_33693619⟩
lemma w_139760 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (139760+2^k-1) ∨ Nat.Prime (139760+2^k+1)) := ⟨16, by decide, Or.inr extra_prime_205297⟩
lemma w_139848 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (139848+2^k-1) ∨ Nat.Prime (139848+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_401993⟩
lemma w_140028 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (140028+2^k-1) ∨ Nat.Prime (140028+2^k+1)) := ⟨26, by decide, Or.inr extra_prime_67248893⟩
lemma w_140130 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (140130+2^k-1) ∨ Nat.Prime (140130+2^k+1)) := ⟨48, by decide, Or.inr extra_prime_281474976850787⟩
lemma w_140508 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (140508+2^k-1) ∨ Nat.Prime (140508+2^k+1)) := ⟨138, by decide, Or.inr extra_prime_348449143727040986586495598010130648671453⟩
lemma w_140690 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (140690+2^k-1) ∨ Nat.Prime (140690+2^k+1)) := ⟨23, by decide, Or.inr extra_prime_8529299⟩
lemma w_140692 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (140692+2^k-1) ∨ Nat.Prime (140692+2^k+1)) := ⟨23, by decide, Or.inl extra_prime_8529299⟩
lemma w_141324 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (141324+2^k-1) ∨ Nat.Prime (141324+2^k+1)) := ⟨15, by decide, Or.inl extra_prime_174091⟩
lemma w_141888 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (141888+2^k-1) ∨ Nat.Prime (141888+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_272959⟩
lemma w_142074 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (142074+2^k-1) ∨ Nat.Prime (142074+2^k+1)) := ⟨22, by decide, Or.inr extra_prime_4336379⟩
lemma w_142518 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (142518+2^k-1) ∨ Nat.Prime (142518+2^k+1)) := ⟨33, by decide, Or.inl extra_prime_8590077109⟩
lemma w_142878 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (142878+2^k-1) ∨ Nat.Prime (142878+2^k+1)) := ⟨22, by decide, Or.inr extra_prime_4337183⟩
lemma w_143064 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (143064+2^k-1) ∨ Nat.Prime (143064+2^k+1)) := ⟨19, by decide, Or.inl extra_prime_667351⟩
lemma w_143364 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (143364+2^k-1) ∨ Nat.Prime (143364+2^k+1)) := ⟨20, by decide, Or.inr extra_prime_1191941⟩
lemma w_144090 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (144090+2^k-1) ∨ Nat.Prime (144090+2^k+1)) := ⟨15, by decide, Or.inl extra_prime_176857⟩
lemma w_144330 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (144330+2^k-1) ∨ Nat.Prime (144330+2^k+1)) := ⟨19, by decide, Or.inl extra_prime_668617⟩
lemma w_144468 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (144468+2^k-1) ∨ Nat.Prime (144468+2^k+1)) := ⟨29, by decide, Or.inl extra_prime_537015379⟩
lemma w_145072 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (145072+2^k-1) ∨ Nat.Prime (145072+2^k+1)) := ⟨15, by decide, Or.inl extra_prime_177839⟩
lemma w_145098 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (145098+2^k-1) ∨ Nat.Prime (145098+2^k+1)) := ⟨25, by decide, Or.inl extra_prime_33699529⟩
lemma w_145110 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (145110+2^k-1) ∨ Nat.Prime (145110+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_276181⟩
lemma w_145590 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (145590+2^k-1) ∨ Nat.Prime (145590+2^k+1)) := ⟨25, by decide, Or.inl extra_prime_33700021⟩
lemma w_145608 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (145608+2^k-1) ∨ Nat.Prime (145608+2^k+1)) := ⟨25, by decide, Or.inl extra_prime_33700039⟩
lemma w_146080 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (146080+2^k-1) ∨ Nat.Prime (146080+2^k+1)) := ⟨18, by decide, Or.inl extra_prime_408223⟩
lemma w_146118 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (146118+2^k-1) ∨ Nat.Prime (146118+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_408263⟩
lemma w_146250 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (146250+2^k-1) ∨ Nat.Prime (146250+2^k+1)) := ⟨63, by decide, Or.inl extra_prime_9223372036854922057⟩
lemma w_146370 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (146370+2^k-1) ∨ Nat.Prime (146370+2^k+1)) := ⟨24, by decide, Or.inr extra_prime_16923587⟩
lemma w_146568 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (146568+2^k-1) ∨ Nat.Prime (146568+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_277639⟩
lemma w_147558 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (147558+2^k-1) ∨ Nat.Prime (147558+2^k+1)) := ⟨34, by decide, Or.inr extra_prime_17180016743⟩
lemma w_147648 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (147648+2^k-1) ∨ Nat.Prime (147648+2^k+1)) := ⟨26, by decide, Or.inr extra_prime_67256513⟩
lemma w_148290 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (148290+2^k-1) ∨ Nat.Prime (148290+2^k+1)) := ⟨16, by decide, Or.inr extra_prime_213827⟩
lemma w_148458 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (148458+2^k-1) ∨ Nat.Prime (148458+2^k+1)) := ⟨33, by decide, Or.inl extra_prime_8590083049⟩
lemma w_148550 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (148550+2^k-1) ∨ Nat.Prime (148550+2^k+1)) := ⟨16, by decide, Or.inr extra_prime_214087⟩
lemma w_148552 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (148552+2^k-1) ∨ Nat.Prime (148552+2^k+1)) := ⟨16, by decide, Or.inl extra_prime_214087⟩
lemma w_148644 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (148644+2^k-1) ∨ Nat.Prime (148644+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_410789⟩
lemma w_148878 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (148878+2^k-1) ∨ Nat.Prime (148878+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_279949⟩
lemma w_148938 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (148938+2^k-1) ∨ Nat.Prime (148938+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_280009⟩
lemma w_149568 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (149568+2^k-1) ∨ Nat.Prime (149568+2^k+1)) := ⟨17, by decide, Or.inl extra_prime_280639⟩
lemma w_149778 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (149778+2^k-1) ∨ Nat.Prime (149778+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_411923⟩
lemma w_149958 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (149958+2^k-1) ∨ Nat.Prime (149958+2^k+1)) := ⟨21, by decide, Or.inl extra_prime_2247109⟩
lemma w_150108 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (150108+2^k-1) ∨ Nat.Prime (150108+2^k+1)) := ⟨18, by decide, Or.inr extra_prime_412253⟩
lemma w_150288 : ∃ k : ℕ, 1≤k ∧ (Nat.Prime (150288+2^k-1) ∨ Nat.Prime (150288+2^k+1)) := ⟨21, by decide, Or.inl extra_prime_2247439⟩
end OMA.T86Bank

namespace OMA.T86SolPrime

def params150504 : List (ℕ × ℕ) := [(0,409), (1,409), (2,409), (3,409), (4,409), (5,409), (6,409), (7,409), (8,409), (9,409), (10,409), (11,409), (12,409), (13,409)]

def exceptions150504 : ℕ → List ℕ
  | 0 => [669, 2424, 2964, 3444, 3984, 3985, 5289, 5994, 6026]
  | 1 => [443, 518, 715, 716, 1184, 1208, 1316, 1703, 1787, 2018, 2783, 3038, 3293, 3539, 3550, 3824, 5138, 5204, 5303, 5554, 5858, 6248]
  | 2 => [208, 473, 592, 982, 1042, 1057, 1132, 1187, 1188, 1348, 1387, 1867, 1927, 1949, 2202, 2377, 2407, 2458, 2662, 3007, 3142, 3733, 3819, 4450, 4492, 4918, 5044, 5074, 5275, 5304, 5513, 5527, 5539]
  | 3 => [144, 193, 447, 823, 824, 1158, 1209, 1284, 1344, 1461, 1971, 2211, 2454, 3022, 3092, 3093, 3486, 3546, 3695, 3733, 3882, 3915, 4011, 4056, 4124, 4266, 4267, 4363, 4401, 4513, 4521, 4776, 5031, 5046, 5062, 5337, 5529, 5541, 5604, 5668]
  | 4 => [218, 230, 1055, 1505, 1544, 1644, 1670, 1745, 2001, 2210, 2345, 2483, 2660, 2855, 2870, 3023, 3293, 3416, 3492, 3650, 3668, 4157, 4178, 4226, 4311, 4318, 4325, 4346, 4835, 4910, 4973, 5123, 5285, 5315, 5537, 5795, 5900, 5992, 6005, 6110, 6173]
  | 5 => [304, 775, 910, 1645, 1720, 1744, 1885, 1924, 1975, 2464, 2471, 2644, 2645, 2689, 2917, 2989, 3034, 3190, 3626, 4168, 4195, 4390, 4745, 4942, 5185, 5602, 5764, 5812, 5976]
  | 6 => [21, 78, 189, 273, 395, 459, 680, 693, 804, 1014, 1072, 1518, 1779, 2268, 2379, 2388, 2451, 2568, 2632, 2689, 2703, 2934, 3263, 3714, 3948, 3996, 4158, 4677, 4743, 4782, 4935, 5150, 5244, 5343, 5538, 5574, 5595, 5928, 6175]
  | 7 => [23, 62, 69, 77, 162, 194, 437, 557, 952, 953, 1316, 1384, 1486, 1613, 1622, 1625, 1877, 1899, 1970, 1997, 2045, 2207, 2402, 2522, 2543, 2585, 2750, 2777, 2795, 2824, 2963, 2998, 3440, 3560, 3692, 4133, 4153, 4157, 4172, 4307, 4355, 4412, 4459, 4583, 4727, 4804, 5195, 5270, 5363, 5462, 5618, 5972, 6212, 6215]
  | 8 => [16, 94, 712, 814, 1063, 1087, 1278, 1298, 1471, 1486, 1568, 1582, 1726, 1741, 2041, 2131, 2134, 2356, 2362, 2647, 2734, 2824, 3001, 3031, 3091, 3106, 3322, 3371, 3406, 3480, 3481, 3511, 3608, 3984, 3993, 3994, 4126, 4159, 4321, 4418, 4441, 4531, 4561, 4813, 4906, 5160, 5161, 5407, 5428, 5821, 6016, 6166, 6191, 6226]
  | 9 => [45, 333, 375, 648, 681, 711, 726, 751, 752, 780, 809, 840, 918, 1276, 1530, 1908, 1950, 2106, 2208, 2460, 2595, 2612, 2657, 2909, 2925, 2971, 3129, 3622, 3819, 4102, 4125, 4197, 4351, 4428, 4680, 4701, 4881, 5610, 5901, 5995, 6027, 6093, 6142]
  | 10 => [26, 75, 76, 89, 179, 212, 554, 611, 621, 674, 690, 691, 692, 725, 779, 818, 1068, 1174, 1175, 1232, 1439, 1538, 1682, 1860, 1861, 1895, 2000, 2305, 2340, 2444, 2504, 2588, 2684, 2699, 2714, 2735, 3056, 3075, 3320, 3377, 3434, 3680, 3779, 3974, 3992, 4229, 4345, 4484, 4547, 4618, 4619, 4667, 4754, 5283, 5669, 5684, 5743, 5810, 5837, 6089, 6110, 6152, 6164, 6186]
  | 11 => [28, 151, 223, 313, 454, 481, 508, 523, 530, 598, 613, 899, 943, 1033, 1084, 1273, 1364, 1365, 1681, 1963, 2056, 2278, 2458, 2551, 2701, 3064, 3184, 3253, 3555, 3568, 3574, 3814, 3823, 4059, 4078, 4144, 4204, 4303, 4798, 4843, 5164, 5248, 5294, 5295, 5341, 5458, 5488, 5803, 5908, 5998, 6073, 6163]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_0 : survivor (0*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 0) = survivor (0*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_1 : survivor (1*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 1) = survivor (1*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_2 : survivor (2*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 2) = survivor (2*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_3 : survivor (3*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 3) = survivor (3*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_4 : survivor (4*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 4) = survivor (4*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_5 : survivor (5*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 5) = survivor (5*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_6 : survivor (6*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 6) = survivor (6*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_7 : survivor (7*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 7) = survivor (7*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_8 : survivor (8*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 8) = survivor (8*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_9 : survivor (9*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 9) = survivor (9*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_10 : survivor (10*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 10) = survivor (10*6271) 6271 params150504 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma mask150504_11 : survivor (11*6271) 6271 params150504 &&&
    exceptionMask (exceptions150504 11) = survivor (11*6271) 6271 params150504 := by
  decide +kernel

lemma checkedMask150504 {b : ℕ} (hb : b < 12) :
    survivor (b*6271) 6271 params150504 &&& exceptionMask (exceptions150504 b) =
    survivor (b*6271) 6271 params150504 := by
  interval_cases b
  · exact mask150504_0
  · exact mask150504_1
  · exact mask150504_2
  · exact mask150504_3
  · exact mask150504_4
  · exact mask150504_5
  · exact mask150504_6
  · exact mask150504_7
  · exact mask150504_8
  · exact mask150504_9
  · exact mask150504_10
  · exact mask150504_11

lemma checkedParams150504 {b : ℕ} (hb : b < 12) :
    ∀ q ∈ params150504, 2*(b*6271+6271)+2^(q.1+1)+1 ≤ q.2*q.2 := by
  intro q hq
  have hcheck : (params150504.all fun q => decide (q.1 < 14 ∧ q.2 = 409)) = true := by decide
  have ⟨ha,hr⟩ := of_decide_eq_true (List.all_eq_true.mp hcheck q hq)
  have hpow : (2:ℕ)^(q.1+1) ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hr]
  omega

end OMA.T86SolPrime

namespace OMA.T86SolPrime

private lemma cover_of_bank {m : ℕ}
    (h : ∃ k : ℕ, 1 ≤ k ∧ ((m+2^k-1).Prime ∨ (m+2^k+1).Prime)) : coverWitness m := by
  rcases h with ⟨k,hk,hminus|hplus⟩
  · exact ⟨k,hk,Or.inr (Or.inl hminus)⟩
  · exact ⟨k,hk,Or.inl hplus⟩

private lemma checkedExceptions150504 {b : ℕ} (hb : b < 12) :
    ∀ j ∈ exceptions150504 b, coverWitness (2*(b*6271+j)) := by
  interval_cases b
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_1338
    · exact cover_of_bank OMA.T86Bank.w_4848
    · exact cover_of_bank OMA.T86Bank.w_5928
    · exact cover_of_bank OMA.T86Bank.w_6888
    · exact cover_of_bank OMA.T86Bank.w_7968
    · exact cover_of_bank OMA.T86Bank.w_7970
    · exact cover_of_bank OMA.T86Bank.w_10578
    · exact cover_of_bank OMA.T86Bank.w_11988
    · exact cover_of_bank OMA.T86Bank.w_12052
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_13428
    · exact cover_of_bank OMA.T86Bank.w_13578
    · exact cover_of_bank OMA.T86Bank.w_13972
    · exact cover_of_bank OMA.T86Bank.w_13974
    · exact cover_of_bank OMA.T86Bank.w_14910
    · exact cover_of_bank OMA.T86Bank.w_14958
    · exact cover_of_bank OMA.T86Bank.w_15174
    · exact cover_of_bank OMA.T86Bank.w_15948
    · exact cover_of_bank OMA.T86Bank.w_16116
    · exact cover_of_bank OMA.T86Bank.w_16578
    · exact cover_of_bank OMA.T86Bank.w_18108
    · exact cover_of_bank OMA.T86Bank.w_18618
    · exact cover_of_bank OMA.T86Bank.w_19128
    · exact cover_of_bank OMA.T86Bank.w_19620
    · exact cover_of_bank OMA.T86Bank.w_19642
    · exact cover_of_bank OMA.T86Bank.w_20190
    · exact cover_of_bank OMA.T86Bank.w_22818
    · exact cover_of_bank OMA.T86Bank.w_22950
    · exact cover_of_bank OMA.T86Bank.w_23148
    · exact cover_of_bank OMA.T86Bank.w_23650
    · exact cover_of_bank OMA.T86Bank.w_24258
    · exact cover_of_bank OMA.T86Bank.w_25038
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_25500
    · exact cover_of_bank OMA.T86Bank.w_26030
    · exact cover_of_bank OMA.T86Bank.w_26268
    · exact cover_of_bank OMA.T86Bank.w_27048
    · exact cover_of_bank OMA.T86Bank.w_27168
    · exact cover_of_bank OMA.T86Bank.w_27198
    · exact cover_of_bank OMA.T86Bank.w_27348
    · exact cover_of_bank OMA.T86Bank.w_27458
    · exact cover_of_bank OMA.T86Bank.w_27460
    · exact cover_of_bank OMA.T86Bank.w_27780
    · exact cover_of_bank OMA.T86Bank.w_27858
    · exact cover_of_bank OMA.T86Bank.w_28818
    · exact cover_of_bank OMA.T86Bank.w_28938
    · exact cover_of_bank OMA.T86Bank.w_28982
    · exact cover_of_bank OMA.T86Bank.w_29488
    · exact cover_of_bank OMA.T86Bank.w_29838
    · exact cover_of_bank OMA.T86Bank.w_29898
    · exact cover_of_bank OMA.T86Bank.w_30000
    · exact cover_of_bank OMA.T86Bank.w_30408
    · exact cover_of_bank OMA.T86Bank.w_31098
    · exact cover_of_bank OMA.T86Bank.w_31368
    · exact cover_of_bank OMA.T86Bank.w_32550
    · exact cover_of_bank OMA.T86Bank.w_32722
    · exact cover_of_bank OMA.T86Bank.w_33984
    · exact cover_of_bank OMA.T86Bank.w_34068
    · exact cover_of_bank OMA.T86Bank.w_34920
    · exact cover_of_bank OMA.T86Bank.w_35172
    · exact cover_of_bank OMA.T86Bank.w_35232
    · exact cover_of_bank OMA.T86Bank.w_35634
    · exact cover_of_bank OMA.T86Bank.w_35692
    · exact cover_of_bank OMA.T86Bank.w_36110
    · exact cover_of_bank OMA.T86Bank.w_36138
    · exact cover_of_bank OMA.T86Bank.w_36162
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_37914
    · exact cover_of_bank OMA.T86Bank.w_38012
    · exact cover_of_bank OMA.T86Bank.w_38520
    · exact cover_of_bank OMA.T86Bank.w_39272
    · exact cover_of_bank OMA.T86Bank.w_39274
    · exact cover_of_bank OMA.T86Bank.w_39942
    · exact cover_of_bank OMA.T86Bank.w_40044
    · exact cover_of_bank OMA.T86Bank.w_40194
    · exact cover_of_bank OMA.T86Bank.w_40314
    · exact cover_of_bank OMA.T86Bank.w_40548
    · exact cover_of_bank OMA.T86Bank.w_41568
    · exact cover_of_bank OMA.T86Bank.w_42048
    · exact cover_of_bank OMA.T86Bank.w_42534
    · exact cover_of_bank OMA.T86Bank.w_43670
    · exact cover_of_bank OMA.T86Bank.w_43810
    · exact cover_of_bank OMA.T86Bank.w_43812
    · exact cover_of_bank OMA.T86Bank.w_44598
    · exact cover_of_bank OMA.T86Bank.w_44718
    · exact cover_of_bank OMA.T86Bank.w_45016
    · exact cover_of_bank OMA.T86Bank.w_45092
    · exact cover_of_bank OMA.T86Bank.w_45390
    · exact cover_of_bank OMA.T86Bank.w_45456
    · exact cover_of_bank OMA.T86Bank.w_45648
    · exact cover_of_bank OMA.T86Bank.w_45738
    · exact cover_of_bank OMA.T86Bank.w_45874
    · exact cover_of_bank OMA.T86Bank.w_46158
    · exact cover_of_bank OMA.T86Bank.w_46160
    · exact cover_of_bank OMA.T86Bank.w_46352
    · exact cover_of_bank OMA.T86Bank.w_46428
    · exact cover_of_bank OMA.T86Bank.w_46652
    · exact cover_of_bank OMA.T86Bank.w_46668
    · exact cover_of_bank OMA.T86Bank.w_47178
    · exact cover_of_bank OMA.T86Bank.w_47688
    · exact cover_of_bank OMA.T86Bank.w_47718
    · exact cover_of_bank OMA.T86Bank.w_47750
    · exact cover_of_bank OMA.T86Bank.w_48300
    · exact cover_of_bank OMA.T86Bank.w_48684
    · exact cover_of_bank OMA.T86Bank.w_48708
    · exact cover_of_bank OMA.T86Bank.w_48834
    · exact cover_of_bank OMA.T86Bank.w_48962
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_50604
    · exact cover_of_bank OMA.T86Bank.w_50628
    · exact cover_of_bank OMA.T86Bank.w_52278
    · exact cover_of_bank OMA.T86Bank.w_53178
    · exact cover_of_bank OMA.T86Bank.w_53256
    · exact cover_of_bank OMA.T86Bank.w_53456
    · exact cover_of_bank OMA.T86Bank.w_53508
    · exact cover_of_bank OMA.T86Bank.w_53658
    · exact cover_of_bank OMA.T86Bank.w_54170
    · exact cover_of_bank OMA.T86Bank.w_54588
    · exact cover_of_bank OMA.T86Bank.w_54858
    · exact cover_of_bank OMA.T86Bank.w_55134
    · exact cover_of_bank OMA.T86Bank.w_55488
    · exact cover_of_bank OMA.T86Bank.w_55878
    · exact cover_of_bank OMA.T86Bank.w_55908
    · exact cover_of_bank OMA.T86Bank.w_56214
    · exact cover_of_bank OMA.T86Bank.w_56754
    · exact cover_of_bank OMA.T86Bank.w_57000
    · exact cover_of_bank OMA.T86Bank.w_57152
    · exact cover_of_bank OMA.T86Bank.w_57468
    · exact cover_of_bank OMA.T86Bank.w_57504
    · exact cover_of_bank OMA.T86Bank.w_58482
    · exact cover_of_bank OMA.T86Bank.w_58524
    · exact cover_of_bank OMA.T86Bank.w_58620
    · exact cover_of_bank OMA.T86Bank.w_58790
    · exact cover_of_bank OMA.T86Bank.w_58804
    · exact cover_of_bank OMA.T86Bank.w_58818
    · exact cover_of_bank OMA.T86Bank.w_58860
    · exact cover_of_bank OMA.T86Bank.w_59838
    · exact cover_of_bank OMA.T86Bank.w_59988
    · exact cover_of_bank OMA.T86Bank.w_60114
    · exact cover_of_bank OMA.T86Bank.w_60414
    · exact cover_of_bank OMA.T86Bank.w_60738
    · exact cover_of_bank OMA.T86Bank.w_60798
    · exact cover_of_bank OMA.T86Bank.w_61242
    · exact cover_of_bank OMA.T86Bank.w_61758
    · exact cover_of_bank OMA.T86Bank.w_61968
    · exact cover_of_bank OMA.T86Bank.w_62152
    · exact cover_of_bank OMA.T86Bank.w_62178
    · exact cover_of_bank OMA.T86Bank.w_62388
    · exact cover_of_bank OMA.T86Bank.w_62514
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_63318
    · exact cover_of_bank OMA.T86Bank.w_64260
    · exact cover_of_bank OMA.T86Bank.w_64530
    · exact cover_of_bank OMA.T86Bank.w_66000
    · exact cover_of_bank OMA.T86Bank.w_66150
    · exact cover_of_bank OMA.T86Bank.w_66198
    · exact cover_of_bank OMA.T86Bank.w_66480
    · exact cover_of_bank OMA.T86Bank.w_66558
    · exact cover_of_bank OMA.T86Bank.w_66660
    · exact cover_of_bank OMA.T86Bank.w_67638
    · exact cover_of_bank OMA.T86Bank.w_67652
    · exact cover_of_bank OMA.T86Bank.w_67998
    · exact cover_of_bank OMA.T86Bank.w_68000
    · exact cover_of_bank OMA.T86Bank.w_68088
    · exact cover_of_bank OMA.T86Bank.w_68544
    · exact cover_of_bank OMA.T86Bank.w_68688
    · exact cover_of_bank OMA.T86Bank.w_68778
    · exact cover_of_bank OMA.T86Bank.w_69090
    · exact cover_of_bank OMA.T86Bank.w_69962
    · exact cover_of_bank OMA.T86Bank.w_71046
    · exact cover_of_bank OMA.T86Bank.w_71100
    · exact cover_of_bank OMA.T86Bank.w_71490
    · exact cover_of_bank OMA.T86Bank.w_72200
    · exact cover_of_bank OMA.T86Bank.w_72594
    · exact cover_of_bank OMA.T86Bank.w_73080
    · exact cover_of_bank OMA.T86Bank.w_73914
    · exact cover_of_bank OMA.T86Bank.w_74238
    · exact cover_of_bank OMA.T86Bank.w_74334
    · exact cover_of_bank OMA.T86Bank.w_74662
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_75294
    · exact cover_of_bank OMA.T86Bank.w_75408
    · exact cover_of_bank OMA.T86Bank.w_75630
    · exact cover_of_bank OMA.T86Bank.w_75798
    · exact cover_of_bank OMA.T86Bank.w_76042
    · exact cover_of_bank OMA.T86Bank.w_76170
    · exact cover_of_bank OMA.T86Bank.w_76612
    · exact cover_of_bank OMA.T86Bank.w_76638
    · exact cover_of_bank OMA.T86Bank.w_76860
    · exact cover_of_bank OMA.T86Bank.w_77280
    · exact cover_of_bank OMA.T86Bank.w_77396
    · exact cover_of_bank OMA.T86Bank.w_78288
    · exact cover_of_bank OMA.T86Bank.w_78810
    · exact cover_of_bank OMA.T86Bank.w_79788
    · exact cover_of_bank OMA.T86Bank.w_80010
    · exact cover_of_bank OMA.T86Bank.w_80028
    · exact cover_of_bank OMA.T86Bank.w_80154
    · exact cover_of_bank OMA.T86Bank.w_80388
    · exact cover_of_bank OMA.T86Bank.w_80516
    · exact cover_of_bank OMA.T86Bank.w_80630
    · exact cover_of_bank OMA.T86Bank.w_80658
    · exact cover_of_bank OMA.T86Bank.w_81120
    · exact cover_of_bank OMA.T86Bank.w_81778
    · exact cover_of_bank OMA.T86Bank.w_82680
    · exact cover_of_bank OMA.T86Bank.w_83148
    · exact cover_of_bank OMA.T86Bank.w_83244
    · exact cover_of_bank OMA.T86Bank.w_83568
    · exact cover_of_bank OMA.T86Bank.w_84606
    · exact cover_of_bank OMA.T86Bank.w_84738
    · exact cover_of_bank OMA.T86Bank.w_84816
    · exact cover_of_bank OMA.T86Bank.w_85122
    · exact cover_of_bank OMA.T86Bank.w_85552
    · exact cover_of_bank OMA.T86Bank.w_85740
    · exact cover_of_bank OMA.T86Bank.w_85938
    · exact cover_of_bank OMA.T86Bank.w_86328
    · exact cover_of_bank OMA.T86Bank.w_86400
    · exact cover_of_bank OMA.T86Bank.w_86442
    · exact cover_of_bank OMA.T86Bank.w_87108
    · exact cover_of_bank OMA.T86Bank.w_87602
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_87840
    · exact cover_of_bank OMA.T86Bank.w_87918
    · exact cover_of_bank OMA.T86Bank.w_87932
    · exact cover_of_bank OMA.T86Bank.w_87948
    · exact cover_of_bank OMA.T86Bank.w_88118
    · exact cover_of_bank OMA.T86Bank.w_88182
    · exact cover_of_bank OMA.T86Bank.w_88668
    · exact cover_of_bank OMA.T86Bank.w_88908
    · exact cover_of_bank OMA.T86Bank.w_89698
    · exact cover_of_bank OMA.T86Bank.w_89700
    · exact cover_of_bank OMA.T86Bank.w_90426
    · exact cover_of_bank OMA.T86Bank.w_90562
    · exact cover_of_bank OMA.T86Bank.w_90766
    · exact cover_of_bank OMA.T86Bank.w_91020
    · exact cover_of_bank OMA.T86Bank.w_91038
    · exact cover_of_bank OMA.T86Bank.w_91044
    · exact cover_of_bank OMA.T86Bank.w_91548
    · exact cover_of_bank OMA.T86Bank.w_91592
    · exact cover_of_bank OMA.T86Bank.w_91734
    · exact cover_of_bank OMA.T86Bank.w_91788
    · exact cover_of_bank OMA.T86Bank.w_91884
    · exact cover_of_bank OMA.T86Bank.w_92208
    · exact cover_of_bank OMA.T86Bank.w_92598
    · exact cover_of_bank OMA.T86Bank.w_92838
    · exact cover_of_bank OMA.T86Bank.w_92880
    · exact cover_of_bank OMA.T86Bank.w_92964
    · exact cover_of_bank OMA.T86Bank.w_93294
    · exact cover_of_bank OMA.T86Bank.w_93348
    · exact cover_of_bank OMA.T86Bank.w_93384
    · exact cover_of_bank OMA.T86Bank.w_93442
    · exact cover_of_bank OMA.T86Bank.w_93720
    · exact cover_of_bank OMA.T86Bank.w_93790
    · exact cover_of_bank OMA.T86Bank.w_94674
    · exact cover_of_bank OMA.T86Bank.w_94914
    · exact cover_of_bank OMA.T86Bank.w_95178
    · exact cover_of_bank OMA.T86Bank.w_96060
    · exact cover_of_bank OMA.T86Bank.w_96100
    · exact cover_of_bank OMA.T86Bank.w_96108
    · exact cover_of_bank OMA.T86Bank.w_96138
    · exact cover_of_bank OMA.T86Bank.w_96408
    · exact cover_of_bank OMA.T86Bank.w_96504
    · exact cover_of_bank OMA.T86Bank.w_96618
    · exact cover_of_bank OMA.T86Bank.w_96712
    · exact cover_of_bank OMA.T86Bank.w_96960
    · exact cover_of_bank OMA.T86Bank.w_97248
    · exact cover_of_bank OMA.T86Bank.w_97402
    · exact cover_of_bank OMA.T86Bank.w_98184
    · exact cover_of_bank OMA.T86Bank.w_98334
    · exact cover_of_bank OMA.T86Bank.w_98520
    · exact cover_of_bank OMA.T86Bank.w_98718
    · exact cover_of_bank OMA.T86Bank.w_99030
    · exact cover_of_bank OMA.T86Bank.w_99738
    · exact cover_of_bank OMA.T86Bank.w_100218
    · exact cover_of_bank OMA.T86Bank.w_100224
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_100368
    · exact cover_of_bank OMA.T86Bank.w_100524
    · exact cover_of_bank OMA.T86Bank.w_101760
    · exact cover_of_bank OMA.T86Bank.w_101964
    · exact cover_of_bank OMA.T86Bank.w_102462
    · exact cover_of_bank OMA.T86Bank.w_102510
    · exact cover_of_bank OMA.T86Bank.w_102892
    · exact cover_of_bank OMA.T86Bank.w_102932
    · exact cover_of_bank OMA.T86Bank.w_103278
    · exact cover_of_bank OMA.T86Bank.w_103308
    · exact cover_of_bank OMA.T86Bank.w_103472
    · exact cover_of_bank OMA.T86Bank.w_103500
    · exact cover_of_bank OMA.T86Bank.w_103788
    · exact cover_of_bank OMA.T86Bank.w_103818
    · exact cover_of_bank OMA.T86Bank.w_104418
    · exact cover_of_bank OMA.T86Bank.w_104598
    · exact cover_of_bank OMA.T86Bank.w_104604
    · exact cover_of_bank OMA.T86Bank.w_105048
    · exact cover_of_bank OMA.T86Bank.w_105060
    · exact cover_of_bank OMA.T86Bank.w_105630
    · exact cover_of_bank OMA.T86Bank.w_105804
    · exact cover_of_bank OMA.T86Bank.w_105984
    · exact cover_of_bank OMA.T86Bank.w_106338
    · exact cover_of_bank OMA.T86Bank.w_106398
    · exact cover_of_bank OMA.T86Bank.w_106518
    · exact cover_of_bank OMA.T86Bank.w_106548
    · exact cover_of_bank OMA.T86Bank.w_106980
    · exact cover_of_bank OMA.T86Bank.w_107078
    · exact cover_of_bank OMA.T86Bank.w_107148
    · exact cover_of_bank OMA.T86Bank.w_107296
    · exact cover_of_bank OMA.T86Bank.w_107298
    · exact cover_of_bank OMA.T86Bank.w_107358
    · exact cover_of_bank OMA.T86Bank.w_107552
    · exact cover_of_bank OMA.T86Bank.w_108304
    · exact cover_of_bank OMA.T86Bank.w_108322
    · exact cover_of_bank OMA.T86Bank.w_108324
    · exact cover_of_bank OMA.T86Bank.w_108588
    · exact cover_of_bank OMA.T86Bank.w_108654
    · exact cover_of_bank OMA.T86Bank.w_108978
    · exact cover_of_bank OMA.T86Bank.w_109172
    · exact cover_of_bank OMA.T86Bank.w_109218
    · exact cover_of_bank OMA.T86Bank.w_109398
    · exact cover_of_bank OMA.T86Bank.w_109458
    · exact cover_of_bank OMA.T86Bank.w_109962
    · exact cover_of_bank OMA.T86Bank.w_110148
    · exact cover_of_bank OMA.T86Bank.w_110656
    · exact cover_of_bank OMA.T86Bank.w_110658
    · exact cover_of_bank OMA.T86Bank.w_111150
    · exact cover_of_bank OMA.T86Bank.w_111192
    · exact cover_of_bank OMA.T86Bank.w_111978
    · exact cover_of_bank OMA.T86Bank.w_112368
    · exact cover_of_bank OMA.T86Bank.w_112668
    · exact cover_of_bank OMA.T86Bank.w_112718
    · exact cover_of_bank OMA.T86Bank.w_112788
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_112968
    · exact cover_of_bank OMA.T86Bank.w_113544
    · exact cover_of_bank OMA.T86Bank.w_113628
    · exact cover_of_bank OMA.T86Bank.w_114174
    · exact cover_of_bank OMA.T86Bank.w_114240
    · exact cover_of_bank OMA.T86Bank.w_114300
    · exact cover_of_bank OMA.T86Bank.w_114330
    · exact cover_of_bank OMA.T86Bank.w_114380
    · exact cover_of_bank OMA.T86Bank.w_114382
    · exact cover_of_bank OMA.T86Bank.w_114438
    · exact cover_of_bank OMA.T86Bank.w_114496
    · exact cover_of_bank OMA.T86Bank.w_114558
    · exact cover_of_bank OMA.T86Bank.w_114714
    · exact cover_of_bank OMA.T86Bank.w_115430
    · exact cover_of_bank OMA.T86Bank.w_115938
    · exact cover_of_bank OMA.T86Bank.w_116694
    · exact cover_of_bank OMA.T86Bank.w_116778
    · exact cover_of_bank OMA.T86Bank.w_117090
    · exact cover_of_bank OMA.T86Bank.w_117294
    · exact cover_of_bank OMA.T86Bank.w_117798
    · exact cover_of_bank OMA.T86Bank.w_118068
    · exact cover_of_bank OMA.T86Bank.w_118102
    · exact cover_of_bank OMA.T86Bank.w_118192
    · exact cover_of_bank OMA.T86Bank.w_118696
    · exact cover_of_bank OMA.T86Bank.w_118728
    · exact cover_of_bank OMA.T86Bank.w_118820
    · exact cover_of_bank OMA.T86Bank.w_119136
    · exact cover_of_bank OMA.T86Bank.w_120122
    · exact cover_of_bank OMA.T86Bank.w_120516
    · exact cover_of_bank OMA.T86Bank.w_121082
    · exact cover_of_bank OMA.T86Bank.w_121128
    · exact cover_of_bank OMA.T86Bank.w_121272
    · exact cover_of_bank OMA.T86Bank.w_121580
    · exact cover_of_bank OMA.T86Bank.w_121734
    · exact cover_of_bank OMA.T86Bank.w_122238
    · exact cover_of_bank OMA.T86Bank.w_122280
    · exact cover_of_bank OMA.T86Bank.w_122640
    · exact cover_of_bank OMA.T86Bank.w_124098
    · exact cover_of_bank OMA.T86Bank.w_124680
    · exact cover_of_bank OMA.T86Bank.w_124868
    · exact cover_of_bank OMA.T86Bank.w_124932
    · exact cover_of_bank OMA.T86Bank.w_125064
    · exact cover_of_bank OMA.T86Bank.w_125162
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_125472
    · exact cover_of_bank OMA.T86Bank.w_125570
    · exact cover_of_bank OMA.T86Bank.w_125572
    · exact cover_of_bank OMA.T86Bank.w_125598
    · exact cover_of_bank OMA.T86Bank.w_125778
    · exact cover_of_bank OMA.T86Bank.w_125844
    · exact cover_of_bank OMA.T86Bank.w_126528
    · exact cover_of_bank OMA.T86Bank.w_126642
    · exact cover_of_bank OMA.T86Bank.w_126662
    · exact cover_of_bank OMA.T86Bank.w_126768
    · exact cover_of_bank OMA.T86Bank.w_126800
    · exact cover_of_bank OMA.T86Bank.w_126802
    · exact cover_of_bank OMA.T86Bank.w_126804
    · exact cover_of_bank OMA.T86Bank.w_126870
    · exact cover_of_bank OMA.T86Bank.w_126978
    · exact cover_of_bank OMA.T86Bank.w_127056
    · exact cover_of_bank OMA.T86Bank.w_127556
    · exact cover_of_bank OMA.T86Bank.w_127768
    · exact cover_of_bank OMA.T86Bank.w_127770
    · exact cover_of_bank OMA.T86Bank.w_127884
    · exact cover_of_bank OMA.T86Bank.w_128298
    · exact cover_of_bank OMA.T86Bank.w_128496
    · exact cover_of_bank OMA.T86Bank.w_128784
    · exact cover_of_bank OMA.T86Bank.w_129140
    · exact cover_of_bank OMA.T86Bank.w_129142
    · exact cover_of_bank OMA.T86Bank.w_129210
    · exact cover_of_bank OMA.T86Bank.w_129420
    · exact cover_of_bank OMA.T86Bank.w_130030
    · exact cover_of_bank OMA.T86Bank.w_130100
    · exact cover_of_bank OMA.T86Bank.w_130308
    · exact cover_of_bank OMA.T86Bank.w_130428
    · exact cover_of_bank OMA.T86Bank.w_130596
    · exact cover_of_bank OMA.T86Bank.w_130788
    · exact cover_of_bank OMA.T86Bank.w_130818
    · exact cover_of_bank OMA.T86Bank.w_130848
    · exact cover_of_bank OMA.T86Bank.w_130890
    · exact cover_of_bank OMA.T86Bank.w_131532
    · exact cover_of_bank OMA.T86Bank.w_131570
    · exact cover_of_bank OMA.T86Bank.w_132060
    · exact cover_of_bank OMA.T86Bank.w_132174
    · exact cover_of_bank OMA.T86Bank.w_132288
    · exact cover_of_bank OMA.T86Bank.w_132780
    · exact cover_of_bank OMA.T86Bank.w_132978
    · exact cover_of_bank OMA.T86Bank.w_133368
    · exact cover_of_bank OMA.T86Bank.w_133404
    · exact cover_of_bank OMA.T86Bank.w_133878
    · exact cover_of_bank OMA.T86Bank.w_134110
    · exact cover_of_bank OMA.T86Bank.w_134388
    · exact cover_of_bank OMA.T86Bank.w_134514
    · exact cover_of_bank OMA.T86Bank.w_134656
    · exact cover_of_bank OMA.T86Bank.w_134658
    · exact cover_of_bank OMA.T86Bank.w_134754
    · exact cover_of_bank OMA.T86Bank.w_134928
    · exact cover_of_bank OMA.T86Bank.w_135986
    · exact cover_of_bank OMA.T86Bank.w_136758
    · exact cover_of_bank OMA.T86Bank.w_136788
    · exact cover_of_bank OMA.T86Bank.w_136906
    · exact cover_of_bank OMA.T86Bank.w_137040
    · exact cover_of_bank OMA.T86Bank.w_137094
    · exact cover_of_bank OMA.T86Bank.w_137598
    · exact cover_of_bank OMA.T86Bank.w_137640
    · exact cover_of_bank OMA.T86Bank.w_137724
    · exact cover_of_bank OMA.T86Bank.w_137748
    · exact cover_of_bank OMA.T86Bank.w_137792
  · intro j hj
    simp only [exceptions150504, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cover_of_bank OMA.T86Bank.w_138018
    · exact cover_of_bank OMA.T86Bank.w_138264
    · exact cover_of_bank OMA.T86Bank.w_138408
    · exact cover_of_bank OMA.T86Bank.w_138588
    · exact cover_of_bank OMA.T86Bank.w_138870
    · exact cover_of_bank OMA.T86Bank.w_138924
    · exact cover_of_bank OMA.T86Bank.w_138978
    · exact cover_of_bank OMA.T86Bank.w_139008
    · exact cover_of_bank OMA.T86Bank.w_139022
    · exact cover_of_bank OMA.T86Bank.w_139158
    · exact cover_of_bank OMA.T86Bank.w_139188
    · exact cover_of_bank OMA.T86Bank.w_139760
    · exact cover_of_bank OMA.T86Bank.w_139848
    · exact cover_of_bank OMA.T86Bank.w_140028
    · exact cover_of_bank OMA.T86Bank.w_140130
    · exact cover_of_bank OMA.T86Bank.w_140508
    · exact cover_of_bank OMA.T86Bank.w_140690
    · exact cover_of_bank OMA.T86Bank.w_140692
    · exact cover_of_bank OMA.T86Bank.w_141324
    · exact cover_of_bank OMA.T86Bank.w_141888
    · exact cover_of_bank OMA.T86Bank.w_142074
    · exact cover_of_bank OMA.T86Bank.w_142518
    · exact cover_of_bank OMA.T86Bank.w_142878
    · exact cover_of_bank OMA.T86Bank.w_143064
    · exact cover_of_bank OMA.T86Bank.w_143364
    · exact cover_of_bank OMA.T86Bank.w_144090
    · exact cover_of_bank OMA.T86Bank.w_144330
    · exact cover_of_bank OMA.T86Bank.w_144468
    · exact cover_of_bank OMA.T86Bank.w_145072
    · exact cover_of_bank OMA.T86Bank.w_145098
    · exact cover_of_bank OMA.T86Bank.w_145110
    · exact cover_of_bank OMA.T86Bank.w_145590
    · exact cover_of_bank OMA.T86Bank.w_145608
    · exact cover_of_bank OMA.T86Bank.w_146080
    · exact cover_of_bank OMA.T86Bank.w_146118
    · exact cover_of_bank OMA.T86Bank.w_146250
    · exact cover_of_bank OMA.T86Bank.w_146370
    · exact cover_of_bank OMA.T86Bank.w_146568
    · exact cover_of_bank OMA.T86Bank.w_147558
    · exact cover_of_bank OMA.T86Bank.w_147648
    · exact cover_of_bank OMA.T86Bank.w_148290
    · exact cover_of_bank OMA.T86Bank.w_148458
    · exact cover_of_bank OMA.T86Bank.w_148550
    · exact cover_of_bank OMA.T86Bank.w_148552
    · exact cover_of_bank OMA.T86Bank.w_148644
    · exact cover_of_bank OMA.T86Bank.w_148878
    · exact cover_of_bank OMA.T86Bank.w_148938
    · exact cover_of_bank OMA.T86Bank.w_149568
    · exact cover_of_bank OMA.T86Bank.w_149778
    · exact cover_of_bank OMA.T86Bank.w_149958
    · exact cover_of_bank OMA.T86Bank.w_150108
    · exact cover_of_bank OMA.T86Bank.w_150288

lemma covered_below_150504 {m : ℕ} (he : Even m) (hmax : m < 150504) : coverWitness m := by
  obtain ⟨a,ha⟩ := he
  let b := a/6271
  let j := a%6271
  have hb : b < 12 := by dsimp [b]; omega
  have hj : j < 6271 := Nat.mod_lt _ (by decide)
  have hrepr : m = 2*(b*6271+j) := by
    have hq : j+6271*b=a := Nat.mod_add_div _ _
    omega
  rw [hrepr]
  exact window hj (checkedParams150504 hb) (checkedMask150504 hb) (checkedExceptions150504 hb)

end OMA.T86SolPrime

namespace OMA.T86SolPrime

/-- The checked interval is excluded from the exact set defining A288477. -/
lemma excludes_good_below_150504 {m : ℕ} (hm : m < 150504) :
    ¬ (Even m ∧ ∀ k : ℕ, 1 ≤ k →
      (1 < m+2^k+1 ∧ ¬(m+2^k+1).Prime) ∧ (1 < m+2^k-1 ∧ ¬(m+2^k-1).Prime)) := by
  rintro ⟨even, good⟩
  obtain ⟨k, hk, h⟩ := covered_below_150504 even hm
  obtain ⟨⟨_, notPlus⟩, ⟨gt, notMinus⟩⟩ := good k hk
  rcases h with hp | hn | low
  · exact notPlus hp
  · exact notMinus hn
  · exact gt.not_ge low

end OMA.T86SolPrime

#print axioms OMA.T86SolPrime.window
#print axioms OMA.T86SolPrime.checkedMask150504
#print axioms OMA.T86SolPrime.covered_below_150504
#print axioms OMA.T86SolPrime.excludes_good_below_150504
