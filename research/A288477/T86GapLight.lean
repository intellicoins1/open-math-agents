import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
namespace OMA.T86GapLight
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


lemma fermat_reject {n a t : ℕ} (hn : 1 < n) (ha : a.Coprime n) (bound : n-1 < 2^t)
    (h : powModAux n a t (n-1) ≠ 1) : ¬ n.Prime := by
  intro hp
  have f := Nat.ModEq.pow_card_sub_one_eq_one hp ha
  change a^(n-1)%n = 1%n at f
  rw [Nat.mod_eq_of_lt hn] at f
  exact h ((powModAux_eq _ _ _ _ bound).trans f)

lemma divisor_reject {p n : ℕ} (lo : 1<p) (hi : p<n) (d : n%p=0) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero d) with h|h <;> omega

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_38 : ¬ (2^38+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_182 : ¬ (2^182+17816541769).Prime := by
  exact divisor_reject (p:=248696767404657083) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_326 : ¬ (2^326+17816541769).Prime := by
  exact divisor_reject (p:=83) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_470 : ¬ (2^470+17816541769).Prime := by
  exact divisor_reject (p:=6679) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_614 : ¬ (2^614+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=615) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_758 : ¬ (2^758+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_902 : ¬ (2^902+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=903) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_1046 : ¬ (2^1046+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=1047) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_1190 : ¬ (2^1190+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_1334 : ¬ (2^1334+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=1335) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_1478 : ¬ (2^1478+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_1622 : ¬ (2^1622+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=1623) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_1766 : ¬ (2^1766+17816541769).Prime := by
  exact divisor_reject (p:=191) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_1910 : ¬ (2^1910+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=1911) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_2054 : ¬ (2^2054+17816541769).Prime := by
  exact divisor_reject (p:=1511) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_2198 : ¬ (2^2198+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_2342 : ¬ (2^2342+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=2343) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_2486 : ¬ (2^2486+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=2487) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_2630 : ¬ (2^2630+17816541769).Prime := by
  exact divisor_reject (p:=6317) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_2774 : ¬ (2^2774+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_2918 : ¬ (2^2918+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_3062 : ¬ (2^3062+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_3206 : ¬ (2^3206+17816541769).Prime := by
  exact divisor_reject (p:=59) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_3350 : ¬ (2^3350+17816541769).Prime := by
  exact divisor_reject (p:=197) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_3494 : ¬ (2^3494+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=3495) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_3638 : ¬ (2^3638+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_3782 : ¬ (2^3782+17816541769).Prime := by
  exact divisor_reject (p:=239) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_3926 : ¬ (2^3926+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=3927) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_4070 : ¬ (2^4070+17816541769).Prime := by
  exact divisor_reject (p:=9781) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_4214 : ¬ (2^4214+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=4215) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_4358 : ¬ (2^4358+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_4502 : ¬ (2^4502+17816541769).Prime := by
  exact divisor_reject (p:=13967) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_4646 : ¬ (2^4646+17816541769).Prime := by
  exact divisor_reject (p:=1039) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_4790 : ¬ (2^4790+17816541769).Prime := by
  exact divisor_reject (p:=17207) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_4934 : ¬ (2^4934+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_5078 : ¬ (2^5078+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_5222 : ¬ (2^5222+17816541769).Prime := by
  exact divisor_reject (p:=65437) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_5366 : ¬ (2^5366+17816541769).Prime := by
  exact divisor_reject (p:=607) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_5510 : ¬ (2^5510+17816541769).Prime := by
  exact divisor_reject (p:=3769) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_5654 : ¬ (2^5654+17816541769).Prime := by
  exact divisor_reject (p:=103) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_5798 : ¬ (2^5798+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_5942 : ¬ (2^5942+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_6086 : ¬ (2^6086+17816541769).Prime := by
  exact divisor_reject (p:=1193) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_6230 : ¬ (2^6230+17816541769).Prime := by
  exact divisor_reject (p:=83) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_6374 : ¬ (2^6374+17816541769).Prime := by
  exact divisor_reject (p:=19213) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_6518 : ¬ (2^6518+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_6662 : ¬ (2^6662+17816541769).Prime := by
  exact divisor_reject (p:=27367) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_6806 : ¬ (2^6806+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_6950 : ¬ (2^6950+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=6951) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_7094 : ¬ (2^7094+17816541769).Prime := by
  exact divisor_reject (p:=10139) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_7238 : ¬ (2^7238+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_7382 : ¬ (2^7382+17816541769).Prime := by
  exact divisor_reject (p:=59) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_7526 : ¬ (2^7526+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_7670 : ¬ (2^7670+17816541769).Prime := by
  exact divisor_reject (p:=17737) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_7814 : ¬ (2^7814+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=7815) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_7958 : ¬ (2^7958+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_8102 : ¬ (2^8102+17816541769).Prime := by
  exact divisor_reject (p:=103) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_8246 : ¬ (2^8246+17816541769).Prime := by
  exact divisor_reject (p:=1307) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_8390 : ¬ (2^8390+17816541769).Prime := by
  exact divisor_reject (p:=569) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_8534 : ¬ (2^8534+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=8535) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_8678 : ¬ (2^8678+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_8822 : ¬ (2^8822+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=8823) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_8966 : ¬ (2^8966+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=8967) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_9110 : ¬ (2^9110+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_9254 : ¬ (2^9254+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=9255) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_9398 : ¬ (2^9398+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_9542 : ¬ (2^9542+17816541769).Prime := by
  exact divisor_reject (p:=311) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_9686 : ¬ (2^9686+17816541769).Prime := by
  exact divisor_reject (p:=44129) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_9830 : ¬ (2^9830+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=9831) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_9974 : ¬ (2^9974+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=9975) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_10118 : ¬ (2^10118+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_10262 : ¬ (2^10262+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=10263) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_10406 : ¬ (2^10406+17816541769).Prime := by
  exact divisor_reject (p:=197) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_10550 : ¬ (2^10550+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_10694 : ¬ (2^10694+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_10838 : ¬ (2^10838+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_10982 : ¬ (2^10982+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=10983) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_11126 : ¬ (2^11126+17816541769).Prime := by
  exact divisor_reject (p:=4793) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_11270 : ¬ (2^11270+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=11271) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_11414 : ¬ (2^11414+17816541769).Prime := by
  exact divisor_reject (p:=487) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_11558 : ¬ (2^11558+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_11702 : ¬ (2^11702+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=11703) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_11846 : ¬ (2^11846+17816541769).Prime := by
  exact divisor_reject (p:=1823) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_11990 : ¬ (2^11990+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=11991) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_12134 : ¬ (2^12134+17816541769).Prime := by
  exact divisor_reject (p:=83) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_12278 : ¬ (2^12278+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_12422 : ¬ (2^12422+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_12566 : ¬ (2^12566+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=12567) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_12710 : ¬ (2^12710+17816541769).Prime := by
  exact divisor_reject (p:=89909) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_12854 : ¬ (2^12854+17816541769).Prime := by
  exact divisor_reject (p:=975281) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_12998 : ¬ (2^12998+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_13142 : ¬ (2^13142+17816541769).Prime := by
  exact divisor_reject (p:=4001) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_13286 : ¬ (2^13286+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=13287) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_13430 : ¬ (2^13430+17816541769).Prime := by
  exact divisor_reject (p:=2897) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_13574 : ¬ (2^13574+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=13575) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_13718 : ¬ (2^13718+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_13862 : ¬ (2^13862+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_14006 : ¬ (2^14006+17816541769).Prime := by
  exact divisor_reject (p:=1399) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_14150 : ¬ (2^14150+17816541769).Prime := by
  exact divisor_reject (p:=419) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_14294 : ¬ (2^14294+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_14438 : ¬ (2^14438+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_14582 : ¬ (2^14582+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=14583) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_14726 : ¬ (2^14726+17816541769).Prime := by
  exact divisor_reject (p:=23689) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_14870 : ¬ (2^14870+17816541769).Prime := by
  exact divisor_reject (p:=12277) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_15014 : ¬ (2^15014+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=15015) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_15158 : ¬ (2^15158+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_15302 : ¬ (2^15302+17816541769).Prime := by
  exact divisor_reject (p:=487) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_15446 : ¬ (2^15446+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_15590 : ¬ (2^15590+17816541769).Prime := by
  exact divisor_reject (p:=659) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_15734 : ¬ (2^15734+17816541769).Prime := by
  exact divisor_reject (p:=59) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_15878 : ¬ (2^15878+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_16022 : ¬ (2^16022+17816541769).Prime := by
  exact divisor_reject (p:=977) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_16166 : ¬ (2^16166+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_16310 : ¬ (2^16310+17816541769).Prime := by
  exact divisor_reject (p:=17599) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_16454 : ¬ (2^16454+17816541769).Prime := by
  exact divisor_reject (p:=9133) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_16598 : ¬ (2^16598+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_16742 : ¬ (2^16742+17816541769).Prime := by
  exact divisor_reject (p:=491) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_16886 : ¬ (2^16886+17816541769).Prime := by
  exact divisor_reject (p:=44987) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_17030 : ¬ (2^17030+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_17174 : ¬ (2^17174+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=17175) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_17318 : ¬ (2^17318+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_17462 : ¬ (2^17462+17816541769).Prime := by
  exact divisor_reject (p:=197) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_17606 : ¬ (2^17606+17816541769).Prime := by
  exact divisor_reject (p:=37879) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_17750 : ¬ (2^17750+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=17751) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_17894 : ¬ (2^17894+17816541769).Prime := by
  exact divisor_reject (p:=103) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_18038 : ¬ (2^18038+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_18182 : ¬ (2^18182+17816541769).Prime := by
  exact divisor_reject (p:=981301) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_18326 : ¬ (2^18326+17816541769).Prime := by
  exact divisor_reject (p:=36017) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_18470 : ¬ (2^18470+17816541769).Prime := by
  exact divisor_reject (p:=643553) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_18614 : ¬ (2^18614+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_18758 : ¬ (2^18758+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_18902 : ¬ (2^18902+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=18903) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_19046 : ¬ (2^19046+17816541769).Prime := by
  exact divisor_reject (p:=1031) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_19190 : ¬ (2^19190+17816541769).Prime := by
  exact divisor_reject (p:=487) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_19334 : ¬ (2^19334+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=19335) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_19478 : ¬ (2^19478+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_19622 : ¬ (2^19622+17816541769).Prime := by
  exact divisor_reject (p:=3796399) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_19766 : ¬ (2^19766+17816541769).Prime := by
  exact divisor_reject (p:=2969) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_19910 : ¬ (2^19910+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_20054 : ¬ (2^20054+17816541769).Prime := by
  exact divisor_reject (p:=167) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_20198 : ¬ (2^20198+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_20342 : ¬ (2^20342+17816541769).Prime := by
  exact divisor_reject (p:=103) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_20486 : ¬ (2^20486+17816541769).Prime := by
  exact divisor_reject (p:=383) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_20630 : ¬ (2^20630+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=20631) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_20774 : ¬ (2^20774+17816541769).Prime := by
  exact divisor_reject (p:=1277) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_20918 : ¬ (2^20918+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_21062 : ¬ (2^21062+17816541769).Prime := by
  exact divisor_reject (p:=5653) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_21206 : ¬ (2^21206+17816541769).Prime := by
  exact divisor_reject (p:=599) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_21350 : ¬ (2^21350+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=21351) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_21494 : ¬ (2^21494+17816541769).Prime := by
  exact divisor_reject (p:=107) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_21638 : ¬ (2^21638+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_21782 : ¬ (2^21782+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_21926 : ¬ (2^21926+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=21927) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_22070 : ¬ (2^22070+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=22071) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_22214 : ¬ (2^22214+17816541769).Prime := by
  exact divisor_reject (p:=1223) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_22358 : ¬ (2^22358+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_22502 : ¬ (2^22502+17816541769).Prime := by
  exact divisor_reject (p:=19087) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_22646 : ¬ (2^22646+17816541769).Prime := by
  exact divisor_reject (p:=20663) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_22790 : ¬ (2^22790+17816541769).Prime := by
  exact divisor_reject (p:=103) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_22934 : ¬ (2^22934+17816541769).Prime := by
  exact divisor_reject (p:=479) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_23078 : ¬ (2^23078+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_23222 : ¬ (2^23222+17816541769).Prime := by
  exact divisor_reject (p:=1151) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_23366 : ¬ (2^23366+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_23510 : ¬ (2^23510+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=23511) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_23654 : ¬ (2^23654+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_23798 : ¬ (2^23798+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_23942 : ¬ (2^23942+17816541769).Prime := by
  exact divisor_reject (p:=83) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_24086 : ¬ (2^24086+17816541769).Prime := by
  exact divisor_reject (p:=59) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_24230 : ¬ (2^24230+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=24231) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_24374 : ¬ (2^24374+17816541769).Prime := by
  exact divisor_reject (p:=2781143) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_24518 : ¬ (2^24518+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_24662 : ¬ (2^24662+17816541769).Prime := by
  exact divisor_reject (p:=2417) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_24806 : ¬ (2^24806+17816541769).Prime := by
  exact divisor_reject (p:=293) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_24950 : ¬ (2^24950+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_25094 : ¬ (2^25094+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=25095) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_25238 : ¬ (2^25238+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_25382 : ¬ (2^25382+17816541769).Prime := by
  exact divisor_reject (p:=2663) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_25526 : ¬ (2^25526+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_25670 : ¬ (2^25670+17816541769).Prime := by
  exact divisor_reject (p:=653) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_25814 : ¬ (2^25814+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=25815) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_25958 : ¬ (2^25958+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_26102 : ¬ (2^26102+17816541769).Prime := by
  exact divisor_reject (p:=877) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_26246 : ¬ (2^26246+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=26247) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_26390 : ¬ (2^26390+17816541769).Prime := by
  exact divisor_reject (p:=967) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_26534 : ¬ (2^26534+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_26678 : ¬ (2^26678+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_26822 : ¬ (2^26822+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=26823) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_26966 : ¬ (2^26966+17816541769).Prime := by
  exact divisor_reject (p:=487) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_27110 : ¬ (2^27110+17816541769).Prime := by
  exact divisor_reject (p:=1229) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_27254 : ¬ (2^27254+17816541769).Prime := by
  exact divisor_reject (p:=31511) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_27398 : ¬ (2^27398+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_27542 : ¬ (2^27542+17816541769).Prime := by
  exact divisor_reject (p:=1193) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_27686 : ¬ (2^27686+17816541769).Prime := by
  exact divisor_reject (p:=103) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_27830 : ¬ (2^27830+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=27831) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_27974 : ¬ (2^27974+17816541769).Prime := by
  exact divisor_reject (p:=2691659) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_28118 : ¬ (2^28118+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_28262 : ¬ (2^28262+17816541769).Prime := by
  exact divisor_reject (p:=59) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_28406 : ¬ (2^28406+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=28407) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_28550 : ¬ (2^28550+17816541769).Prime := by
  exact divisor_reject (p:=26399) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_28694 : ¬ (2^28694+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=28695) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_28838 : ¬ (2^28838+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_28982 : ¬ (2^28982+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=28983) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_29126 : ¬ (2^29126+17816541769).Prime := by
  exact divisor_reject (p:=107) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_29270 : ¬ (2^29270+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_29414 : ¬ (2^29414+17816541769).Prime := by
  exact divisor_reject (p:=1553) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_29558 : ¬ (2^29558+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_29702 : ¬ (2^29702+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_29846 : ¬ (2^29846+17816541769).Prime := by
  exact divisor_reject (p:=83) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_29990 : ¬ (2^29990+17816541769).Prime := by
  exact divisor_reject (p:=3823) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_30134 : ¬ (2^30134+17816541769).Prime := by
  exact divisor_reject (p:=103) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_30278 : ¬ (2^30278+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_30422 : ¬ (2^30422+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=30423) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_30566 : ¬ (2^30566+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=30567) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_30710 : ¬ (2^30710+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=30711) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_30854 : ¬ (2^30854+17816541769).Prime := by
  exact divisor_reject (p:=487) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_30998 : ¬ (2^30998+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_31142 : ¬ (2^31142+17816541769).Prime := by
  exact divisor_reject (p:=53) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_31286 : ¬ (2^31286+17816541769).Prime := by
  exact divisor_reject (p:=23) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_31430 : ¬ (2^31430+17816541769).Prime := by
  exact divisor_reject (p:=9127) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_31574 : ¬ (2^31574+17816541769).Prime := by
  exact divisor_reject (p:=197) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_31718 : ¬ (2^31718+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_31862 : ¬ (2^31862+17816541769).Prime := by
  exact divisor_reject (p:=311) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_32006 : ¬ (2^32006+17816541769).Prime := by
  exact divisor_reject (p:=167) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_32150 : ¬ (2^32150+17816541769).Prime := by
  exact divisor_reject (p:=3797) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_32294 : ¬ (2^32294+17816541769).Prime := by
  exact fermat_reject (a:=2) (t:=32295) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private lemma reject_32438 : ¬ (2^32438+17816541769).Prime := by
  exact divisor_reject (p:=41) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma initial_obstruction (j : Fin 226) : ¬ (2^(38+144*j.val)+17816541769).Prime := by
  fin_cases j
  · exact reject_38
  · exact reject_182
  · exact reject_326
  · exact reject_470
  · exact reject_614
  · exact reject_758
  · exact reject_902
  · exact reject_1046
  · exact reject_1190
  · exact reject_1334
  · exact reject_1478
  · exact reject_1622
  · exact reject_1766
  · exact reject_1910
  · exact reject_2054
  · exact reject_2198
  · exact reject_2342
  · exact reject_2486
  · exact reject_2630
  · exact reject_2774
  · exact reject_2918
  · exact reject_3062
  · exact reject_3206
  · exact reject_3350
  · exact reject_3494
  · exact reject_3638
  · exact reject_3782
  · exact reject_3926
  · exact reject_4070
  · exact reject_4214
  · exact reject_4358
  · exact reject_4502
  · exact reject_4646
  · exact reject_4790
  · exact reject_4934
  · exact reject_5078
  · exact reject_5222
  · exact reject_5366
  · exact reject_5510
  · exact reject_5654
  · exact reject_5798
  · exact reject_5942
  · exact reject_6086
  · exact reject_6230
  · exact reject_6374
  · exact reject_6518
  · exact reject_6662
  · exact reject_6806
  · exact reject_6950
  · exact reject_7094
  · exact reject_7238
  · exact reject_7382
  · exact reject_7526
  · exact reject_7670
  · exact reject_7814
  · exact reject_7958
  · exact reject_8102
  · exact reject_8246
  · exact reject_8390
  · exact reject_8534
  · exact reject_8678
  · exact reject_8822
  · exact reject_8966
  · exact reject_9110
  · exact reject_9254
  · exact reject_9398
  · exact reject_9542
  · exact reject_9686
  · exact reject_9830
  · exact reject_9974
  · exact reject_10118
  · exact reject_10262
  · exact reject_10406
  · exact reject_10550
  · exact reject_10694
  · exact reject_10838
  · exact reject_10982
  · exact reject_11126
  · exact reject_11270
  · exact reject_11414
  · exact reject_11558
  · exact reject_11702
  · exact reject_11846
  · exact reject_11990
  · exact reject_12134
  · exact reject_12278
  · exact reject_12422
  · exact reject_12566
  · exact reject_12710
  · exact reject_12854
  · exact reject_12998
  · exact reject_13142
  · exact reject_13286
  · exact reject_13430
  · exact reject_13574
  · exact reject_13718
  · exact reject_13862
  · exact reject_14006
  · exact reject_14150
  · exact reject_14294
  · exact reject_14438
  · exact reject_14582
  · exact reject_14726
  · exact reject_14870
  · exact reject_15014
  · exact reject_15158
  · exact reject_15302
  · exact reject_15446
  · exact reject_15590
  · exact reject_15734
  · exact reject_15878
  · exact reject_16022
  · exact reject_16166
  · exact reject_16310
  · exact reject_16454
  · exact reject_16598
  · exact reject_16742
  · exact reject_16886
  · exact reject_17030
  · exact reject_17174
  · exact reject_17318
  · exact reject_17462
  · exact reject_17606
  · exact reject_17750
  · exact reject_17894
  · exact reject_18038
  · exact reject_18182
  · exact reject_18326
  · exact reject_18470
  · exact reject_18614
  · exact reject_18758
  · exact reject_18902
  · exact reject_19046
  · exact reject_19190
  · exact reject_19334
  · exact reject_19478
  · exact reject_19622
  · exact reject_19766
  · exact reject_19910
  · exact reject_20054
  · exact reject_20198
  · exact reject_20342
  · exact reject_20486
  · exact reject_20630
  · exact reject_20774
  · exact reject_20918
  · exact reject_21062
  · exact reject_21206
  · exact reject_21350
  · exact reject_21494
  · exact reject_21638
  · exact reject_21782
  · exact reject_21926
  · exact reject_22070
  · exact reject_22214
  · exact reject_22358
  · exact reject_22502
  · exact reject_22646
  · exact reject_22790
  · exact reject_22934
  · exact reject_23078
  · exact reject_23222
  · exact reject_23366
  · exact reject_23510
  · exact reject_23654
  · exact reject_23798
  · exact reject_23942
  · exact reject_24086
  · exact reject_24230
  · exact reject_24374
  · exact reject_24518
  · exact reject_24662
  · exact reject_24806
  · exact reject_24950
  · exact reject_25094
  · exact reject_25238
  · exact reject_25382
  · exact reject_25526
  · exact reject_25670
  · exact reject_25814
  · exact reject_25958
  · exact reject_26102
  · exact reject_26246
  · exact reject_26390
  · exact reject_26534
  · exact reject_26678
  · exact reject_26822
  · exact reject_26966
  · exact reject_27110
  · exact reject_27254
  · exact reject_27398
  · exact reject_27542
  · exact reject_27686
  · exact reject_27830
  · exact reject_27974
  · exact reject_28118
  · exact reject_28262
  · exact reject_28406
  · exact reject_28550
  · exact reject_28694
  · exact reject_28838
  · exact reject_28982
  · exact reject_29126
  · exact reject_29270
  · exact reject_29414
  · exact reject_29558
  · exact reject_29702
  · exact reject_29846
  · exact reject_29990
  · exact reject_30134
  · exact reject_30278
  · exact reject_30422
  · exact reject_30566
  · exact reject_30710
  · exact reject_30854
  · exact reject_30998
  · exact reject_31142
  · exact reject_31286
  · exact reject_31430
  · exact reject_31574
  · exact reject_31718
  · exact reject_31862
  · exact reject_32006
  · exact reject_32150
  · exact reject_32294
  · exact reject_32438

end OMA.T86GapLight
#print axioms OMA.T86GapLight.initial_obstruction
