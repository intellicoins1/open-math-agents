import Mathlib

/-!
A kernel-checked squarefree-shift certificate for Erdős 11 (finite-bound H2).
For every odd `8192 < n < 2^24`, one of the thirteen differences
`n - 2^(i+1)` is squarefree. This eliminates the H2 prime-square covering
witness throughout that range.

Statement and earlier finite range: @justusklocke-cloud (R1) and
@manolosake (problem-board note #508882).
The verifier below marks square divisibility by periodic bit masks and
combines the shifted masks with a Boolean intersection.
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

/-- All odd square bases up to `2*r+1`, with base one omitted. -/
def sieve (s w : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => markPeriod s w ((2*r+3)*(2*r+3)) ||| sieve s w r

lemma sieve_sound {s w r i p : ℕ} (hw : i < w) (hodd : Odd p) (hp : 3 ≤ p)
    (hbound : p ≤ 2*r+1) (hd : p*p ∣ 2*(s+i)+1) : (sieve s w r).testBit i = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [sieve, Nat.testBit_or]
    by_cases hsmall : p ≤ 2*r+1
    · simp [ih hsmall]
    · have e : p=2*r+3 := by obtain ⟨a,ha⟩ := hodd; omega
      rw [← e, markPeriod_sound hw (hodd.mul hodd) (by positivity) hd]
      rfl

/-- A bit survives if every shift has been marked composite by a square. -/
def allBad (w M : ℕ) : ℕ → ℕ
  | 0 => (1 <<< w)-1
  | e+1 => allBad w M e &&& (M >>> (4096-(1 <<< e)))

lemma allBad_sound {w M i e : ℕ} (hi : i < w)
    (hs : ∀ j < e, M.testBit (4096-2^j+i) = true) : (allBad w M e).testBit i = true := by
  induction e with
  | zero => simp [allBad, Nat.shiftLeft_eq, hi]
  | succ e ih =>
    simp only [allBad, Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul]
    rw [ih (fun j hj => hs j (by omega)), hs e (by omega)]
    rfl

def clear (s w root : ℕ) : Bool := allBad w (sieve s (w+4096) (root/2)) 13 == 0

lemma squarefree_of_window {s w root k : ℕ} (hc : clear s w root = true)
    (hk : k < w) (hbound : 2*(s+4096+k)+1 ≤ root*root) :
    ∃ i : Fin 13, Squarefree (2*(s+4096+k)+1-2^(i.val+1)) := by
  by_contra! hbad
  have hzero : allBad w (sieve s (w+4096) (root/2)) 13 = 0 := by simpa [clear] using hc
  have hmark (j : ℕ) (hj : j < 13) :
      (sieve s (w+4096) (root/2)).testBit (4096-2^j+k) = true := by
    let v := 4096-2^j+k
    have hle : 2^j ≤ (4096:ℕ) :=
      Nat.pow_le_pow_right (by decide) (show j ≤ 12 by omega)
    have hsub : 4096-2^j ≤ (4096:ℕ) := Nat.sub_le _ _
    have hv : 2*(s+4096+k)+1-2^(j+1) = 2*(s+v)+1 := by
      rw [pow_succ]
      dsimp [v]
      omega
    have hb := hbad ⟨j,hj⟩
    change ¬ Squarefree (2*(s+4096+k)+1-2^(j+1)) at hb
    rw [hv, Nat.squarefree_iff_prime_squarefree] at hb
    push Not at hb
    obtain ⟨p,hp,hd⟩ := hb
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hh : 2 ∣ 2*(s+v)+1 := (by decide : 2 ∣ 2*2).trans hd
      omega
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hlarge : p*p ≤ root*root := by
      have hh := Nat.le_of_dvd (by omega : 0 < 2*(s+v)+1) hd
      dsimp [v] at hh
      omega
    have hroot : p ≤ root := Nat.le_of_not_gt (fun hv =>
      (Nat.mul_self_lt_mul_self hv).not_ge hlarge)
    apply sieve_sound (i:=v) (p:=p) _ hodd _ _ hd
    · dsimp [v]; omega
    · have ht := hp.two_le; omega
    · omega
  have hh := allBad_sound hk hmark
  rw [hzero] at hh
  simp at hh

end OMA.T85SolSieve

namespace OMA.T85SolSieve

/-- A complete family of adjacent verified windows covers every odd index
from 8193 to the last represented odd coordinate. -/
lemma squarefree_of_windows {w blocks root n : ℕ} (hw : 0 < w)
    (hc : ∀ b < blocks, clear (b*w) w root = true)
    (hodd : Odd n) (hn : 8192 < n) (hupper : n < 2*(4096+blocks*w))
    (hroot : n ≤ root*root) : ∃ i : Fin 13, Squarefree (n-2^(i.val+1)) := by
  obtain ⟨m,hm⟩ := hodd
  let k := (m-4096)%w
  let b := (m-4096)/w
  have hbw : b < blocks := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    omega
  have hk : k<w := Nat.mod_lt _ hw
  have hrepr : n = 2*(b*w+4096+k)+1 := by
    have hqr : k+w*b = m-4096 := Nat.mod_add_div _ _
    rw [Nat.mul_comm w b] at hqr
    omega
  rw [hrepr] at hroot ⊢
  exact squarefree_of_window (hc b hbw) hk hroot

lemma excludes_cover {n : ℕ}
    (h : ∃ i : Fin 13, Squarefree (n-2^(i.val+1))) (p : Fin 13 → ℕ)
    (hp : ∀ i, ¬ 3^2 ∣ n-2^(i.val+1) →
      (p i).Prime ∧ 3 < p i ∧ p i < 2^25 ∧ p i^2 ∣ n-2^(i.val+1)) : False := by
  obtain ⟨i,hi⟩ := h
  have hs := Nat.squarefree_iff_prime_squarefree.mp hi
  have hnine : ¬ 3^2 ∣ n-2^(i.val+1) := by
    simpa only [pow_two] using hs 3 (by decide)
  obtain ⟨hprime, -, -, hsq⟩ := hp i hnine
  exact (hs (p i) hprime) (by simpa only [pow_two] using hsq)

end OMA.T85SolSieve

namespace OMA.T85SolSieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow0 : clear 0 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow1 : clear 32768 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow2 : clear 65536 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow3 : clear 98304 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow4 : clear 131072 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow5 : clear 163840 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow6 : clear 196608 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow7 : clear 229376 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow8 : clear 262144 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow9 : clear 294912 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow10 : clear 327680 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow11 : clear 360448 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow12 : clear 393216 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow13 : clear 425984 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow14 : clear 458752 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow15 : clear 491520 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow16 : clear 524288 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow17 : clear 557056 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow18 : clear 589824 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow19 : clear 622592 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow20 : clear 655360 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow21 : clear 688128 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow22 : clear 720896 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow23 : clear 753664 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow24 : clear 786432 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow25 : clear 819200 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow26 : clear 851968 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow27 : clear 884736 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow28 : clear 917504 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow29 : clear 950272 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow30 : clear 983040 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow31 : clear 1015808 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow32 : clear 1048576 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow33 : clear 1081344 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow34 : clear 1114112 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow35 : clear 1146880 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow36 : clear 1179648 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow37 : clear 1212416 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow38 : clear 1245184 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow39 : clear 1277952 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow40 : clear 1310720 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow41 : clear 1343488 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow42 : clear 1376256 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow43 : clear 1409024 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow44 : clear 1441792 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow45 : clear 1474560 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow46 : clear 1507328 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow47 : clear 1540096 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow48 : clear 1572864 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow49 : clear 1605632 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow50 : clear 1638400 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow51 : clear 1671168 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow52 : clear 1703936 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow53 : clear 1736704 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow54 : clear 1769472 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow55 : clear 1802240 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow56 : clear 1835008 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow57 : clear 1867776 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow58 : clear 1900544 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow59 : clear 1933312 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow60 : clear 1966080 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow61 : clear 1998848 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow62 : clear 2031616 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow63 : clear 2064384 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow64 : clear 2097152 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow65 : clear 2129920 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow66 : clear 2162688 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow67 : clear 2195456 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow68 : clear 2228224 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow69 : clear 2260992 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow70 : clear 2293760 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow71 : clear 2326528 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow72 : clear 2359296 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow73 : clear 2392064 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow74 : clear 2424832 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow75 : clear 2457600 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow76 : clear 2490368 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow77 : clear 2523136 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow78 : clear 2555904 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow79 : clear 2588672 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow80 : clear 2621440 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow81 : clear 2654208 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow82 : clear 2686976 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow83 : clear 2719744 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow84 : clear 2752512 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow85 : clear 2785280 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow86 : clear 2818048 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow87 : clear 2850816 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow88 : clear 2883584 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow89 : clear 2916352 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow90 : clear 2949120 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow91 : clear 2981888 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow92 : clear 3014656 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow93 : clear 3047424 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow94 : clear 3080192 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow95 : clear 3112960 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow96 : clear 3145728 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow97 : clear 3178496 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow98 : clear 3211264 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow99 : clear 3244032 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow100 : clear 3276800 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow101 : clear 3309568 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow102 : clear 3342336 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow103 : clear 3375104 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow104 : clear 3407872 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow105 : clear 3440640 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow106 : clear 3473408 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow107 : clear 3506176 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow108 : clear 3538944 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow109 : clear 3571712 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow110 : clear 3604480 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow111 : clear 3637248 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow112 : clear 3670016 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow113 : clear 3702784 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow114 : clear 3735552 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow115 : clear 3768320 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow116 : clear 3801088 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow117 : clear 3833856 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow118 : clear 3866624 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow119 : clear 3899392 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow120 : clear 3932160 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow121 : clear 3964928 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow122 : clear 3997696 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow123 : clear 4030464 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow124 : clear 4063232 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow125 : clear 4096000 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow126 : clear 4128768 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow127 : clear 4161536 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow128 : clear 4194304 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow129 : clear 4227072 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow130 : clear 4259840 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow131 : clear 4292608 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow132 : clear 4325376 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow133 : clear 4358144 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow134 : clear 4390912 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow135 : clear 4423680 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow136 : clear 4456448 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow137 : clear 4489216 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow138 : clear 4521984 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow139 : clear 4554752 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow140 : clear 4587520 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow141 : clear 4620288 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow142 : clear 4653056 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow143 : clear 4685824 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow144 : clear 4718592 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow145 : clear 4751360 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow146 : clear 4784128 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow147 : clear 4816896 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow148 : clear 4849664 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow149 : clear 4882432 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow150 : clear 4915200 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow151 : clear 4947968 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow152 : clear 4980736 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow153 : clear 5013504 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow154 : clear 5046272 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow155 : clear 5079040 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow156 : clear 5111808 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow157 : clear 5144576 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow158 : clear 5177344 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow159 : clear 5210112 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow160 : clear 5242880 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow161 : clear 5275648 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow162 : clear 5308416 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow163 : clear 5341184 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow164 : clear 5373952 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow165 : clear 5406720 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow166 : clear 5439488 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow167 : clear 5472256 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow168 : clear 5505024 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow169 : clear 5537792 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow170 : clear 5570560 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow171 : clear 5603328 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow172 : clear 5636096 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow173 : clear 5668864 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow174 : clear 5701632 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow175 : clear 5734400 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow176 : clear 5767168 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow177 : clear 5799936 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow178 : clear 5832704 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow179 : clear 5865472 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow180 : clear 5898240 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow181 : clear 5931008 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow182 : clear 5963776 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow183 : clear 5996544 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow184 : clear 6029312 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow185 : clear 6062080 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow186 : clear 6094848 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow187 : clear 6127616 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow188 : clear 6160384 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow189 : clear 6193152 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow190 : clear 6225920 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow191 : clear 6258688 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow192 : clear 6291456 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow193 : clear 6324224 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow194 : clear 6356992 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow195 : clear 6389760 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow196 : clear 6422528 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow197 : clear 6455296 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow198 : clear 6488064 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow199 : clear 6520832 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow200 : clear 6553600 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow201 : clear 6586368 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow202 : clear 6619136 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow203 : clear 6651904 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow204 : clear 6684672 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow205 : clear 6717440 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow206 : clear 6750208 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow207 : clear 6782976 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow208 : clear 6815744 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow209 : clear 6848512 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow210 : clear 6881280 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow211 : clear 6914048 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow212 : clear 6946816 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow213 : clear 6979584 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow214 : clear 7012352 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow215 : clear 7045120 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow216 : clear 7077888 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow217 : clear 7110656 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow218 : clear 7143424 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow219 : clear 7176192 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow220 : clear 7208960 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow221 : clear 7241728 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow222 : clear 7274496 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow223 : clear 7307264 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow224 : clear 7340032 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow225 : clear 7372800 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow226 : clear 7405568 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow227 : clear 7438336 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow228 : clear 7471104 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow229 : clear 7503872 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow230 : clear 7536640 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow231 : clear 7569408 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow232 : clear 7602176 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow233 : clear 7634944 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow234 : clear 7667712 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow235 : clear 7700480 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow236 : clear 7733248 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow237 : clear 7766016 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow238 : clear 7798784 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow239 : clear 7831552 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow240 : clear 7864320 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow241 : clear 7897088 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow242 : clear 7929856 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow243 : clear 7962624 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow244 : clear 7995392 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow245 : clear 8028160 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow246 : clear 8060928 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow247 : clear 8093696 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow248 : clear 8126464 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow249 : clear 8159232 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow250 : clear 8192000 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow251 : clear 8224768 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow252 : clear 8257536 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow253 : clear 8290304 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow254 : clear 8323072 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma checkedWindow255 : clear 8355840 32768 4096 = true := by
  decide +kernel

lemma squarefree_before_2pow24 {n : ℕ} (hodd : Odd n) (hn : 8192<n) (hmax : n<2^24) :
    ∃ i : Fin 13, Squarefree (n-2^(i.val+1)) := by
  refine squarefree_of_windows (w:=32768) (blocks:=256) (root:=4096) (by decide) ?_ hodd hn ?_ ?_
  · intro b hb
    interval_cases b
    · exact checkedWindow0
    · exact checkedWindow1
    · exact checkedWindow2
    · exact checkedWindow3
    · exact checkedWindow4
    · exact checkedWindow5
    · exact checkedWindow6
    · exact checkedWindow7
    · exact checkedWindow8
    · exact checkedWindow9
    · exact checkedWindow10
    · exact checkedWindow11
    · exact checkedWindow12
    · exact checkedWindow13
    · exact checkedWindow14
    · exact checkedWindow15
    · exact checkedWindow16
    · exact checkedWindow17
    · exact checkedWindow18
    · exact checkedWindow19
    · exact checkedWindow20
    · exact checkedWindow21
    · exact checkedWindow22
    · exact checkedWindow23
    · exact checkedWindow24
    · exact checkedWindow25
    · exact checkedWindow26
    · exact checkedWindow27
    · exact checkedWindow28
    · exact checkedWindow29
    · exact checkedWindow30
    · exact checkedWindow31
    · exact checkedWindow32
    · exact checkedWindow33
    · exact checkedWindow34
    · exact checkedWindow35
    · exact checkedWindow36
    · exact checkedWindow37
    · exact checkedWindow38
    · exact checkedWindow39
    · exact checkedWindow40
    · exact checkedWindow41
    · exact checkedWindow42
    · exact checkedWindow43
    · exact checkedWindow44
    · exact checkedWindow45
    · exact checkedWindow46
    · exact checkedWindow47
    · exact checkedWindow48
    · exact checkedWindow49
    · exact checkedWindow50
    · exact checkedWindow51
    · exact checkedWindow52
    · exact checkedWindow53
    · exact checkedWindow54
    · exact checkedWindow55
    · exact checkedWindow56
    · exact checkedWindow57
    · exact checkedWindow58
    · exact checkedWindow59
    · exact checkedWindow60
    · exact checkedWindow61
    · exact checkedWindow62
    · exact checkedWindow63
    · exact checkedWindow64
    · exact checkedWindow65
    · exact checkedWindow66
    · exact checkedWindow67
    · exact checkedWindow68
    · exact checkedWindow69
    · exact checkedWindow70
    · exact checkedWindow71
    · exact checkedWindow72
    · exact checkedWindow73
    · exact checkedWindow74
    · exact checkedWindow75
    · exact checkedWindow76
    · exact checkedWindow77
    · exact checkedWindow78
    · exact checkedWindow79
    · exact checkedWindow80
    · exact checkedWindow81
    · exact checkedWindow82
    · exact checkedWindow83
    · exact checkedWindow84
    · exact checkedWindow85
    · exact checkedWindow86
    · exact checkedWindow87
    · exact checkedWindow88
    · exact checkedWindow89
    · exact checkedWindow90
    · exact checkedWindow91
    · exact checkedWindow92
    · exact checkedWindow93
    · exact checkedWindow94
    · exact checkedWindow95
    · exact checkedWindow96
    · exact checkedWindow97
    · exact checkedWindow98
    · exact checkedWindow99
    · exact checkedWindow100
    · exact checkedWindow101
    · exact checkedWindow102
    · exact checkedWindow103
    · exact checkedWindow104
    · exact checkedWindow105
    · exact checkedWindow106
    · exact checkedWindow107
    · exact checkedWindow108
    · exact checkedWindow109
    · exact checkedWindow110
    · exact checkedWindow111
    · exact checkedWindow112
    · exact checkedWindow113
    · exact checkedWindow114
    · exact checkedWindow115
    · exact checkedWindow116
    · exact checkedWindow117
    · exact checkedWindow118
    · exact checkedWindow119
    · exact checkedWindow120
    · exact checkedWindow121
    · exact checkedWindow122
    · exact checkedWindow123
    · exact checkedWindow124
    · exact checkedWindow125
    · exact checkedWindow126
    · exact checkedWindow127
    · exact checkedWindow128
    · exact checkedWindow129
    · exact checkedWindow130
    · exact checkedWindow131
    · exact checkedWindow132
    · exact checkedWindow133
    · exact checkedWindow134
    · exact checkedWindow135
    · exact checkedWindow136
    · exact checkedWindow137
    · exact checkedWindow138
    · exact checkedWindow139
    · exact checkedWindow140
    · exact checkedWindow141
    · exact checkedWindow142
    · exact checkedWindow143
    · exact checkedWindow144
    · exact checkedWindow145
    · exact checkedWindow146
    · exact checkedWindow147
    · exact checkedWindow148
    · exact checkedWindow149
    · exact checkedWindow150
    · exact checkedWindow151
    · exact checkedWindow152
    · exact checkedWindow153
    · exact checkedWindow154
    · exact checkedWindow155
    · exact checkedWindow156
    · exact checkedWindow157
    · exact checkedWindow158
    · exact checkedWindow159
    · exact checkedWindow160
    · exact checkedWindow161
    · exact checkedWindow162
    · exact checkedWindow163
    · exact checkedWindow164
    · exact checkedWindow165
    · exact checkedWindow166
    · exact checkedWindow167
    · exact checkedWindow168
    · exact checkedWindow169
    · exact checkedWindow170
    · exact checkedWindow171
    · exact checkedWindow172
    · exact checkedWindow173
    · exact checkedWindow174
    · exact checkedWindow175
    · exact checkedWindow176
    · exact checkedWindow177
    · exact checkedWindow178
    · exact checkedWindow179
    · exact checkedWindow180
    · exact checkedWindow181
    · exact checkedWindow182
    · exact checkedWindow183
    · exact checkedWindow184
    · exact checkedWindow185
    · exact checkedWindow186
    · exact checkedWindow187
    · exact checkedWindow188
    · exact checkedWindow189
    · exact checkedWindow190
    · exact checkedWindow191
    · exact checkedWindow192
    · exact checkedWindow193
    · exact checkedWindow194
    · exact checkedWindow195
    · exact checkedWindow196
    · exact checkedWindow197
    · exact checkedWindow198
    · exact checkedWindow199
    · exact checkedWindow200
    · exact checkedWindow201
    · exact checkedWindow202
    · exact checkedWindow203
    · exact checkedWindow204
    · exact checkedWindow205
    · exact checkedWindow206
    · exact checkedWindow207
    · exact checkedWindow208
    · exact checkedWindow209
    · exact checkedWindow210
    · exact checkedWindow211
    · exact checkedWindow212
    · exact checkedWindow213
    · exact checkedWindow214
    · exact checkedWindow215
    · exact checkedWindow216
    · exact checkedWindow217
    · exact checkedWindow218
    · exact checkedWindow219
    · exact checkedWindow220
    · exact checkedWindow221
    · exact checkedWindow222
    · exact checkedWindow223
    · exact checkedWindow224
    · exact checkedWindow225
    · exact checkedWindow226
    · exact checkedWindow227
    · exact checkedWindow228
    · exact checkedWindow229
    · exact checkedWindow230
    · exact checkedWindow231
    · exact checkedWindow232
    · exact checkedWindow233
    · exact checkedWindow234
    · exact checkedWindow235
    · exact checkedWindow236
    · exact checkedWindow237
    · exact checkedWindow238
    · exact checkedWindow239
    · exact checkedWindow240
    · exact checkedWindow241
    · exact checkedWindow242
    · exact checkedWindow243
    · exact checkedWindow244
    · exact checkedWindow245
    · exact checkedWindow246
    · exact checkedWindow247
    · exact checkedWindow248
    · exact checkedWindow249
    · exact checkedWindow250
    · exact checkedWindow251
    · exact checkedWindow252
    · exact checkedWindow253
    · exact checkedWindow254
    · exact checkedWindow255
  · omega
  · omega

lemma no_cover_before_2pow24 {n : ℕ} (hodd : Odd n) (hn : 8192<n) (hmax : n<2^24)
    (p : Fin 13 → ℕ)
    (hp : ∀ i, ¬ 3^2 ∣ n-2^(i.val+1) →
      (p i).Prime ∧ 3 < p i ∧ p i < 2^25 ∧ p i^2 ∣ n-2^(i.val+1)) : False :=
  excludes_cover (squarefree_before_2pow24 hodd hn hmax) p hp

end OMA.T85SolSieve


namespace OMA.T85Packing

/-- Distinct odd square divisors cannot have equal complementary quotients
among numbers in this short interval, once the interval starts high enough. -/
lemma quotient_gap {n u v p q c : ℕ} (hn : 2^23 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hu' : u ≤ 8192) (hv' : v ≤ 8192) (hp : Odd p) (hq : Odd q) (hne : p < q)
    (hc : c*p^2=n-u) (hd : c*q^2=n-v) : False := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  have distinct : p+2 ≤ q := by omega
  have cp : 0 < c := by
    by_contra! h
    obtain rfl : c=0 := by omega
    simp at hc
    omega
  have psmall : p ≤ c*p := by simpa using Nat.mul_le_mul_right p cp
  have cpbig : 2048 ≤ c*p := by
    by_contra! h
    have hmax := Nat.mul_le_mul (show c*p ≤ 2047 by omega) (show p ≤ 2047 by omega)
    rw [show (c*p)*p = c*p^2 by ring] at hmax
    omega
  have hh := Nat.mul_le_mul_left c (Nat.pow_le_pow_left distinct 2)
  have square : c*(p+2)^2 = c*p^2+4*(c*p)+4*c := by ring
  rw [square] at hh
  omega

lemma quotient_ne {n u v p q c d : ℕ} (hn : 2^23 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hu' : u ≤ 8192) (hv' : v ≤ 8192) (hp : Odd p) (hq : Odd q) (hne : p ≠ q)
    (hc : c*p^2=n-u) (hd : d*q^2=n-v) : c ≠ d := by
  intro e
  subst d
  rcases lt_or_gt_of_ne hne with h|h
  · exact quotient_gap hn hu hv hu' hv' hp hq h hc hd
  · exact quotient_gap hn hv hu hv' hu' hq hp h hd hc

lemma prime_sq_mod {p : ℕ} (hp : p.Prime) (hl : 3 < p) : p^2 % 24 = 1 := by
  have h2 : ¬2∣p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h'|h' <;> omega
  have h3 : ¬3∣p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h'|h' <;> omega
  have h : p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11 ∨ p%24=13 ∨ p%24=17 ∨ p%24=19 ∨ p%24=23 := by omega
  rw [Nat.pow_mod]
  rcases h with h|h|h|h|h|h|h|h <;> rw [h]

/-- The quotient belongs to one residue class modulo 24 once the index parity
is chosen. This does not depend on which eligible prime is assigned. -/
lemma quotient_residue {n u p c : ℕ} (hu : u ≤ n) (hp : p.Prime) (hl : 3 < p)
    (hc : c*p^2=n-u) : (c+u)%24=n%24 := by
  have eq : c*p^2+u=n := by omega
  rw [←eq,Nat.add_mod (c*p^2) u 24,Nat.mul_mod,prime_sq_mod hp hl,Nat.mul_one,Nat.mod_mod]
  exact Nat.add_mod c u 24

end OMA.T85Packing

namespace OMA.T85Packing

lemma four_one {c : Fin 5 → ℕ} (hc : Function.Injective c)
    (hr : ∀i, c i % 24 = c 0 % 24) (f : Fin 4 → Fin 5) (hf : Function.Injective f) :
    ∃ i, 64 ≤ c (f i) := by
  by_contra! h
  let g : Fin 4 → Fin 3 := fun i => ⟨c (f i) / 24, by have := h i; omega⟩
  have hg : Function.Injective g := by
    intro i j eq
    have a : c (f i)/24 = c (f j)/24 := congrArg Fin.val eq
    have b := (hr (f i)).trans (hr (f j)).symm
    apply hf
    apply hc
    omega
  have := Fintype.card_le_of_injective g hg
  norm_num at this

lemma two_large {c : Fin 5 → ℕ} (hc : Function.Injective c)
    (hr : ∀i, c i % 24 = c 0 % 24) :
    ∃ i j, i ≠ j ∧ 64 ≤ c i ∧ 64 ≤ c j := by
  obtain ⟨i, hi⟩ := four_one hc hr Fin.castSucc (Fin.castSucc_injective 4)
  obtain ⟨j, hj⟩ := four_one hc hr i.castSucc.succAbove (fun _ _ h => Fin.succAbove_right_injective h)
  exact ⟨i.castSucc, i.castSucc.succAbove j, (Fin.succAbove_ne _ _).symm, hi, hj⟩

lemma one_large {c : Fin 5 → ℕ} (hc : Function.Injective c)
    (hr : ∀i, c i % 24 = c 0 % 24) (hp : ∀i, 0 < c i) :
    ∃ i, 97 ≤ c i := by
  by_contra! h
  let g : Fin 5 → Fin 4 := fun i => ⟨(c i-1)/24, by have := h i; omega⟩
  have hg : Function.Injective g := by
    intro i j eq
    have a : (c i-1)/24 = (c j-1)/24 := congrArg Fin.val eq
    have b := (hr i).trans (hr j).symm
    have := hp i
    have := hp j
    apply hc
    omega
  have := Fintype.card_le_of_injective g hg
  norm_num at this

end OMA.T85Packing

namespace OMA.T85Packing

lemma covered_five {n : ℕ} (hn : 2^23 ≤ n) (hmax : n < 2^50) (hmod : ¬ 3 ∣ n)
    (p : Fin 13 → ℕ) (hin : Set.InjOn p {i | ¬ 3^2 ∣ n-2^(i.val+1)})
    (hw : ∀ i, ¬ 3^2 ∣ n-2^(i.val+1) →
      (p i).Prime ∧ 3 < p i ∧ p i < 2^25 ∧ p i^2 ∣ n-2^(i.val+1)) :
    (∃ a b : Fin 13, a ≠ b ∧ ¬ 9 ∣ n-2^(a.val+1) ∧ ¬ 9 ∣ n-2^(b.val+1) ∧
      p a < 2^22 ∧ p b < 2^22) ∧
    (∃ d : Fin 13, ¬ 9 ∣ n-2^(d.val+1) ∧ 97 * p d ^ 2 ≤ n-2^(d.val+1)) := by
  classical
  let f : Fin 5 → Fin 13 := if n % 3 = 1 then ![2,4,6,8,10] else ![3,5,7,9,11]
  have hf : Function.Injective f := by dsimp [f]; split <;> decide
  let u : Fin 5 → ℕ := fun i => 2^((f i).val+1)
  have small (i) : 1 ≤ u i ∧ u i ≤ 8192 := by
    dsimp [u,f]; split <;> fin_cases i <;> decide
  have good (i) : ¬ 9 ∣ n-u i := by
    dsimp [u,f]; split <;> fin_cases i <;> norm_num <;> omega
  have mod24 (i) : u i % 24 = u 0 % 24 := by
    dsimp [u,f]; split <;> fin_cases i <;> decide
  let c := fun i => (n-u i)/(p (f i))^2
  have hc (i) : c i*(p (f i))^2=n-u i :=
    Nat.div_mul_cancel (hw (f i) (good i)).2.2.2
  have hodd (i) : Odd (p (f i)) := (hw (f i) (good i)).1.odd_of_ne_two (by have := (hw (f i) (good i)).2.1; omega)
  have ci : Function.Injective c := by
    intro i j eq
    by_contra neq
    have hne : p (f i) ≠ p (f j) := fun h => neq (hf (hin (good i) (good j) h))
    exact quotient_ne hn (small i).1 (small j).1 (small i).2 (small j).2 (hodd i) (hodd j) hne (hc i) (hc j) eq
  have cr (i) : c i % 24 = c 0 % 24 := by
    have R (a) := quotient_residue (n:=n) (u:=u a) (by have := (small a).2; omega)
      (hw (f a) (good a)).1 (hw (f a) (good a)).2.1 (hc a)
    have h := R i
    have h0 := R 0
    have := mod24 i
    omega
  have pos (i) : 0 < c i := by
    by_contra! z
    have z' : c i = 0 := by omega
    have eq := hc i
    rw [z',Nat.zero_mul] at eq
    have := (small i).2
    omega
  obtain ⟨i,j,ne,hi,hj⟩ := two_large ci cr
  have bound (a) (ha : 64 ≤ c a) : p (f a) < 2^22 := by
    by_contra! big
    have le := Nat.mul_le_mul ha (Nat.pow_le_pow_left big 2)
    rw [hc a] at le
    omega
  obtain ⟨d,hd⟩ := one_large ci cr pos
  exact ⟨⟨f i,f j,fun eq => ne (hf eq),good i,good j,bound i hi,bound j hj⟩,
    ⟨f d,good d,(Nat.mul_le_mul_right _ hd).trans_eq (hc d)⟩⟩

end OMA.T85Packing

#print axioms OMA.T85Packing.covered_five
#print axioms OMA.T85SolSieve.no_cover_before_2pow24
