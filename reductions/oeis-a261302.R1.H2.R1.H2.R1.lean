import OMAReductions.R_oeis_a261302_R1_H2_R1

-- Reduction oeis-a261302.R1.H2.R1.H2.R1
-- Credit: @intellicoins1
-- Credit for jump-budget approach: A261302 companion board note #595801.
-- Credit for using a 3465 residue potential: A261302 board note #517631.
-- This proof uses transition weight five minus the jump excess.

namespace OMA.T83ZeroRatio

open OMA.S_oeis_a261302 (a)
open OMA.R_oeis_a261302_R1 (step restart candidate_step gcd_dvd_candidate block_terminates)
open OMA.R_oeis_a261302_R1_H2_R1 (unit_stretch gap_before_full)

private lemma odd_gcd (x n : ℕ) : Odd (Nat.gcd x (2*n+1)) := by
  apply Nat.not_even_iff_odd.mp
  intro hg
  have h2 : 2 ∣ Nat.gcd x (2*n+1) := even_iff_two_dvd.mp hg
  have hh := h2.trans (Nat.gcd_dvd_right x (2*n+1))
  omega

/-- If every odd jump obeys a potential drop, waits up to that jump inherit
the same budget. A stretch of unit gcds lasts fewer than the least prime
factor of its conserved candidate. -/
lemma post_jump_budget (F : ℕ → ℕ)
    (hF : ∀ D g : ℕ, Odd g → 1 < g → g ∣ D → 2*(g-1) ≤ D →
      5+F (D-2*(g-1)) ≤ (g-1)+F D)
    {s n : ℕ} (hs : 1 ≤ s) (hz : a s = 0) (hsn : s < n)
    (hpos : ∀ i, s < i → i ≤ n → 0 < a i)
    (hjump : 1 < Nat.gcd (a n) (2*n+1)) :
    11*(n-s)+6*a (n+1)+F (2*a (n+1)+2*(n+1)+1) ≤ 6*(2*s+1)+F (3*(2*s+1)+2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have han := hpos n hsn le_rfl
    rcases unit_stretch n (by omega) han with hs' | hn'
    · obtain ⟨k,hk,hkn,hkind,hstart,hconst,hunit⟩ := hs'
      have hsk : s ≤ k := by
        by_contra! h
        have hp := (hunit s h hsn).1
        omega
      let g := Nat.gcd (a n) (2*n+1)
      let D := 2 * a n + (2*n+1)
      let D' := 2 * a (n+1) + 2*(n+1)+1
      have hg : 1 < g := hjump
      have hgD : g ∣ D := gcd_dvd_candidate _ _
      have hgA : g ≤ a n := Nat.gcd_le_left _ han
      have hgap := gap_before_full n k hkn hstart hunit
      have hmin : D.minFac ≤ g := Nat.minFac_le_of_dvd (by omega) hgD
      have hwait : n-k ≤ g := by
        change a (k+1) < a n + D.minFac at hgap
        omega
      have hpre : 2*a (k+1)+2*(k+1)+1 = D := by dsimp only [D]; omega
      have hfall : D'=D-2*(g-1) := by
        have he := candidate_step n (by omega) han
        dsimp only [D,D',g]
        omega
      have hpot := hF D g (odd_gcd _ _) hg hgD (by dsimp only [D]; omega)
      rw [← hfall] at hpot
      have hstep : a (n+1)+g = a n := by
        have he := step n (by omega) han
        change a (n+1) = a n-g at he
        omega
      have hprior :
          11*(k-s)+6*a (k+1)+F D ≤ 6*(2*s+1)+F (3*(2*s+1)+2) := by
        by_cases hks : k = s
        · subst k
          have hr := restart s hs hz
          have hD : D = 3*(2*s+1)+2 := by omega
          rw [hr,hD,Nat.sub_self]
          omega
        · have hposk := hpos k (by omega) hkn.le
          have hjumpk : 1 < Nat.gcd (a k) (2*k+1) :=
            hkind.resolve_left (by omega) |>.2
          have he := ih k hkn (by omega) (fun i hi hk' => hpos i hi (hk'.trans hkn.le)) hjumpk
          rw [hpre] at he
          exact he
      change 11*(n-s)+6*a (n+1)+F D' ≤ _
      omega
    · omega

private lemma candidate_le_after_restart {s n : ℕ}
    (hs : 1 ≤ s) (hz : a s = 0) (hsn : s < n)
    (hpos : ∀ i, s < i → i < n → 0 < a i) :
    2*a n+2*n+1 ≤ 3*(2*s+1)+2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = s
    · subst n
      have hr := restart s hs hz
      omega
    · have hn : s < n := by omega
      have hop := ih hn (fun i hi hj => hpos i hi (by omega))
      have hadd := candidate_step n (by omega) (hpos n hn (by omega))
      omega

/-- Failure of the strict seven-factor inequality forces a short zero-to-zero
interval. The coefficient uses a potential bounded by seven with jump
weight five. No hypothesis about primality of the zero indices is needed. -/
lemma failure_requires_short_cycle
    (F : ℕ → ℕ) (hmax : ∀ D, F D ≤ 7)
    (hF : ∀ D g : ℕ, Odd g → 1 < g → g ∣ D → 2*(g-1) ≤ D →
      5+F (D-2*(g-1)) ≤ (g-1)+F D)
    {s n z : ℕ} (hs : 1 ≤ s) (hz : a s = 0) (hsn : s < n) (hnz : n+1 < z)
    (_hzero : a z = 0) (hpos : ∀ i, s < i → i < z → 0 < a i)
    (hjump : 1 < Nat.gcd (a n) (2*n+1))
    (hfailure : let D := 2*a (n+1)+2*(n+1)+1
                7*(a (n+1)+1-D.minFac) ≤ D) :
    67*z ≤ 161*s+138+35*(2*a (n+1)+2*(n+1)+1).minFac := by
  have hb := post_jump_budget F hF hs hz hsn (fun i hi hink => hpos i hi (by omega)) hjump
  have hmax' := hmax (3*(2*s+1)+2)
  obtain ⟨t,ht,hu,ht0⟩ := block_terminates (a (n+1)) (n+1) (by omega) le_rfl
  have hz' : z ≤ n+1+a (n+1) := by
    by_contra! hc
    have hp := hpos t (by omega) (by omega)
    omega
  dsimp only at hfailure
  omega

/-- The least factor in the short-cycle bound is itself at most the square
root of the restart candidate whenever the updated candidate is composite. -/
lemma minFac_sq_le_restart {s n : ℕ}
    (hs : 1 ≤ s) (hz : a s = 0) (hsn : s < n)
    (hpos : ∀ i, s < i → i ≤ n → 0 < a i)
    (hcomp : ¬ (2*a (n+1)+2*(n+1)+1).Prime) :
    (2*a (n+1)+2*(n+1)+1).minFac^2 ≤ 3*(2*s+1)+2 := by
  exact (Nat.minFac_sq_le_self (by omega) hcomp).trans
    (candidate_le_after_restart hs hz (by omega) (fun i hi hj => hpos i hi (by omega)))

end OMA.T83ZeroRatio

namespace OMA.T83Potential

/-!
The A261302 board note #517631 used a total-excess potential on the same
modulus for runs of jumps no wider than eleven. Here the local weight is
5 - (g - 1), and the potential is bounded by seven. This allows larger
jumps to pay for the potential reset.
-/

set_option maxHeartbeats 0 in
private lemma gap3 :
    let val := fun D : ℕ => (0xc1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06040183c070501a0c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e0a034183c0d030180c1e0381810064f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270341586830780e06030183c07030200c9e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068280d060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c070501a0c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e0a034183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e0381810064f01c1406830780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030200c1e038280d06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c070501a0c1e068180c060f01c0c08032780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a0ac34183c07030180c1e0381810064f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0341406830780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038280d060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c070501a0c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c08032780e0a034183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e0381810060f01c1406831381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038280d060f0340c06030780e06040193c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d0561a0c1e038180c060f01c0c08032780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a0a034183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c1406830780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038280d060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06040193c070501a0c1e038180c060f0340c06030780e0603 >>> (3 * (D % 3465))) % 8
    ∀ i : Fin 1155,
    5+val (3*i.val+3465-4) ≤ 2+val (3*i.val) := by decide +kernel

set_option maxHeartbeats 0 in
private lemma gap5 :
    let val := fun D : ℕ => (0xc1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06040183c070501a0c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e0a034183c0d030180c1e0381810064f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270341586830780e06030183c07030200c9e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068280d060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c070501a0c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e0a034183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e0381810064f01c1406830780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030200c1e038280d06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c070501a0c1e068180c060f01c0c08032780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a0ac34183c07030180c1e0381810064f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0341406830780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038280d060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c070501a0c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c08032780e0a034183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e0381810060f01c1406831381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038280d060f0340c06030780e06040193c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d0561a0c1e038180c060f01c0c08032780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a0a034183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c1406830780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038280d060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06040193c070501a0c1e038180c060f0340c06030780e0603 >>> (3 * (D % 3465))) % 8
    ∀ i : Fin 693,
    5+val (5*i.val+3465-8) ≤ 4+val (5*i.val) := by decide +kernel

set_option maxHeartbeats 0 in
private lemma gap7 :
    let val := fun D : ℕ => (0xc1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06040183c070501a0c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e0a034183c0d030180c1e0381810064f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270341586830780e06030183c07030200c9e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068280d060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c070501a0c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e0a034183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e0381810064f01c1406830780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030200c1e038280d06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c070501a0c1e068180c060f01c0c08032780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a0ac34183c07030180c1e0381810064f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0341406830780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038280d060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c070501a0c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c08032780e0a034183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e0381810060f01c1406831381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038280d060f0340c06030780e06040193c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d0561a0c1e038180c060f01c0c08032780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a0a034183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c1406830780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038280d060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06040193c070501a0c1e038180c060f0340c06030780e0603 >>> (3 * (D % 3465))) % 8
    ∀ i : Fin 495,
    5+val (7*i.val+3465-12) ≤ 6+val (7*i.val) := by decide +kernel

set_option maxHeartbeats 0 in
private lemma gap9 :
    let val := fun D : ℕ => (0xc1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06040183c070501a0c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e0a034183c0d030180c1e0381810064f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270341586830780e06030183c07030200c9e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068280d060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c070501a0c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e0a034183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e0381810064f01c1406830780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030200c1e038280d06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c070501a0c1e068180c060f01c0c08032780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a0ac34183c07030180c1e0381810064f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0341406830780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038280d060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c070501a0c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c08032780e0a034183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e0381810060f01c1406831381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038280d060f0340c06030780e06040193c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d0561a0c1e038180c060f01c0c08032780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a0a034183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c1406830780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038280d060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06040193c070501a0c1e038180c060f0340c06030780e0603 >>> (3 * (D % 3465))) % 8
    ∀ i : Fin 385,
    5+val (9*i.val+3465-16) ≤ 8+val (9*i.val) := by decide +kernel

set_option maxHeartbeats 0 in
private lemma gap11 :
    let val := fun D : ℕ => (0xc1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06040183c070501a0c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e0a034183c0d030180c1e0381810064f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270341586830780e06030183c07030200c9e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068280d060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c070501a0c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e0a034183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e0381810064f01c1406830780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030200c1e038280d06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c070501a0c1e068180c060f01c0c08032780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a0ac34183c07030180c1e0381810064f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0341406830780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038280d060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c070501a0c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c08032780e0a034183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e0381810060f01c1406831381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038280d060f0340c06030780e06040193c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d0561a0c1e038180c060f01c0c08032780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a0a034183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c1406830780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038280d060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06040193c070501a0c1e038180c060f0340c06030780e0603 >>> (3 * (D % 3465))) % 8
    ∀ i : Fin 315,
    5+val (11*i.val+3465-20) ≤ 10+val (11*i.val) := by decide +kernel


lemma exists_bounded_transition :
    ∃ val : ℕ → ℕ, (∀ D, val D ≤ 7) ∧
      (∀ D g : ℕ, Odd g → 1 < g → g ∣ D → 2*(g-1) ≤ D →
        5+val (D-2*(g-1)) ≤ (g-1)+val D) := by
  let val := fun D : ℕ => (0xc1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06040183c070501a0c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e0a034183c0d030180c1e0381810064f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270341586830780e06030183c07030200c9e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068280d060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c070501a0c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e0a034183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e0381810064f01c1406830780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030200c1e038280d06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c070501a0c1e068180c060f01c0c08032780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a0ac34183c07030180c1e0381810064f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0341406830780e06030183c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038280d060f01c0c06030780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c070501a0c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c0c08032780e0a034183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e0381810060f01c1406831381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038280d060f0340c06030780e06040193c07030180c4e0681b0c060f01c0c06030780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d0561a0c1e038180c060f01c0c08032780e06030183c0d030180c1e038180c060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a0a034183c07030180c1e038180c06270340d86030780e06030183c07030180c1e038180c060f0340c06030780e06030183c07030180c4e0681b0c060f01c1406830780e06030183c07030180c1e068180c060f01c0c06030780e06030189c0d036180c1e038180c060f01c0c06030780e06030183c0d030180c1e038280d060f01c0c06031381a06c30183c07030180c1e038180c060f01c0c06030781a06030183c07030180c1e038180c06270340d86030780e06040193c070501a0c1e038180c060f0340c06030780e0603 >>> (3 * (D % 3465))) % 8
  have bound (D : ℕ) : val D ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  refine ⟨val, bound, ?_⟩
  intro D g ho hg hd hloss
  by_cases hlarge : 13≤g
  · have h := bound (D-2*(g-1))
    omega
  have hcases : g=3 ∨ g=5 ∨ g=7 ∨ g=9 ∨ g=11 := by
    obtain ⟨j,hj⟩ := ho
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have hmd : 3∣D%3465 := (Nat.dvd_mod_iff (by decide : 3∣3465)).2 hd
    obtain ⟨i,hi⟩ := hmd
    have hlt := Nat.mod_lt D (by decide : 0<3465)
    have hival : i < 1155 := by omega
    have hcur : val D = val (3*i) := by
      dsimp only [val]
      rw [← hi, Nat.mod_mod]
    have hmod : (D-4)%3465 = (3*i+3465-4)%3465 := by omega
    have hnext : val (D-4) = val (3*i+3465-4) := by
      dsimp only [val]
      rw [hmod]
    change 5+val (D-4) ≤ 2+val D
    rw [hcur,hnext]
    exact gap3 ⟨i,hival⟩
  · have hmd : 5∣D%3465 := (Nat.dvd_mod_iff (by decide : 5∣3465)).2 hd
    obtain ⟨i,hi⟩ := hmd
    have hlt := Nat.mod_lt D (by decide : 0<3465)
    have hival : i < 693 := by omega
    have hcur : val D = val (5*i) := by
      dsimp only [val]
      rw [← hi, Nat.mod_mod]
    have hmod : (D-8)%3465 = (5*i+3465-8)%3465 := by omega
    have hnext : val (D-8) = val (5*i+3465-8) := by
      dsimp only [val]
      rw [hmod]
    change 5+val (D-8) ≤ 4+val D
    rw [hcur,hnext]
    exact gap5 ⟨i,hival⟩
  · have hmd : 7∣D%3465 := (Nat.dvd_mod_iff (by decide : 7∣3465)).2 hd
    obtain ⟨i,hi⟩ := hmd
    have hlt := Nat.mod_lt D (by decide : 0<3465)
    have hival : i < 495 := by omega
    have hcur : val D = val (7*i) := by
      dsimp only [val]
      rw [← hi, Nat.mod_mod]
    have hmod : (D-12)%3465 = (7*i+3465-12)%3465 := by omega
    have hnext : val (D-12) = val (7*i+3465-12) := by
      dsimp only [val]
      rw [hmod]
    change 5+val (D-12) ≤ 6+val D
    rw [hcur,hnext]
    exact gap7 ⟨i,hival⟩
  · have hmd : 9∣D%3465 := (Nat.dvd_mod_iff (by decide : 9∣3465)).2 hd
    obtain ⟨i,hi⟩ := hmd
    have hlt := Nat.mod_lt D (by decide : 0<3465)
    have hival : i < 385 := by omega
    have hcur : val D = val (9*i) := by
      dsimp only [val]
      rw [← hi, Nat.mod_mod]
    have hmod : (D-16)%3465 = (9*i+3465-16)%3465 := by omega
    have hnext : val (D-16) = val (9*i+3465-16) := by
      dsimp only [val]
      rw [hmod]
    change 5+val (D-16) ≤ 8+val D
    rw [hcur,hnext]
    exact gap9 ⟨i,hival⟩
  · have hmd : 11∣D%3465 := (Nat.dvd_mod_iff (by decide : 11∣3465)).2 hd
    obtain ⟨i,hi⟩ := hmd
    have hlt := Nat.mod_lt D (by decide : 0<3465)
    have hival : i < 315 := by omega
    have hcur : val D = val (11*i) := by
      dsimp only [val]
      rw [← hi, Nat.mod_mod]
    have hmod : (D-20)%3465 = (11*i+3465-20)%3465 := by omega
    have hnext : val (D-20) = val (11*i+3465-20) := by
      dsimp only [val]
      rw [hmod]
    change 5+val (D-20) ≤ 10+val D
    rw [hcur,hnext]
    exact gap11 ⟨i,hival⟩

end OMA.T83Potential

namespace OMA.T83ZeroRatio

open OMA.S_oeis_a261302 (a)
open OMA.R_oeis_a261302_R1 (block_terminates restart)

/-- Every positive post-jump point belongs to a complete interval between
consecutive zeroes. -/
lemma exists_surrounding_zeros {n : ℕ} (hn : 1 ≤ n)
    (ha : 0 < a n) (hj : 1 < Nat.gcd (a n) (2*n+1)) (han : 0 < a (n+1)) :
    ∃ s z, 2 ≤ s ∧ s < n ∧ n+1 < z ∧ a s = 0 ∧ a z = 0 ∧
      (∀ i, s < i → i < z → 0 < a i) := by
  classical
  have hn3 : 3 ≤ n := by
    by_contra! h
    interval_cases n
    · exact (by decide : ¬ 1 < Nat.gcd (a 1) (2*1+1)) hj
    · exact (by decide : ¬ 0 < a 2) ha
  let s := Nat.findGreatest (fun i => a i = 0) n
  have hs2 : 2 ≤ s := Nat.le_findGreatest (by omega) (by decide : a 2 = 0)
  have hs0 : a s = 0 := Nat.findGreatest_spec (P := fun i => a i = 0)
    (by omega : 2 ≤ n) (by decide : a 2 = 0)
  have hsn : s ≤ n := Nat.findGreatest_le n
  have hsl : s < n := by
    by_contra! h
    have e : s = n := by omega
    rw [e] at hs0
    omega
  have hnext : ∃ z, n+1 ≤ z ∧ a z = 0 := by
    obtain ⟨t,hl,_,ht⟩ := block_terminates (a (n+1)) (n+1) (by omega) le_rfl
    exact ⟨t,hl,ht⟩
  let z := Nat.find hnext
  obtain ⟨hzl,hz0⟩ := Nat.find_spec hnext
  change n+1 ≤ z at hzl
  change a z = 0 at hz0
  have hzlt : n+1 < z := by
    by_contra! h
    have e : z = n+1 := by omega
    rw [e] at hz0
    omega
  refine ⟨s,z,hs2,hsl,hzlt,hs0,hz0,?_⟩
  intro t hst htz
  by_contra! ht
  have ht0 : a t = 0 := by omega
  by_cases htn : t ≤ n
  · have hts : t ≤ s := Nat.le_findGreatest htn ht0
    omega
  · have hzt : z ≤ t := Nat.find_min' hnext ⟨by omega,ht0⟩
    omega

/-- Beyond the initial range, a failure of the seven-factor inequality forces
the next zero index to be less than five halves of the previous zero index. -/
lemma failure_forces_ratio_lt_five_halves
    {s n z : ℕ} (hs : 256 ≤ s) (hz : a s = 0) (hsn : s < n) (hnz : n+1 < z)
    (hzero : a z = 0) (hpos : ∀ i, s < i → i < z → 0 < a i)
    (hjump : 1 < Nat.gcd (a n) (2*n+1))
    (hcomp : ¬ (2*a (n+1)+2*(n+1)+1).Prime)
    (hfailure : let D := 2*a (n+1)+2*(n+1)+1
                7*(a (n+1)+1-D.minFac) ≤ D) :
    2*z < 5*s := by
  let q := (2*a (n+1)+2*(n+1)+1).minFac
  obtain ⟨val, valBound, valStep⟩ := OMA.T83Potential.exists_bounded_transition
  have hgap := failure_requires_short_cycle val valBound valStep
    (by omega) hz hsn hnz hzero hpos hjump hfailure
  change 67*z ≤ 161*s+138+35*q at hgap
  have hq := minFac_sq_le_restart (by omega) hz hsn
    (fun i hi hin => hpos i hi (by omega)) hcomp
  change q^2 ≤ 3*(2*s+1)+2 at hq
  have hsquare : 36*(3*(2*s+1)+2) ≤ s^2 := by nlinarith
  have hq6 : 6*q ≤ s := by
    have hpow : (6*q)^2 ≤ s^2 := by nlinarith
    by_contra! h
    have hcontra := Nat.mul_self_lt_mul_self h
    simp only [pow_two] at hpow
    exact hcontra.not_ge hpow
  omega

/-- The first zero after a restart is at most `3*s+2`, by unit descent. -/
lemma next_zero_le_three_mul {s z : ℕ} (hs : 1 ≤ s) (h0 : a s = 0) (hsz : s < z)
    (hpos : ∀ i, s < i → i < z → 0 < a i) : z ≤ 3*s+2 := by
  have hr := restart s hs h0
  obtain ⟨w,hw,hwe,hw0⟩ := block_terminates (2*s+1) (s+1) (by omega) hr.le
  by_contra! h
  have hp := hpos w (by omega) (by omega)
  omega

/-- A finite initial certificate and a lower bound on long zero-to-zero
distances imply the exact seven-factor hypothesis. -/
lemma h2_from_ratio
    (small : ∀ n : ℕ, n < 770 → 1 ≤ n → 0 < a n →
      1 < Nat.gcd (a n) (2*n+1) → 0 < a (n+1) →
      let D := 2*a (n+1)+(2*(n+1)+1)
      ¬ D.Prime → ¬ 5 ∣ D → D < 7*(a (n+1)+1-D.minFac))
    (spacing : ∀ s z : ℕ, 256 ≤ s → s < z → a s = 0 → a z = 0 →
      (∀ i, s < i → i < z → 0 < a i) → 5*s ≤ 2*z) :
    OMA.R_oeis_a261302_R1_H2_R1.H2 := by
  intro n hn ha hj han
  let D := 2*a (n+1)+(2*(n+1)+1)
  change ¬ D.Prime → ¬ 5 ∣ D → D < 7*(a (n+1)+1-D.minFac)
  intro hcomp hdiv
  by_contra! hfailure
  obtain ⟨s,z,hs,hsn,hnz,hz,hzero,hpos⟩ := exists_surrounding_zeros hn ha hj han
  by_cases hsmall : s < 256
  · have hcap := next_zero_le_three_mul (by omega) hz (by omega) hpos
    exact (small n (by omega) hn ha hj han hcomp hdiv).not_ge hfailure
  · have hD : D = 2*a (n+1)+2*(n+1)+1 := by dsimp [D]; omega
    rw [hD] at hcomp hfailure
    exact (failure_forces_ratio_lt_five_halves (by omega) hz hsn hnz hzero hpos hj
      hcomp hfailure).not_ge (spacing s z (by omega) (by omega) hz hzero hpos)

end OMA.T83ZeroRatio

namespace OMA.T83Log
open OMA.S_oeis_a261302 (a)
open OMA.R_oeis_a261302_R1 (step restart gcd_dvd_candidate candidate_step)
open OMA.R_oeis_a261302_R1_H2_R1 (gap_before_full unit_stretch remainder_lt)

lemma base_count (s : ℕ) : ∀ m, m ≤ s+1 → (∑ i ∈ Finset.range m, if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0)=0 := by
  intro m
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ m ih =>
    intro h
    have h' : ¬(s < m ∧ 1 < Nat.gcd (a m) (2*m+1)) := by omega
    rw [Finset.sum_range_succ]
    simp only [h',ih (by omega),if_false,add_zero]

lemma no_jump {s k n : ℕ} (hk : k ≤ n)
    (hu : ∀ i, k ≤ i → i < n → Nat.gcd (a i) (2*i+1)=1) :
    (∑ i ∈ Finset.range n, if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0) = (∑ i ∈ Finset.range k, if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0) := by
  induction n with
  | zero =>
    obtain rfl : k=0 := by omega
    rfl
  | succ n ih =>
    by_cases he : k=n+1
    · rw [he]
    · have hkn : k ≤ n := by omega
      have h := hu n hkn (by omega)
      rw [Finset.sum_range_succ]
      simp only [h,ih hkn (fun i hi hh => hu i hi (by omega)),lt_self_iff_false,and_false,if_false,add_zero]

lemma cap {s n : ℕ} (hs : 1 ≤ s) (hz : a s=0) (hn : s < n)
    (hpos : ∀ i, s < i → i < n → 0 < a i) :
    2*a n+2*n+1 ≤ 3*(2*s+1)+2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : s=n
    · subst n; have hr := restart s hs hz; omega
    · have hr := candidate_step n (by omega) (hpos n (by omega) (by omega))
      have hpre := ih (by omega) (fun i hi hh => hpos i hi (by omega))
      omega

/-- The deficit at the rth jump grows by at most a factor of two per jump,
after translating the origin by six square roots of the restart candidate. -/
lemma deficit {s n M : ℕ} (hs : 1 ≤ s) (hz : a s=0) (hsn : s < n)
    (hm : Nat.sqrt (3*(2*s+1)+2) ≤ M)
    (hpos : ∀ i, s < i → i ≤ n → 0 < a i)
    (hjump : 1 < Nat.gcd (a n) (2*n+1)) :
    (2*(n+1)+1-a (n+1))+(6*M+2) ≤ 2^((∑ i ∈ Finset.range (n+1), if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0))*(2+(6*M+2)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let g := Nat.gcd (a n) (2*n+1)
    let D := 2*a n+(2*n+1)
    have ha := hpos n hsn le_rfl
    have hgA : g ∣ a n := Nat.gcd_dvd_left _ _
    have hgB : g ∣ 2*n+1 := Nat.gcd_dvd_right _ _
    have hgD : g ∣ D := gcd_dvd_candidate _ _
    have hgle := Nat.le_of_dvd ha hgA
    have hg : 1 < g := hjump
    have hc : ¬ D.Prime := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd _ hgD with he|he
      · omega
      · dsimp [D] at he; omega
    have hsq := Nat.minFac_sq_le_self (n:=D) (by dsimp [D]; omega) hc
    have hcap := cap hs hz hsn (fun i hi hh => hpos i hi hh.le)
    have hw : D.minFac ≤ M := by
      apply le_trans _ hm
      apply Nat.le_sqrt.mpr
      simpa only [← pow_two] using
        (show D.minFac^2 ≤ 3*(2*s+1)+2 from hsq.trans (by dsimp [D]; omega))
    obtain ⟨k,hk,hkn,kind,start,_,unit⟩ | he := unit_stretch n (by omega) ha
    · have hsk : s ≤ k := by
        by_contra! h
        have hh := (unit s h hsn).1
        omega
      have hgap := gap_before_full n k hkn start unit
      change a (k+1) < a n + D.minFac at hgap
      have hprior : (2*(k+1)+1-a (k+1))+(6*M+2) ≤ 2^((∑ i ∈ Finset.range (k+1), if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0))*(2+(6*M+2)) := by
        by_cases e : k=s
        · subst k
          rw [base_count s (s+1) le_rfl, pow_zero,one_mul,restart s hs hz]
          omega
        · have hpk := hpos k (by omega) hkn.le
          have hjk := (kind.resolve_left (by omega)).2
          exact ih k hkn (by omega) (fun i hi hh => hpos i hi (hh.trans hkn.le)) hjk
      have hcnt : (∑ i ∈ Finset.range (n+1), if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0) = (∑ i ∈ Finset.range (k+1), if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0)+1 := by
        have he : (∑ i ∈ Finset.range n, if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0)=(∑ i ∈ Finset.range (k+1), if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0) :=
          no_jump (by omega) (fun i hi hh => (unit i (by omega) hh).2)
        rw [Finset.sum_range_succ]
        simp [hsn,hjump,he]
      have hdiff : g ∣ (2*n+1-a n) := Nat.dvd_sub hgB hgA
      have hlt := remainder_lt n (by omega)
      have hgb := Nat.le_of_dvd (by omega : 0 < 2*n+1-a n) hdiff
      have had := step n (by omega) ha
      change a (n+1)=a n-g at had
      have hpost : (2*(n+1)+1-a (n+1))+(6*M+2) ≤ 2*((2*(k+1)+1-a (k+1))+(6*M+2)) := by omega
      rw [hcnt,pow_succ,Nat.mul_right_comm]
      omega
    · omega


/-- A genuine failure lies more than logarithmically many nonunit jumps into
its reset interval. This applies to every interval regardless of its length. -/
lemma many_jumps_of_failure {s n : ℕ} (hs : 1 ≤ s) (hz : a s=0)
    (hsn : s < n) (hpos : ∀ i, s < i → i ≤ n → 0 < a i)
    (hj : 1 < Nat.gcd (a n) (2*n+1))
    (hc : ¬ (2*a (n+1)+(2*(n+1)+1)).Prime)
    (hfail : let D := 2*a (n+1)+(2*(n+1)+1)
             7*(a (n+1)+1-D.minFac) ≤ D) :
    Nat.sqrt (3*(2*s+1)+2) < 128 * 2^((∑ i ∈ Finset.range (n+1), if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0)) := by
  let M := Nat.sqrt (3*(2*s+1)+2)
  let u := 2^((∑ i ∈ Finset.range (n+1), if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0))
  let y := a (n+1)
  let D := 2*y+(2*(n+1)+1)
  let E := 2*(n+1)+1-y
  have hdef := deficit (M:=M) hs hz hsn le_rfl hpos hj
  change E+(6*M+2) ≤ u*(2+(6*M+2)) at hdef
  change 7*(y+1-D.minFac) ≤ D at hfail
  have hcap := cap hs hz (by omega : s < n+1) (fun i hi hh => hpos i hi (by omega))
  have hsq : D.minFac^2 ≤ 3*(2*s+1)+2 :=
    (Nat.minFac_sq_le_self (n:=D) (by change 0 < 2*y+(2*(n+1)+1); omega) hc).trans (by change 2*a (n+1)+(2*(n+1)+1) ≤ _; omega)
  have hq : D.minFac ≤ M := Nat.le_sqrt.mpr (by simpa only [←pow_two] using hsq)
  have hbound : M*M ≤ 3*(2*s+1)+2 := Nat.sqrt_le _
  have hy := remainder_lt (n+1) (by omega)
  change y < 2*(n+1)+1 at hy
  have linear : 4*(2*s+1)+15 ≤ 5*E+7*M := by dsimp [D,E] at *; omega
  change M < 128*u
  by_contra! bad
  have hu : 1 ≤ u := Nat.one_le_pow _ _ (by decide)
  have hm : 1 ≤ M := by omega
  have hbig := Nat.mul_le_mul_right M bad
  have h1 := Nat.mul_le_mul_left u hm
  have h2 := Nat.mul_le_mul_right M hu
  have hsmall : 5*E+7*M ≤ M*M := by
    simp only [Nat.mul_add,Nat.mul_one,Nat.one_mul] at hdef h1 h2
    nlinarith only [hdef,hbig,h1,h2]
  omega

end OMA.T83Log

namespace OMA.T83Late
/-- At large indices an updated remainder at least 20/99 of the current
odd input is sufficient for the seven-factor inequality. -/
lemma large_remainder {n y : ℕ} (hn : 1000000 ≤ n)
    (hphase : 20*(2*(n+1)+1) ≤ 99*y)
    (hc : ¬ (2*y+(2*(n+1)+1)).Prime) :
    2*y+(2*(n+1)+1) < 7*(y+1-(2*y+(2*(n+1)+1)).minFac) := by
  let D := 2*y+(2*(n+1)+1)
  let q := D.minFac
  have hq : q^2 ≤ D := Nat.minFac_sq_le_self (by dsimp [D]; omega) hc
  have hD : 20*D ≤ 139*y := by dsimp [D]; omega
  have hy : 400000 ≤ y := by omega
  have hsq : (140*q)^2 ≤ y^2 := by
    have hh := Nat.mul_le_mul_right y hy
    nlinarith only [hq,hD,hh]
  have hq' : 140*q ≤ y := by
    by_contra! hl
    have hh := Nat.mul_self_lt_mul_self hl
    simp only [pow_two] at hsq
    exact hh.not_ge hsq
  change D < 7*(y+1-q)
  omega
end OMA.T83Late

namespace OMA.T83Barrier
/-- A descending candidate cannot jump over a congruent barrier if its
odd step width divides both the candidate and the barrier minus two. -/
lemma no_cross {D B g : ℕ} (hB : 2 ≤ B) (hle : B ≤ D) (h4 : 4 ∣ D-B)
    (hg : Odd g) (hD : g ∣ D) (hL : g ∣ B-2) : B ≤ D-2*(g-1) := by
  obtain ⟨k,hk⟩ := h4
  have hd : g ∣ 2*(2*k+1) := by
    have he : D-(B-2) = 2*(2*k+1) := by omega
    rw [←he]
    exact Nat.dvd_sub hD hL
  have hgk : g ∣ 2*k+1 := hg.coprime_two_right.dvd_of_dvd_mul_left hd
  have hbound := Nat.le_of_dvd (by omega : 0<2*k+1) hgk
  omega
end OMA.T83Barrier
namespace OMA.T83Barrier
/-- For an odd common multiple L of the permitted jump widths, the
nearest protected lower candidate is fewer than four L away. -/
lemma exists_barrier {D L : ℕ} (hL : Odd L) (hD : 4*L+2 ≤ D) :
    ∃ B : ℕ, 2 ≤ B ∧ B ≤ D ∧ D < B+4*L ∧ 4 ∣ D-B ∧ L ∣ B-2 := by
  have hL0 : L ≠ 0 := by obtain ⟨k,hk⟩ := hL; omega
  have hco : Nat.Coprime 4 L := by
    simpa only [←show 2*2=4 by decide] using hL.coprime_two_left.mul_left hL.coprime_two_left
  let t := Nat.chineseRemainder hco 0 (D-2)
  have ht : t.val < 4*L := Nat.chineseRemainder_lt_mul hco 0 (D-2) (by decide) hL0
  have h4 : 4 ∣ t.val := Nat.modEq_zero_iff_dvd.mp t.property.1
  have hl : L ∣ D-2-t.val := t.property.2.dvd'
  refine ⟨D-t.val,by omega,by omega,by omega,?_,?_⟩
  · rwa [show D-(D-t.val)=t.val by omega]
  · rwa [show D-t.val-2=D-2-t.val by omega]
end OMA.T83Barrier
namespace OMA.T83BarrierOrbit

open OMA.S_oeis_a261302
open OMA.R_oeis_a261302_R1
open OMA.R_oeis_a261302_R1_H2_R1

lemma prefix_barrier (s k B L : ℕ)
    (hstart : a (s + 1) = 2 * s + 1)
    (hB : 2 ≤ B)
    (hinit : B ≤ 3 * (2 * s + 1) + 2)
    (hmod : 4 ∣ 3 * (2 * s + 1) + 2 - B)
    (hpos : ∀ r, r < k → 0 < a (s + 1 + r))
    (hwidth : ∀ r, r < k →
      1 < Nat.gcd (a (s + 1 + r)) (2 * (s + 1 + r) + 1) →
      Nat.gcd (a (s + 1 + r)) (2 * (s + 1 + r) + 1) ∣ L)
    (hLB : L ∣ B - 2) :
    B ≤ (2 * a (s+1+k) + (2*(s+1+k)+1)) ∧ 4 ∣ (2 * a (s+1+k) + (2*(s+1+k)+1)) - B := by
  let candidate := fun n : ℕ => 2*a n+(2*n+1)
  change B ≤ candidate (s+1+k) ∧ 4 ∣ candidate (s+1+k)-B
  have hstartD : candidate (s + 1) = 3 * (2 * s + 1) + 2 := by
    simp [candidate, hstart]
    omega
  have walk : ∀ r, r ≤ k →
      B ≤ candidate (s + 1 + r) ∧ 4 ∣ candidate (s + 1 + r) - B := by
    intro r hr
    induction r with
    | zero =>
        simpa [hstartD] using And.intro hinit hmod
    | succ r ih =>
        have hprev := ih (by omega)
        let n := s + 1 + r
        let g := Nat.gcd (a n) (2 * n + 1)
        have hn : 1 ≤ n := by dsimp [n]; omega
        have ha : 0 < a n := by
          simpa [n, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpos r (by omega)
        have hcs := candidate_step n hn ha
        have hcs' : candidate (n + 1) = candidate n - 2 * (g - 1) := by
          simpa [candidate, n, g, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcs
        by_cases hunit : g = 1
        · have hsame : candidate (n + 1) = candidate n := by
            simpa [hunit] using hcs'
          have hidx : s + 1 + r = n := by dsimp [n]
          change B ≤ candidate (n + 1) ∧ 4 ∣ candidate (n + 1) - B
          rw [hsame]
          simpa [hidx] using hprev
        · have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ ha
          have hgt : 1 < g := by omega
          have hodd : Odd g := by
            dsimp [g]
            exact (odd_two_mul_add_one n).of_dvd_nat (Nat.gcd_dvd_right _ _)
          have hgd : g ∣ candidate n := by
            dsimp [candidate, g]
            exact gcd_dvd_candidate (a n) n
          have hgl : g ∣ B - 2 := Nat.dvd_trans (hwidth r (by omega) hgt) hLB
          have hc := OMA.T83Barrier.no_cross hB hprev.1 hprev.2 hodd hgd hgl
          have hfour : 4 ∣ 2 * (g - 1) := by
            obtain ⟨j, hj⟩ := hodd
            refine ⟨j, ?_⟩
            rw [hj]
            omega
          have hsub : candidate n - 2 * (g - 1) - B =
              (candidate n - B) - 2 * (g - 1) := by omega
          have hnewmod : 4 ∣ candidate n - 2 * (g - 1) - B := by
            rw [hsub]
            exact Nat.dvd_sub hprev.2 hfour
          change B ≤ candidate (n + 1) ∧ 4 ∣ candidate (n + 1) - B
          rw [hcs']
          exact ⟨hc, hnewmod⟩
  exact walk k le_rfl


end OMA.T83BarrierOrbit
namespace OMA.T83Barrier
open OMA.S_oeis_a261302 (a)

/-- If the current candidate lost less than four common multiples of the
prefix jump widths, reaching the late part of a large reset interval forces
the common multiple to exceed two sevenths of the restart index. -/
lemma late_requires_large_multiple {s n L : ℕ} (hs : 333333 ≤ s) (hz : a s=0)
    (hsn : s < n) (hpos : ∀ i, s < i → i ≤ n → 0 < a i)
    (hj : 1 < Nat.gcd (a n) (2*n+1))
    (late : 99*a (n+1) < 20*(2*(n+1)+1))
    (bar : 3*(2*s+1)+2 < 2*a (n+1)+(2*(n+1)+1)+4*L) :
    2*s < 7*L := by
  obtain ⟨val, vb, vs⟩ := OMA.T83Potential.exists_bounded_transition
  have he := OMA.T83ZeroRatio.post_jump_budget
    val vs (by omega) hz hsn hpos hj
  have hb := vb (3*(2*s+1)+2)
  omega
end OMA.T83Barrier
namespace OMA.T83Barrier
open OMA.S_oeis_a261302 (a)

lemma all_multiples_large {s n : ℕ} (hs : 333333 ≤ s) (hz : a s=0)
    (hsn : s < n) (hpos : ∀ i, s < i → i ≤ n+1 → 0 < a i)
    (hj : 1 < Nat.gcd (a n) (2*n+1))
    (late : 99*a (n+1) < 20*(2*(n+1)+1)) :
    ∀ L : ℕ, Odd L →
      (∀ j, s < j → j ≤ n → 1 < Nat.gcd (a j) (2*j+1) → Nat.gcd (a j) (2*j+1) ∣ L) →
      2*s < 7*L := by
  intro L oddL divL
  by_cases hl : 4*L+2 ≤ 3*(2*s+1)+2
  · obtain ⟨B,hB,hle,hgap,hmod,hLB⟩ := exists_barrier oddL hl
    let k := n-s
    have hend : s+1+k=n+1 := by dsimp [k]; omega
    have hstep := OMA.T83BarrierOrbit.prefix_barrier s k B L
      (OMA.R_oeis_a261302_R1.restart s (by omega) hz) hB hle hmod
      (fun r hr => hpos (s+1+r) (by omega) (by omega))
      (fun r hr => divL (s+1+r) (by omega) (by omega)) hLB
    rw [hend] at hstep
    have hbound := hstep.1
    change B ≤ 2*a (n+1)+(2*(n+1)+1) at hbound
    exact late_requires_large_multiple hs hz hsn (fun i hi hh => hpos i hi (by omega)) hj late (by omega)
  · omega
end OMA.T83Barrier

namespace OMA.R_oeis_a261302_R1_H2_R1_H2_R1

open OMA.S_oeis_a261302 (a)
open OMA.T83ZeroRatio (exists_surrounding_zeros next_zero_le_three_mul failure_forces_ratio_lt_five_halves)

/-- Finite event-block certificates cover the initial range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 1000000000000 → 0 < a n →
    1 < Nat.gcd (a n) (2*n+1) → 0 < a (n+1) →
    let D := 2*a (n+1)+(2*(n+1)+1)
    ¬ D.Prime → ¬ 5 ∣ D → D < 7*(a (n+1)+1-D.minFac)

/-- Only late jumps in short consecutive-zero intervals need a bound on the number of
nonunit jumps through a positive updated composite not divisible by five. -/
def H2 : Prop :=
  ∀ s z n : ℕ, 333333333333 ≤ s → s < n → n+1 < z → a s = 0 → a z = 0 →
    (∀ i, s < i → i < z → 0 < a i) → 2*z < 5*s →
    99*a (n+1) < 20*(2*(n+1)+1) →
    (∀ L : ℕ, Odd L → (∀ j, s < j → j ≤ n → 1 < Nat.gcd (a j) (2*j+1) →
      Nat.gcd (a j) (2*j+1) ∣ L) → 2*s < 7*L) → 1 < Nat.gcd (a n) (2*n+1) →
    let D := 2*a (n+1)+(2*(n+1)+1)
    ¬ D.Prime → ¬ 5 ∣ D →
    128 * 2^(∑ i ∈ Finset.range (n+1),
      if s < i ∧ 1 < Nat.gcd (a i) (2*i+1) then 1 else 0) ≤ Nat.sqrt (3*(2*s+1)+2)

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1_H2_R1.H2 := by
  intro small rare n hn ha hj hnext
  dsimp only
  intro hcomp hf
  by_cases hn' : n < 1000000000000
  · exact small n hn hn' ha hj hnext hcomp hf
  · obtain ⟨s,z,hs,hsn,hnz,h0,hz,hp⟩ := exists_surrounding_zeros hn ha hj hnext
    have cap := next_zero_le_three_mul (by omega) h0 (by omega) hp
    have hlarge : 333333333333 ≤ s := by omega
    by_contra! bad
    have hw := failure_forces_ratio_lt_five_halves (by omega) h0 hsn hnz hz hp hj
      (by simpa only [Nat.add_assoc] using hcomp) (by simpa only [Nat.add_assoc] using bad)
    have late : 99*a (n+1) < 20*(2*(n+1)+1) := by
      by_contra! early
      exact (OMA.T83Late.large_remainder (by omega) early hcomp).not_ge bad
    have big := OMA.T83Barrier.all_multiples_large (by omega) h0 hsn
      (fun i hi hh => hp i hi (by omega)) hj late
    have cnt := rare s z n hlarge hsn hnz h0 hz hp hw late big hj hcomp hf
    exact (OMA.T83Log.many_jumps_of_failure (by omega) h0 hsn
      (fun i hi hin => hp i hi (by omega)) hj hcomp bad).not_ge cnt

end OMA.R_oeis_a261302_R1_H2_R1_H2_R1
