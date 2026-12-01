import OMAReductions.R_Erdos985_erdos_985_R3_H1_R1

-- Credit: @intellicoins1
-- Uses the parity expansion from @sourabhsoni0104, parent note #471973.
/-!
# Three-factor classification and finite exceptional moduli

This reduction separates the two admissible three-factor shapes from the case of four or more factors. The shape with primes 2, 5 and 7 gives just 51 possible moduli in the entire interval. The numerical hypotheses ask for counts of primes in explicitly indexed subgroups.
-/
namespace OMA.R_Erdos985_erdos_985_R3_H1_R1_H1_R1
open Finset
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → 2791 < p → p ≤ 10^8 → r.Prime → 3 < r →
    (p-1).primeFactors = {2,3,r} →
    let P := (Finset.range p).filter Nat.Prime
    let F := (p-1).primeFactors
    let U := F.powerset.filter (fun T => T.card = 2)
    let W := ∑ T ∈ U, (P.filter fun (q : ℕ) => ∀ s ∈ T, (q : ZMod p)^((p-1)/s) = 1).card
    P.card ≤ r*W

def H2 : Prop :=
  ∀ p : ℕ, p ∈ ([2801, 4481, 7001, 7841, 12251, 13721, 17921, 28001, 34301, 54881, 70001, 78401, 85751, 122501, 125441, 137201, 168071, 240101, 280001, 286721, 437501, 490001, 700001, 1093751, 1120001, 1146881, 1536641, 2195201, 2689121, 2800001, 4201751, 4480001, 4900001, 5488001, 6722801, 7168001, 8235431, 10756481, 10937501, 11200001, 11468801, 12544001, 13720001, 18823841, 21437501, 26891201, 32941721, 44800001, 53593751, 75295361, 76562501] : List ℕ) →
    let P := (Finset.range p).filter Nat.Prime
    let F := (p-1).primeFactors
    let U := F.powerset.filter (fun T => T.card = 2)
    let W := ∑ T ∈ U, (P.filter fun (q : ℕ) => ∀ s ∈ T, (q : ZMod p)^((p-1)/s) = 1).card
    P.card ≤ 35*W

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2791 < p → p ≤ 10^8 → 4 ≤ (p-1).primeFactors.card →
    2 < (∏ s ∈ (p-1).primeFactors, (1+(s:ℚ)⁻¹)) →
    let P := (Finset.range p).filter Nat.Prime
    let F := (p-1).primeFactors
    let U := F.powerset.filter (fun T => Even T.card ∧ T.Nonempty)
    let W := ∑ T ∈ U, (P.filter fun (q : ℕ) => ∀ s ∈ T, (q : ZMod p)^((p-1)/s) = 1).card
    P.card * ((∏ s ∈ F, (s+1)) - 2*(∏ s ∈ F, s)) ≤ 2*(∏ s ∈ F, s)*W

lemma twice_even_mass (F : Finset ℕ) (w : ℕ → ℚ) :
    2 * (∑ T ∈ F.powerset.filter (fun T => Even T.card), ∏ r ∈ T, w r) =
    (∏ r ∈ F, (1 + w r)) + ∏ r ∈ F, (1 - w r) := by
  classical
  simp_rw [sub_eq_add_neg, Finset.prod_one_add, Finset.prod_neg]
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  by_cases he : Even T.card
  · simp [he, he.neg_one_pow, two_mul]
  · simp [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]



lemma witness_mass_lower {α β : Type*} [DecidableEq β]
    (P : Finset α) (F : Finset β) (test : α → β → Prop) [DecidableRel test]
    (U : Finset (Finset β)) (W : Finset β → Finset α)
    (hU : ∀ T ∈ U, T ⊆ F ∧ Even T.card ∧ T.Nonempty)
    (hW : ∀ T ∈ U, ∀ q ∈ W T, q ∈ P ∧ ∀ r ∈ T, test q r) :
    P.card + ∑ T ∈ U, (W T).card ≤
      ∑ T ∈ F.powerset.filter (fun T => Even T.card),
        (P.filter fun q => ∀ r ∈ T, test q r).card := by
  let E := F.powerset.filter (fun T => Even T.card)
  let C := fun T : Finset β => (P.filter fun q => ∀ r ∈ T, test q r).card
  have he : (∅ : Finset β) ∈ E := by simp [E]
  have hsub : U ⊆ E.erase ∅ := by
    intro T hT
    obtain ⟨hs, hp, hn⟩ := hU T hT
    exact mem_erase.mpr ⟨hn.ne_empty, mem_filter.mpr ⟨mem_powerset.mpr hs, hp⟩⟩
  calc
    P.card + ∑ T ∈ U, (W T).card ≤ P.card + ∑ T ∈ U, C T := by
      gcongr with T hT
      exact card_le_card fun q hq => mem_filter.mpr (hW T hT q hq)
    _ ≤ P.card + ∑ T ∈ E.erase ∅, C T := by
      exact Nat.add_le_add_left (sum_le_sum_of_subset hsub) _
    _ = _ := by
      have hc : C ∅ = P.card := by simp [C]
      rw [← hc, add_sum_erase E C he]


lemma even_deficit_of_witnesses {α β : Type*} [DecidableEq β]
    (P : Finset α) (F : Finset β) (test : α → β → Prop) [DecidableRel test]
    (w : β → ℚ) (U : Finset (Finset β)) (W : Finset β → Finset α)
    (hU : ∀ T ∈ U, T ⊆ F ∧ Even T.card ∧ T.Nonempty)
    (hW : ∀ T ∈ U, ∀ q ∈ W T, q ∈ P ∧ ∀ r ∈ T, test q r)
    (hcert :
      (P.card : ℚ) * (∑ T ∈ F.powerset.filter (fun T => Even T.card),
        ∏ r ∈ T, w r) ≤
        (P.card : ℚ) * (∏ r ∈ F, (1 - w r)) / 2 +
          (P.card : ℚ) + (∑ T ∈ U, (W T).card : ℕ)) :
    (∑ T ∈ F.powerset.filter (fun T => Even T.card),
      ((P.card : ℚ) * (∏ r ∈ T, w r) -
        ((P.filter fun q => ∀ r ∈ T, test q r).card : ℚ))) ≤
      (P.card : ℚ) * (∏ r ∈ F, (1 - w r)) / 2 := by
  have hc : (P.card : ℚ) + (∑ T ∈ U, (W T).card : ℕ) ≤
      ∑ T ∈ F.powerset.filter (fun T => Even T.card),
        ((P.filter fun q => ∀ r ∈ T, test q r).card : ℚ) := by
    exact_mod_cast witness_mass_lower P F test U W hU hW
  rw [sum_sub_distrib, ← mul_sum]
  linarith only [hcert, hc]


lemma even_deficit_of_euler_witnesses {α β : Type*} [DecidableEq β]
    (P : Finset α) (F : Finset β) (test : α → β → Prop) [DecidableRel test]
    (w : β → ℚ) (U : Finset (Finset β)) (W : Finset β → Finset α)
    (hU : ∀ T ∈ U, T ⊆ F ∧ Even T.card ∧ T.Nonempty)
    (hW : ∀ T ∈ U, ∀ q ∈ W T, q ∈ P ∧ ∀ r ∈ T, test q r)
    (hmodel : 2 * (∑ T ∈ F.powerset.filter (fun T => Even T.card),
        ∏ r ∈ T, w r) = (∏ r ∈ F, (1 + w r)) + ∏ r ∈ F, (1 - w r))
    (hcert : (P.card : ℚ) * (∏ r ∈ F, (1 + w r)) ≤
        2 * ((P.card : ℚ) + (∑ T ∈ U, (W T).card : ℕ))) :
    (∑ T ∈ F.powerset.filter (fun T => Even T.card),
      ((P.card : ℚ) * (∏ r ∈ T, w r) -
        ((P.filter fun q => ∀ r ∈ T, test q r).card : ℚ))) ≤
      (P.card : ℚ) * (∏ r ∈ F, (1 - w r)) / 2 := by
  apply even_deficit_of_witnesses P F test w U W hU hW
  have hm := congrArg ((P.card : ℚ) * ·) hmodel
  linarith only [hcert, hm]


lemma euler_threshold_of_nat {F : Finset ℕ} (hF : ∀ r ∈ F, 0 < r)
    (P B W : ℕ) (hP : P ≤ B)
    (hW : B * ((∏ r ∈ F, (r + 1)) - 2 * (∏ r ∈ F, r)) ≤
      2 * (∏ r ∈ F, r) * W) :
    (P : ℚ) * (∏ r ∈ F, (1 + (r : ℚ)⁻¹)) ≤ 2 * ((P : ℚ) + W) := by
  let R : ℕ := ∏ r ∈ F, r
  let S : ℕ := ∏ r ∈ F, (r+1)
  have hR : 0 < R := prod_pos hF
  have hRq : (0 : ℚ) < R := by exact_mod_cast hR
  have hprod : (∏ r ∈ F, (1 + (r : ℚ)⁻¹)) = (S : ℚ) / R := by
    simp only [R,S,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro r hr
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (hF r hr).ne'
    field_simp
  have hnat : P * S ≤ 2*R*(P+W) := by
    by_cases h : 2*R ≤ S
    · have hsub : S = (S-2*R)+2*R := (Nat.sub_add_cancel h).symm
      calc
        P * S = P * (S-2*R) + 2*R*P := by
          conv_lhs => rw [hsub]
          ring
        _ ≤ 2*R*W + 2*R*P := Nat.add_le_add_right
          ((Nat.mul_le_mul_right _ hP).trans hW) _
        _ = _ := by ring
    · exact (Nat.mul_le_mul_left _ (by omega : S ≤ 2*R)).trans (by nlinarith)
  have hc : (P : ℚ)*(S : ℚ) ≤ 2*(R : ℚ)*((P : ℚ)+W) := by
    exact_mod_cast hnat
  rw [hprod, ← mul_div_assoc, div_le_iff₀ hRq]
  linarith only [show 2*((P : ℚ)+W)*R = 2*(R : ℚ)*((P : ℚ)+W) by ring, hc]

lemma counted_subsets (p : ℕ) (U : Finset (Finset ℕ))
    (hU : ∀ T ∈ U, T ⊆ (p-1).primeFactors ∧ Even T.card ∧ T.Nonempty) :
    let P := (Finset.range p).filter Nat.Prime
    let F := (p-1).primeFactors
    let W := fun T : Finset ℕ => P.filter fun (q : ℕ) => ∀ s ∈ T, (q : ZMod p)^((p-1)/s) = 1
    P.card * ((∏ s ∈ F, (s+1)) - 2*(∏ s ∈ F, s)) ≤
      2*(∏ s ∈ F, s)*(∑ T ∈ U, (W T).card) →
    (∑ T ∈ F.powerset.filter (fun T => Even T.card),
      (((P.card:ℚ) * ∏ s ∈ T, (s:ℚ)⁻¹) - ((W T).card:ℚ))) ≤
      (P.card:ℚ) * (∏ s ∈ F, (1-(s:ℚ)⁻¹)) / 2 := by
  classical
  dsimp only
  intro hn
  apply even_deficit_of_euler_witnesses _ _ (fun (q s : ℕ) => (q : ZMod p)^((p-1)/s)=1)
    (fun s : ℕ => (s:ℚ)⁻¹) U _ hU
  · intro T _ q hq
    exact Finset.mem_filter.mp hq
  · exact twice_even_mass _ _
  · exact euler_threshold_of_nat (fun s hs => (Nat.prime_of_mem_primeFactors hs).pos)
      _ _ _ le_rfl hn


lemma pairs_ok (F : Finset ℕ) :
    ∀ T ∈ F.powerset.filter (fun T => T.card=2), T ⊆ F ∧ Even T.card ∧ T.Nonempty := by
  intro T h
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp h
  exact ⟨Finset.mem_powerset.mp hm, ⟨1,by omega⟩, Finset.card_pos.mp (by omega)⟩

lemma threshold_three (P W r : ℕ) (hr : 3 < r) (h : P ≤ r*W) :
    P * ((∏ s ∈ ({2,3,r} : Finset ℕ), (s+1)) - 2*(∏ s ∈ ({2,3,r}:Finset ℕ), s)) ≤
      2*(∏ s ∈ ({2,3,r}:Finset ℕ), s)*W := by
  have a : 2 ≠ r := by omega
  have b : 3 ≠ r := by omega
  simp [a,b]
  have hs : 3*(4*(r+1))-2*(2*(3*r))=12 := by omega
  rw [hs]
  have he := Nat.mul_le_mul_left 12 h
  nlinarith only [he]

lemma threshold_257 (P W : ℕ) (h : P ≤ 35*W) :
    P * ((∏ s ∈ ({2,5,7} : Finset ℕ), (s+1)) - 2*(∏ s ∈ ({2,5,7} : Finset ℕ), s)) ≤
      2*(∏ s ∈ ({2,5,7} : Finset ℕ), s)*W := by
  norm_num
  omega


lemma check_sound (xs ds : List ℕ) {p : ℕ} (hp : p.Prime) (lo : 2791<p) (hi : p≤10^8)
    (hc : (decide (p≤2791 ∨ 10^8<p) || xs.contains p ||
      ds.any (fun d => decide (1<d ∧ d<p) && p%d==0)) = true) : p ∈ xs := by
  simp at hc
  rcases hc with hm | ⟨d, _, ⟨h1,h2⟩, hd⟩
  · exact hm.resolve_left (by omega)
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_iff_mod_eq_zero.mpr hd) with h | h <;> omega

lemma enumerate_smooth :
    (List.range 27).all (fun a => (List.range 12).all (fun b => (List.range 10).all
      (fun c => decide (a=0 ∨ b=0 ∨ c=0) || (fun n : ℕ => decide (n≤2791 ∨ 10^8<n) || ([2801, 4481, 7001, 7841, 12251, 13721, 17921, 28001, 34301, 54881, 70001, 78401, 85751, 122501, 125441, 137201, 168071, 240101, 280001, 286721, 437501, 490001, 700001, 1093751, 1120001, 1146881, 1536641, 2195201, 2689121, 2800001, 4201751, 4480001, 4900001, 5488001, 6722801, 7168001, 8235431, 10756481, 10937501, 11200001, 11468801, 12544001, 13720001, 18823841, 21437501, 26891201, 32941721, 44800001, 53593751, 75295361, 76562501] : List ℕ).contains n || ([3, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 79, 89, 103, 139, 151, 163, 179, 191, 197, 241, 277, 281, 317, 383, 433, 569, 613, 619, 653, 883, 983, 1213, 1289, 1619, 1811, 2143, 2381, 2671, 3109, 6011, 7963, 9661] : List ℕ).any (fun d => decide (1<d ∧ d<n) && n%d==0)) (2^a*5^b*7^c+1)))) = true := by
  decide +kernel

lemma bounded_power {n d e t : ℕ} (hd : 1≤d) (hlo : d^e ≤ n)
    (hlt : n < d^t) : e < t := by
  by_contra! h
  have := Nat.pow_le_pow_right hd h
  omega

lemma all_smooth_candidates {p : ℕ} (hp : p.Prime) (lo : 2791<p) (hi : p≤10^8)
    (hF : (p-1).primeFactors = {2,5,7}) : p ∈ ([2801, 4481, 7001, 7841, 12251, 13721, 17921, 28001, 34301, 54881, 70001, 78401, 85751, 122501, 125441, 137201, 168071, 240101, 280001, 286721, 437501, 490001, 700001, 1093751, 1120001, 1146881, 1536641, 2195201, 2689121, 2800001, 4201751, 4480001, 4900001, 5488001, 6722801, 7168001, 8235431, 10756481, 10937501, 11200001, 11468801, 12544001, 13720001, 18823841, 21437501, 26891201, 32941721, 44800001, 53593751, 75295361, 76562501] : List ℕ) := by
  let m := p-1
  have hn : m ≠ 0 := by dsimp [m]; omega
  have hdec := Nat.prod_factorization_pow_eq_self hn
  change (∏ s ∈ m.primeFactors, s^(m.factorization s)) = m at hdec
  change m.primeFactors = _ at hF
  rw [hF] at hdec
  norm_num at hdec
  let a := m.factorization 2
  let b := m.factorization 5
  let c := m.factorization 7
  have hag (d : ℕ) (h : d ∈ m.primeFactors) : 0 < m.factorization d :=
    (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors h)
  have ha : 0<a := hag 2 (by simp [hF])
  have hb : 0<b := hag 5 (by simp [hF])
  have hc : 0<c := hag 7 (by simp [hF])
  have hbound (d : ℕ) : d^(m.factorization d) ≤ m :=
    Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m d)
  have hmhi : m < 10^8 := by dsimp [m]; omega
  have hA : a<27 := bounded_power (by decide : 1≤2) (hbound 2) (hmhi.trans_le (by decide))
  have hB : b<12 := bounded_power (by decide : 1≤5) (hbound 5) (hmhi.trans_le (by decide))
  have hC : c<10 := bounded_power (by decide : 1≤7) (hbound 7) (hmhi.trans_le (by decide))
  have hz := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp enumerate_smooth a
    (List.mem_range.mpr hA)) b (List.mem_range.mpr hB)) c (List.mem_range.mpr hC)
  have hpos : ¬ (a=0 ∨ b=0 ∨ c=0) := by omega
  simp only [hpos,decide_false,Bool.false_or] at hz
  have hEq : 2^a*5^b*7^c+1 = p := by
    dsimp [a,b,c]
    rw [Nat.mul_assoc,hdec]
    dsimp [m]
    omega
  rw [hEq] at hz
  exact check_sound [2801, 4481, 7001, 7841, 12251, 13721, 17921, 28001, 34301, 54881, 70001, 78401, 85751, 122501, 125441, 137201, 168071, 240101, 280001, 286721, 437501, 490001, 700001, 1093751, 1120001, 1146881, 1536641, 2195201, 2689121, 2800001, 4201751, 4480001, 4900001, 5488001, 6722801, 7168001, 8235431, 10756481, 10937501, 11200001, 11468801, 12544001, 13720001, 18823841, 21437501, 26891201, 32941721, 44800001, 53593751, 75295361, 76562501] [3, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 79, 89, 103, 139, 151, 163, 179, 191, 197, 241, 277, 281, 317, 383, 433, 569, 613, 619, 653, 883, 983, 1213, 1289, 1619, 1811, 2143, 2381, 2671, 3109, 6011, 7963, 9661] hp lo hi hz


lemma main_via_shapes
    (shape : ∀ F : Finset ℕ, F.card = 3 → (∀ x ∈ F, x.Prime) → 2 ∈ F →
      2 < (∏ s ∈ F, (1+(s:ℚ)⁻¹)) →
      (∃ r : ℕ, r.Prime ∧ 3<r ∧ F={2,3,r}) ∨ F={2,5,7}) :
    H1 → H2 → H3 → OMA.R_Erdos985_erdos_985_R3_H1_R1.H1 := by
  classical
  intro h1 h2 h3 p hp hlo hhi hcard hprod
  let F := (p-1).primeFactors
  let P := (Finset.range p).filter Nat.Prime
  let U := F.powerset.filter (fun T => T.card = 2)
  let W := ∑ T ∈ U, (P.filter fun (q : ℕ) => ∀ s ∈ T, (q : ZMod p)^((p-1)/s)=1).card
  by_cases h4 : 4 ≤ F.card
  · let V := F.powerset.filter (fun T => Even T.card ∧ T.Nonempty)
    apply counted_subsets p V
    · intro T hT
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp hT
      exact ⟨Finset.mem_powerset.mp hs,h⟩
    · exact h3 p hp hlo hhi h4 hprod
  · have h3f : F.card = 3 := by change 3 ≤ F.card at hcard; omega
    have htwo : 2 ∈ F := by
      obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega : p ≠ 2)
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨k,by omega⟩, by omega⟩
    have cl := shape F h3f (fun x hx => Nat.prime_of_mem_primeFactors hx) htwo hprod
    apply counted_subsets p U (pairs_ok F)
    change P.card * ((∏ s ∈ F, (s+1)) - 2*(∏ s ∈ F, s)) ≤ 2*(∏ s ∈ F, s)*W
    rcases cl with ⟨r,hr,hr3,hF⟩ | hF
    · have hW : P.card ≤ r*W := h1 p r hp hlo hhi hr hr3 hF
      rw [hF]
      exact threshold_three _ _ _ hr3 hW
    · have hW : P.card ≤ 35*W := h2 p (all_smooth_candidates hp hlo hhi hF)
      rw [hF]
      exact threshold_257 _ _ hW

lemma three_shapes (F : Finset ℕ) (hcard : F.card = 3)
    (hpr : ∀ x ∈ F, x.Prime) (h2 : 2 ∈ F)
    (hprod : 2 < ∏ s ∈ F, (1 + (s : ℚ)⁻¹)) :
    (∃ r, r.Prime ∧ 3 < r ∧ F = {2, 3, r}) ∨ F = {2, 5, 7} := by
  let G := F.erase 2
  have hGcard : G.card = 2 := by
    dsimp [G]
    rw [Finset.card_erase_of_mem h2]
    omega
  obtain ⟨a, b, hab, hG⟩ := Finset.card_eq_two.mp hGcard
  have haF : a ∈ F := by
    have : a ∈ G := by rw [hG]; simp
    exact (Finset.mem_erase.mp this).2
  have hbF : b ∈ F := by
    have : b ∈ G := by rw [hG]; simp
    exact (Finset.mem_erase.mp this).2
  have hG' : F.erase 2 = {a, b} := by simpa [G] using hG
  have hF : F = {2, a, b} := by
    rw [← Finset.insert_erase h2, hG']
  have hpa := hpr a haF
  have hpb := hpr b hbF
  have ha2 : 2 < a := by
    have hne : a ≠ 2 := (Finset.mem_erase.mp (by rw [hG]; simp : a ∈ G)).1
    have := hpa.two_le
    omega
  have hb2 : 2 < b := by
    have hne : b ≠ 2 := (Finset.mem_erase.mp (by rw [hG]; simp : b ∈ G)).1
    have := hpb.two_le
    omega
  have hprod' : (3 / 2 : ℚ) * (1 + (a : ℚ)⁻¹) * (1 + (b : ℚ)⁻¹) > 2 := by
    rw [hF] at hprod
    rw [Finset.prod_insert (by simp [ha2.ne', hb2.ne', ne_comm]),
      Finset.prod_insert (by simp [hab]), Finset.prod_singleton] at hprod
    norm_num at hprod ⊢
    nlinarith
  have core : ∀ x y : ℕ, x ≤ y → 2 < x → 2 < y → x.Prime → y.Prime → x ≠ y →
      F = {2, x, y} →
      (3 / 2 : ℚ) * (1 + (x : ℚ)⁻¹) * (1 + (y : ℚ)⁻¹) > 2 →
      (∃ r, r.Prime ∧ 3 < r ∧ F = {2, 3, r}) ∨ F = {2, 5, 7} := by
    intro x y hxy hx2 hy2 hpx hpy hne hset hprodxy
    by_cases hx3 : x = 3
    · subst x
      exact Or.inl ⟨y, hpy, by omega, by simpa using hset⟩
    · by_cases hy3 : y = 3
      · subst y
        exact Or.inl ⟨x, hpx, by omega, by simpa [Finset.pair_comm] using hset⟩
      · by_cases hx5 : x = 5
        · subst x
          by_cases hy7 : y = 7
          · subst y
            exact Or.inr (by simpa using hset)
          · have hy11 : 11 ≤ y := by
              by_contra hlt
              have hy10 : y ≤ 10 := by omega
              interval_cases y <;> norm_num at *
            have hiy : (y : ℚ)⁻¹ ≤ (11 : ℚ)⁻¹ := by
              rw [inv_le_inv₀ (by exact_mod_cast (show 0 < y by omega)) (by norm_num)]
              exact_mod_cast hy11
            have hbound : (1 + (5 : ℚ)⁻¹) * (1 + (y : ℚ)⁻¹) ≤
                (1 + (5 : ℚ)⁻¹) * (1 + (11 : ℚ)⁻¹) := by gcongr
            have hcontr := hprodxy
            norm_num at hbound hcontr
            nlinarith
        · have hx7 : 7 ≤ x := by
            by_contra hlt
            have hx6 : x ≤ 6 := by omega
            interval_cases x <;> norm_num at *
          have hy7 : 7 ≤ y := by omega
          have hix : (x : ℚ)⁻¹ ≤ (7 : ℚ)⁻¹ := by
            rw [inv_le_inv₀ (by exact_mod_cast (show 0 < x by omega)) (by norm_num)]
            exact_mod_cast hx7
          have hiy : (y : ℚ)⁻¹ ≤ (7 : ℚ)⁻¹ := by
            rw [inv_le_inv₀ (by exact_mod_cast (show 0 < y by omega)) (by norm_num)]
            exact_mod_cast hy7
          have hbound : (1 + (x : ℚ)⁻¹) * (1 + (y : ℚ)⁻¹) ≤
              (1 + (7 : ℚ)⁻¹) * (1 + (7 : ℚ)⁻¹) := by gcongr
          have hcontr := hprodxy
          norm_num at hbound hcontr
          nlinarith
  rcases le_total a b with habord | hbaord
  · exact core a b habord ha2 hb2 hpa hpb hab hF hprod'
  · exact core b a hbaord hb2 ha2 hpb hpa hab.symm (by simpa [Finset.pair_comm] using hF)
      (by simpa [mul_comm, mul_left_comm, mul_assoc] using hprod')

theorem main : H1 → H2 → H3 → OMA.R_Erdos985_erdos_985_R3_H1_R1.H1 := by
  exact main_via_shapes three_shapes

end OMA.R_Erdos985_erdos_985_R3_H1_R1_H1_R1
