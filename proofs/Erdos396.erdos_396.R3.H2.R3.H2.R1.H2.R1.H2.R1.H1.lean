import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Fable

theorem gcd_prod_left (s : Finset ℕ) (a : ℕ → ℕ) (c : ℕ) :
    Nat.gcd (∏ i ∈ s, a i) c ∣ ∏ i ∈ s, Nat.gcd (a i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (Nat.gcd_mul_left_dvd_mul_gcd c (a x) (∏ i ∈ s, a i)).trans (Nat.mul_dvd_mul_left _ ih)

theorem gcd_prod_right (k : ℕ) (s : Finset ℕ) (c : ℕ → ℕ) :
    Nat.gcd k (∏ j ∈ s, c j) ∣ ∏ j ∈ s, Nat.gcd k (c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (Nat.gcd_mul_right_dvd_mul_gcd k (c x) (∏ j ∈ s, c j)).trans (Nat.mul_dvd_mul_left _ ih)

theorem gcd_dist (a c : ℕ) : Nat.gcd a c ∣ Nat.dist (2 * a) c := by
  have h1 : Nat.gcd a c ∣ 2 * a := Dvd.dvd.mul_left (Nat.gcd_dvd_left a c) 2
  have h2 : Nat.gcd a c ∣ c := Nat.gcd_dvd_right a c
  unfold Nat.dist
  exact Nat.dvd_add (Nat.dvd_sub h1 h2) (Nat.dvd_sub h2 h1)

theorem gcd_res (m L : ℕ) :
    ((m + L).descFactorial L ^ 2).gcd (2 ^ L * ∏ j ∈ Finset.range L, (2 * (m + j) + 1)) ∣
      2 ^ L * ∏ j ∈ Finset.range L,
        (∏ i ∈ Finset.range L, Nat.dist (2 * (i + 1)) (2 * j + 1)) ^ 2 := by
  have hP : (m + L).descFactorial L = ∏ i ∈ Finset.range L, (m + i + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    refine Eq.trans ?_ (Finset.prod_range_reflect (fun i => m + i + 1) L)
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    show m + L - i = m + (L - 1 - i) + 1
    omega
  have key : ∀ j, Nat.gcd ((m + L).descFactorial L ^ 2) (2 * (m + j) + 1) ∣
      (∏ i ∈ Finset.range L, Nat.dist (2 * (i + 1)) (2 * j + 1)) ^ 2 := by
    intro j
    have h1 : Nat.gcd ((m + L).descFactorial L) (2 * (m + j) + 1) ∣
        ∏ i ∈ Finset.range L, Nat.dist (2 * (i + 1)) (2 * j + 1) := by
      rw [hP]
      refine (gcd_prod_left (Finset.range L) (fun i => m + i + 1) (2 * (m + j) + 1)).trans ?_
      refine Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)
      have h2 := gcd_dist (m + i + 1) (2 * (m + j) + 1)
      have h3 : Nat.dist (2 * (m + i + 1)) (2 * (m + j) + 1) = Nat.dist (2 * (i + 1)) (2 * j + 1) := by
        unfold Nat.dist
        omega
      rw [h3] at h2
      exact h2
    simp only [sq]
    exact (Nat.gcd_mul_left_dvd_mul_gcd (2 * (m + j) + 1) _ _).trans (Nat.mul_dvd_mul h1 h1)
  refine (Nat.gcd_mul_right_dvd_mul_gcd ((m + L).descFactorial L ^ 2) (2 ^ L)
    (∏ j ∈ Finset.range L, (2 * (m + j) + 1))).trans ?_
  refine Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) ?_
  refine (gcd_prod_right ((m + L).descFactorial L ^ 2) (Finset.range L)
    (fun j => 2 * (m + j) + 1)).trans ?_
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => key j)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro m L
  exact OMA.Fable.gcd_res m L
