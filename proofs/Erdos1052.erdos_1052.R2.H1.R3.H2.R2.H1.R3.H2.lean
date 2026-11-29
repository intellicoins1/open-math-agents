import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3
import Mathlib

namespace OMA.Fable

theorem two_part (n : ℕ) (hn : 0 < n) (h3 : 3 ≤ n.factorization 2)
    (hd : 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) :
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
      Odd (2 ^ n.factorization 2 + 1) ∧ n.factorization 2 = padicValNat 2 n := by
  have hodd : Odd (2 ^ n.factorization 2 + 1) :=
    (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  refine ⟨?_, hodd, Nat.factorization_def n Nat.prime_two⟩
  intro q hq
  have hq' := Nat.mem_primeFactors.mp hq
  have hqn : q ∣ n :=
    (hq'.2.1.trans hd).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
  refine Finset.mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr ⟨hq'.1, hqn, by omega⟩⟩
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hq'.2.1)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3.H2 := by
  intro n hU h3 hd
  exact OMA.Fable.two_part n hU.2 h3 hd
