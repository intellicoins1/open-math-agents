import OMAStatements.S_oeis_a198015

/-!
Disproof of the merged statement for OEIS A198015.

For a patch `M` with outer boundary length `B`, `N` darts, `V` vertices of which `D` have
degree two, and `I` inner faces (four pentagons, the rest hexagons), the dart counts give
`N + D = 3 V` and `N + 4 = B + 6 I`, and the Euler condition gives `V + I + 1 = N / 2 + 2`.
Together these force `2 D ≤ B + 2`. The boundary word `boundary n` has length `B = 8 n + 4`
and `4 n + 4` letters equal to two. These sit at pairwise distinct vertices because a face and
a vertex share at most one dart. So `D ≥ 4 n + 4 > (B + 2) / 2`, a contradiction. Hence every
class set is empty, the series is zero, and the claimed identity fails at the coefficient of `X^2`.
-/

namespace OMA.A198015Disproof
open OMA.S_oeis_a198015 PowerSeries

lemma mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k) :
    e ∈ orbit r d ↔ r.SameCycle d e := by
  simp [orbit]

lemma orbit_eq_iff {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k) :
    orbit r d = orbit r e ↔ r.SameCycle d e := by
  constructor
  · intro h
    have : d ∈ orbit r e := by rw [← h, mem_orbit]
    exact ((mem_orbit r e d).1 this).symm
  · intro h
    ext z
    rw [mem_orbit, mem_orbit]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

lemma orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r d ∈ orbits r :=
  Finset.mem_image_of_mem _ (Finset.mem_univ d)

lemma sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ F ∈ orbits r, F.card = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := orbits r) (f := orbit r) (by intro x _; exact orbit_mem_orbits r x)
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro F hF
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hF
  congr 1
  ext x
  rw [Finset.mem_filter, mem_orbit, orbit_eq_iff]
  simp only [Finset.mem_univ, true_and]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma sum_add_count {α : Type*} (S : Finset (Finset α)) (m : ℕ)
    (h : ∀ F ∈ S, F.card = m ∨ F.card = m + 1) :
    (∑ F ∈ S, F.card) + (S.filter (fun F => F.card = m)).card = (m + 1) * S.card := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro F hF
  rcases h F hF with h1 | h1 <;> simp [h1]

lemma isCycleOn_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    r.IsCycleOn ((orbit r d : Finset (Fin k)) : Set (Fin k)) := by
  refine ⟨⟨?_, fun _ _ _ _ hxy => r.injective hxy, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, mem_orbit] at hx ⊢
    exact hx.apply_right
  · intro y hy
    simp only [Finset.mem_coe, mem_orbit] at hy
    refine ⟨r.symm y, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_orbit]
    exact hy.symm_apply_right
  · intro x hx y hy
    simp only [Finset.mem_coe, mem_orbit] at hx hy
    exact hx.symm.trans hy

lemma count_map_range (g : ℕ → ℕ) (B a : ℕ) :
    ((List.range B).map g).count a = ((Finset.range B).filter (fun j => g j = a)).card := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : g B = a
    · rw [if_pos h, Finset.card_insert_eq_ite, if_neg (by simp)]
      simp [h]
    · rw [if_neg h]
      simp [h]

lemma side_length (s : ℕ) : (side s).length = 2 * s + 1 := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.length_cons,
      List.length_append, List.length_nil] at ih ⊢
    omega

lemma side_count (s : ℕ) : (side s).count 2 = s + 1 := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.count_cons,
      List.count_append] at ih ⊢
    simp at ih ⊢
    omega

lemma boundary_length (n : ℕ) : (boundary n).length = 4 * (2 * n + 1) := by
  simp only [boundary, List.length_append, side_length]
  ring

lemma boundary_count (n : ℕ) : (boundary n).count 2 = 4 * (n + 1) := by
  simp only [boundary, List.count_append, side_count]
  ring

lemma no_patch (n : ℕ) (M : MapData) (hM : IsPatch (boundary n) M) : False := by
  obtain ⟨-, -, -, -, -, -, hE, h67, hdeg, hin, h5c, -, hb⟩ := hM
  -- vertices
  have hV := sum_add_count (orbits M.turn) 2 (by
    intro F hF
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hF
    rcases hdeg d with h | ⟨h, -⟩
    · simp only [degree] at h
      omega
    · simp only [degree] at h
      omega)
  rw [sum_card_orbits] at hV
  -- faces
  have hout : outside M ∈ orbits (face M) := orbit_mem_orbits _ _
  have hI := sum_add_count (inside M) 5 hin
  rw [h5c] at hI
  have hsum := Finset.sum_erase_add (orbits (face M)) (fun F => F.card) hout
  rw [sum_card_orbits] at hsum
  have hcardF := Finset.card_erase_add_one hout
  simp only [inside] at hI
  -- boundary
  obtain ⟨d, hd, hw⟩ := hb
  have hlen : (boundaryWord M d).length = (outside M).card := by
    simp [boundaryWord]
  have hlen' : (outside M).card = 4 * (2 * n + 1) := by
    rw [← hlen]
    rcases hw with h | h <;> rw [h]
    · exact boundary_length n
    · rw [List.length_reverse]; exact boundary_length n
  have hcnt : (boundaryWord M d).count 2 = 4 * (n + 1) := by
    rcases hw with h | h <;> rw [h]
    · exact boundary_count n
    · rw [List.count_reverse]; exact boundary_count n
  rw [boundaryWord, count_map_range] at hcnt
  -- the orbit of d under face is the outside
  have hdo : orbit (face M) d = outside M := by
    rw [outside, orbit_eq_iff]
    exact ((mem_orbit _ _ _).1 hd).symm
  have hcyc := isCycleOn_orbit (face M) d
  have hdmem : d ∈ orbit (face M) d := (mem_orbit _ _ _).2 (Equiv.Perm.SameCycle.refl _ _)
  have hle := Finset.card_le_card_of_injOn
    (s := (Finset.range (outside M).card).filter
      (fun j => degree M ((face M ^ j) d) = 2))
    (t := (orbits M.turn).filter (fun F => F.card = 2))
    (fun j => orbit M.turn ((face M ^ j) d))
    (by
      intro j hj
      have hj' : j ∈ (Finset.range (outside M).card).filter
          (fun j => degree M ((face M ^ j) d) = 2) := hj
      exact Finset.mem_filter.2 ⟨orbit_mem_orbits _ _, (Finset.mem_filter.1 hj').2⟩)
    (by
      intro i hi j hj hij
      have hi' : i ∈ (Finset.range (outside M).card).filter
          (fun j => degree M ((face M ^ j) d) = 2) := hi
      have hj' : j ∈ (Finset.range (outside M).card).filter
          (fun j => degree M ((face M ^ j) d) = 2) := hj
      have hi2 := Finset.mem_range.1 (Finset.mem_filter.1 hi').1
      have hj2 := Finset.mem_range.1 (Finset.mem_filter.1 hj').1
      have ht : M.turn.SameCycle ((face M ^ i) d) ((face M ^ j) d) :=
        (orbit_eq_iff _ _ _).1 hij
      have hf : (face M).SameCycle ((face M ^ i) d) ((face M ^ j) d) :=
        Equiv.Perm.sameCycle_pow_left.2
          (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
      have heq := h67 _ _ hf ht
      have hmod := (hcyc.pow_apply_eq_pow_apply hdmem).1 heq
      rw [hdo] at hmod
      unfold Nat.ModEq at hmod
      rwa [Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hj2] at hmod)
  rw [hcnt] at hle
  omega

lemma classes_empty (n : ℕ) : IsEmpty (Classes (boundary n)) := by
  constructor
  intro q
  induction q using Quot.ind with
  | mk P => exact no_patch n P.1 P.2

lemma series_eq_zero : series = 0 := by
  ext n
  have := classes_empty n
  simp [series]

end OMA.A198015Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a198015.main) := by
  rintro ⟨-, h⟩
  rw [OMA.A198015Disproof.series_eq_zero, zero_mul] at h
  have h2 := congrArg (PowerSeries.coeff (0 + 2)) h
  rw [PowerSeries.coeff_mul_X_pow, map_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at h2
  simp at h2
