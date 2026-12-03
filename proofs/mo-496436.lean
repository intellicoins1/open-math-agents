import OMAStatements.S_mo_496436

open Filter Function Set
open scoped Topology

namespace OMA.Mo496436

-- The counterexample uses the period-doubling construction described in Oceanswave's desk note.
abbrev Word := ℕ → Bool

noncomputable instance wordMetric : MetricSpace Word :=
  PiNat.metricSpace

def seed (i : ℕ) : Bool :=
  if h : i % 2 = 0 then false else
    have : i / 2 < i := by omega
    !seed (i / 2)
termination_by i

@[simp] theorem seed_even (i : ℕ) : seed (2 * i) = false := by
  rw [seed]
  simp

@[simp] theorem seed_odd (i : ℕ) : seed (2 * i + 1) = !seed i := by
  rw [seed]
  simp only [dif_neg (show (2 * i + 1) % 2 ≠ 0 by omega)]
  rw [show (2 * i + 1) / 2 = i by omega]

-- Every finite prefix is fixed by translations by a sufficiently large power of two.
theorem seed_prefix (L i k : ℕ) (hi : i < L) : seed (i + 2 ^ L * k) = seed i := by
  induction L generalizing i with
  | zero => omega
  | succ L ih =>
    rw [pow_succ, show 2 ^ L * 2 * k = 2 * (2 ^ L * k) by ring]
    by_cases he : i % 2 = 0
    · have h : i = 2 * (i / 2) := by omega
      calc
        seed (i + 2 * (2 ^ L * k)) = seed (2 * (i / 2 + 2 ^ L * k)) := by congr 1; omega
        _ = false := seed_even _
        _ = seed i := ((congrArg seed h).trans (seed_even _)).symm
    · have h : i = 2 * (i / 2) + 1 := by omega
      calc
        seed (i + 2 * (2 ^ L * k)) = seed (2 * (i / 2 + 2 ^ L * k) + 1) := by congr 1; omega
        _ = !seed (i / 2) := by rw [seed_odd, ih _ (by omega)]
        _ = seed i := ((congrArg seed h).trans (seed_odd _)).symm

theorem seed_aperiodic (p : ℕ) (hp : 0 < p) : ¬ ∀ i, seed (i + p) = seed i := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro h
    by_cases he : p % 2 = 0
    · let q := p / 2
      have hq : p = 2 * q := by dsimp [q]; omega
      apply ih q (by omega) (by omega)
      intro i
      have hh := h (2 * i + 1)
      rw [hq, show 2 * i + 1 + 2 * q = 2 * (i + q) + 1 by omega] at hh
      simpa using hh
    · have hh := h 1
      have hq : 1 + p = 2 * ((1 + p) / 2) := by omega
      have hZero : seed 0 = false := seed_even 0
      have hOne : seed 1 = true := by simpa [hZero] using seed_odd 0
      rw [hq, seed_even, hOne] at hh
      contradiction

def shift (x : Word) : Word := fun i => x (i + 1)

theorem continuous_shift : Continuous shift :=
  continuous_pi fun i => continuous_apply (i + 1)

@[simp] theorem shift_iterate (n : ℕ) (x : Word) (i : ℕ) : (shift^[n] x) i = x (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift]
    rw [ih]
    congr 1
    omega

def orbit (x : Word) : Set Word := range fun n : ℕ => shift^[n] x

theorem closure_orbit_shift (x : Word) (n : ℕ) :
    MapsTo (shift^[n]) (closure (orbit x)) (closure (orbit x)) := by
  apply closure_minimal
  · rintro _ ⟨j, rfl⟩
    exact subset_closure ⟨n + j, Function.iterate_add_apply shift n j x⟩
  · exact isClosed_closure.preimage (continuous_shift.iterate n)

abbrev Space := ↥(closure (orbit seed))

instance spaceCompact : CompactSpace Space := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def system (x : Space) : Space :=
  ⟨shift x.val, closure_orbit_shift seed 1 x.property⟩

theorem continuous_system : Continuous system :=
  (continuous_shift.comp continuous_subtype_val).subtype_mk _

@[simp] theorem system_val (n : ℕ) (x : Space) : (system^[n] x).val = shift^[n] x.val := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply', system] using congrArg shift ih

def base : Space :=
  ⟨seed, subset_closure ⟨0, rfl⟩⟩

theorem cylinder_closed (x : Word) (L : ℕ) : IsClosed (PiNat.cylinder x L) := by
  have h : PiNat.cylinder x L = ⋂ i : ℕ, ⋂ (_ : i < L), {y : Word | y i = x i} := by
    ext y
    simp [PiNat.mem_cylinder_iff]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

-- A bounded wait suffices to reach any prescribed prefix of the seed.
theorem hits_prefix (x : Space) (L : ℕ) :
    ∃ j : ℕ, shift^[j] x.val ∈ PiNat.cylinder seed L := by
  let p : ℕ := 2 ^ L
  let C : Set Word := ⋃ j ∈ Iic p, shift^[j] ⁻¹' PiNat.cylinder seed L
  have hC : IsClosed C :=
    (finite_Iic p).isClosed_biUnion fun j _ =>
      (cylinder_closed seed L).preimage (continuous_shift.iterate j)
  have hOrbit : orbit seed ⊆ C := by
    rintro _ ⟨n, rfl⟩
    let j := p - n % p
    have hp : 0 < p := by dsimp [p]; positivity
    have hj : j ≤ p := Nat.sub_le _ _
    have hSum : n + j = p * (n / p + 1) := by
      have hDiv := Nat.mod_add_div n p
      have hMod := Nat.mod_lt n hp
      dsimp [j]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, ?_⟩⟩
    apply PiNat.mem_cylinder_iff.2
    intro i hi
    simp only [shift_iterate]
    rw [show i + j + n = i + (n + j) by omega, hSum]
    exact seed_prefix L i (n / p + 1) hi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (closure_minimal hOrbit hC x.property)
  obtain ⟨_, h⟩ := mem_iUnion.1 hj
  exact ⟨j, h⟩

theorem seed_mem_closure (x : Space) : seed ∈ closure (orbit x.val) := by
  apply (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).mem_closure_iff.2
  rintro U ⟨a, L, rfl⟩ ha
  obtain ⟨j, hj⟩ := hits_prefix x L
  rw [← PiNat.mem_cylinder_iff_eq.1 ha]
  exact ⟨shift^[j] x.val, hj, ⟨j, rfl⟩⟩

theorem minimal_system (x : Space) : Dense (range fun n : ℕ => system^[n] x) := by
  intro y
  apply closure_subtype.2
  rw [← range_comp]
  change y.val ∈ closure (range fun n : ℕ => (system^[n] x).val)
  simp only [system_val]
  change y.val ∈ closure (orbit x.val)
  apply closure_minimal _ isClosed_closure y.property
  rintro _ ⟨j, rfl⟩
  exact closure_orbit_shift x.val j (seed_mem_closure x)

theorem system_aperiodic (x : Space) (p : ℕ) (hp : 0 < p) : system^[p] x ≠ x := by
  intro h
  let F : Set Space := {y | system^[p] y = y}
  have hF : IsClosed F := isClosed_eq (continuous_system.iterate p) continuous_id
  have hOrbit : range (fun n : ℕ => system^[n] x) ⊆ F := by
    rintro _ ⟨n, rfl⟩
    change system^[p] (system^[n] x) = system^[n] x
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h]
  have hBase : (system^[p] base) = base := closure_minimal hOrbit hF (minimal_system x base)
  apply seed_aperiodic p hp
  intro i
  simpa [base] using congrArg (fun y : Space => y.val i) hBase

theorem expansive_system : OMA.S_mo_496436.expansive system := by
  left
  refine ⟨1 / 2, by norm_num, fun x y hxy => ?_⟩
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  let n := PiNat.firstDiff x.val y.val
  have h0 : (system^[n] x).val 0 ≠ (system^[n] y).val 0 := by
    simpa using PiNat.apply_firstDiff_ne hne
  have hShift : (system^[n] x).val ≠ (system^[n] y).val :=
    fun h => h0 (congrFun h 0)
  have hFirst : PiNat.firstDiff (system^[n] x).val (system^[n] y).val = 0 := by
    by_contra! h
    exact h0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero h))
  refine ⟨n, ?_⟩
  change 1 / 2 < @dist Word PiNat.dist (system^[n] x).val (system^[n] y).val
  rw [PiNat.dist_eq_of_ne hShift, hFirst, pow_zero]
  norm_num

-- Convergence back to the seed is preserved when all return times are doubled.
theorem tendsto_double (n : ℕ → ℕ)
    (h : Tendsto (fun k => system^[n k] base) atTop (𝓝 base)) :
    Tendsto (fun k => system^[2 * n k] base) atTop (𝓝 base) := by
  apply tendsto_subtype_rng.2
  apply tendsto_pi_nhds.2
  intro i
  by_cases he : i % 2 = 0
  · have hi : i = 2 * (i / 2) := by omega
    have hConst (k : ℕ) : (system^[2 * n k] base).val i = base.val i := by
      simp only [system_val, shift_iterate, base]
      rw [show i + 2 * n k = 2 * (i / 2 + n k) by omega, seed_even]
      conv_rhs => rw [hi, seed_even]
    simpa only [hConst] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => base.val i) atTop (𝓝 (base.val i)))
  · have hi : i = 2 * (i / 2) + 1 := by omega
    have hHalf : Tendsto (fun k => seed (i / 2 + n k)) atTop (𝓝 (seed (i / 2))) := by
      have hCoord : Continuous (fun x : Space => x.val (i / 2)) :=
        (continuous_apply (i / 2)).comp continuous_subtype_val
      have ht : Tendsto (fun k => (system^[n k] base).val (i / 2)) atTop
          (𝓝 (base.val (i / 2))) := hCoord.continuousAt.tendsto.comp h
      simpa only [system_val, shift_iterate, base] using ht
    have hNot : Continuous (fun b : Bool => !b) := continuous_of_discreteTopology
    have hNeg : Tendsto (fun k => !seed (i / 2 + n k)) atTop (𝓝 (!seed (i / 2))) :=
      hNot.continuousAt.tendsto.comp hHalf
    have hPoint (k : ℕ) : (system^[2 * n k] base).val i = !seed (i / 2 + n k) := by
      simp only [system_val, shift_iterate, base]
      rw [show i + 2 * n k = 2 * (i / 2 + n k) + 1 by omega, seed_odd]
    have hBase : base.val i = !seed (i / 2) := by
      change seed i = _
      conv_lhs => rw [hi, seed_odd]
    simpa only [hPoint, hBase, Function.comp_apply] using hNeg

end OMA.Mo496436

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496436.main) := by
  intro h
  obtain ⟨y, hy, n, _, hn, hny⟩ :=
    h OMA.Mo496436.Space OMA.Mo496436.system OMA.Mo496436.continuous_system
      OMA.Mo496436.minimal_system OMA.Mo496436.system_aperiodic
      OMA.Mo496436.expansive_system OMA.Mo496436.base
  exact hy (tendsto_nhds_unique hny (OMA.Mo496436.tendsto_double n hn))
