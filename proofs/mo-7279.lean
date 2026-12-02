import OMAStatements.S_mo_7279

-- uses note #1016966

open CategoryTheory OMA.S_mo_7279

universe u

namespace Mo7279

lemma shortExactQuotient {R X Y : Type u} [Ring R] [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] (f : X →ₗ[R] Y) (hf : Function.Injective f) :
    (ModuleCat.shortComplexOfCompEqZero f (LinearMap.range f).mkQ
      f.exact_map_mkQ_range.linearMap_comp_eq_zero).ShortExact :=
  ModuleCat.shortComplex_shortExact _ f.exact_map_mkQ_range hf (Submodule.mkQ_surjective _)

lemma injDimLE_iff {R : Type u} [Ring R] (n : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M] :
    InjDimLE R n M ↔ HasInjectiveDimensionLE (ModuleCat.of R M) n := by
  induction n generalizing M with
  | zero =>
    exact (Module.injective_iff_injective_object R M).trans
      injective_iff_hasInjectiveDimensionLT_one
  | succ n ih =>
    constructor
    · rintro ⟨I, aI, mI, f, hf, hI, hQ⟩
      letI := aI
      letI := mI
      have hCat := (Module.injective_iff_injective_object R I).mp hI
      exact ((shortExactQuotient f hf).hasInjectiveDimensionLT_X₃_iff n hCat).mp
        ((ih _).mp hQ)
    · intro hM
      obtain ⟨⟨I, hI, f, hmono⟩⟩ := EnoughInjectives.presentation (ModuleCat.of R M)
      have hf := (ModuleCat.mono_iff_injective f).mp hmono
      letI : Injective I := hI
      exact ⟨I, _, _, f.hom, hf, Module.injective_module_of_injective_object R I,
        (ih _).mpr (((shortExactQuotient f.hom hf).hasInjectiveDimensionLT_X₃_iff n hI).mpr hM)⟩

lemma directSumBound {R : Type u} [Ring R] (M : ℕ → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (n i : ℕ)
    (h : InjDimLE R n (DirectSum ℕ M)) : InjDimLE R n (M i) := by
  letI := (injDimLE_iff n _).mp h
  let r : Retract (ModuleCat.of R (M i)) (ModuleCat.of R (DirectSum ℕ M)) :=
    ⟨ModuleCat.ofHom (DirectSum.lof R ℕ M i), ModuleCat.ofHom (DirectSum.component R ℕ M i),
      ModuleCat.hom_ext (DirectSum.component_comp_lof_same R (M := M) i)⟩
  exact (injDimLE_iff n _).mpr (r.hasInjectiveDimensionLT (n + 1))

lemma sumNoFiniteBound {R : Type u} [Ring R] (M : ℕ → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hLarge : ∀ i, ¬ InjDimLE R i (M i)) : ¬ ∃ n, InjDimLE R n (DirectSum ℕ M) := by
  rintro ⟨n, hn⟩
  exact hLarge n (directSumBound M n n hn)

end Mo7279


open scoped BigOperators


namespace Mo7279

section Eventual

variable {K : Type u} [Ring K] {A : ℕ → Type u} [∀ n, Ring (A n)]
variable (c : ∀ n, K →+* A n)

def eventualRing : Subring (K × (∀ n, A n)) where
  carrier := { p | ∃ N, ∀ n, N ≤ n → p.2 n = c n p.1 }
  one_mem' := ⟨0, fun n _ => (map_one (c n)).symm⟩
  zero_mem' := ⟨0, fun n _ => (map_zero (c n)).symm⟩
  add_mem' := by
    rintro a b ⟨M, ha⟩ ⟨N, hb⟩
    refine ⟨max M N, fun n hn => ?_⟩
    change a.2 n + b.2 n = c n (a.1 + b.1)
    rw [map_add, ha n (by omega), hb n (by omega)]
  mul_mem' := by
    rintro a b ⟨M, ha⟩ ⟨N, hb⟩
    refine ⟨max M N, fun n hn => ?_⟩
    change a.2 n * b.2 n = c n (a.1 * b.1)
    rw [map_mul, ha n (by omega), hb n (by omega)]
  neg_mem' := by
    rintro a ⟨N, ha⟩
    refine ⟨N, fun n hn => ?_⟩
    change -a.2 n = c n (-a.1)
    rw [map_neg, ha n hn]

abbrev Eventual := ↥(eventualRing c)

def aug : Eventual c →+* K where
  toFun x := x.val.1
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def evalBlock (n : ℕ) : Eventual c →+* A n where
  toFun x := x.val.2 n
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def scalar : K →+* Eventual c where
  toFun a := ⟨(a, fun n => c n a), ⟨0, fun _ _ => rfl⟩⟩
  map_one' := Subtype.ext (Prod.ext rfl (funext fun n => map_one (c n)))
  map_zero' := Subtype.ext (Prod.ext rfl (funext fun n => map_zero (c n)))
  map_mul' a b := Subtype.ext (Prod.ext rfl (funext fun n => map_mul (c n) a b))
  map_add' a b := Subtype.ext (Prod.ext rfl (funext fun n => map_add (c n) a b))

@[simp] lemma aug_scalar (a : K) : aug c (scalar c a) = a := rfl

@[simp] lemma eval_scalar (n : ℕ) (a : K) : evalBlock c n (scalar c a) = c n a := rfl

def singleBlock (n : ℕ) (a : A n) : Eventual c := by
  refine ⟨(0, Function.update (0 : ∀ j, A j) n a), ⟨n + 1, fun j hj => ?_⟩⟩
  change Function.update (0 : ∀ j, A j) n a j = c j 0
  simp [Function.update_of_ne (show j ≠ n by omega)]

@[simp] lemma aug_singleBlock (n : ℕ) (a : A n) : aug c (singleBlock c n a) = 0 := rfl

@[simp] lemma eval_singleBlock_same (n : ℕ) (a : A n) :
    evalBlock c n (singleBlock c n a) = a := Function.update_self _ _ _

lemma eval_singleBlock_ne {j n : ℕ} (h : j ≠ n) (a : A n) :
    evalBlock c j (singleBlock c n a) = 0 :=
  Function.update_of_ne h _ _

lemma eventual_ext {x y : Eventual c} (h : aug c x = aug c y)
    (hj : ∀ j, evalBlock c j x = evalBlock c j y) : x = y :=
  Subtype.ext (Prod.ext h (funext hj))

def blockIdem (n : ℕ) : Eventual c := singleBlock c n 1

lemma blockIdem_mul (n : ℕ) (r : Eventual c) :
    blockIdem c n * r = singleBlock c n (evalBlock c n r) := by
  refine eventual_ext c (by simp [blockIdem]) (fun j => ?_)
  by_cases h : j = n
  · subst j
    simp [blockIdem]
  · simp [blockIdem, eval_singleBlock_ne c h]

lemma mul_blockIdem (n : ℕ) (r : Eventual c) :
    r * blockIdem c n = singleBlock c n (evalBlock c n r) := by
  refine eventual_ext c (by simp [blockIdem]) (fun j => ?_)
  by_cases h : j = n
  · subst j
    simp [blockIdem]
  · simp [blockIdem, eval_singleBlock_ne c h]

lemma blockIdem_central (n : ℕ) (r : Eventual c) :
    blockIdem c n * r = r * blockIdem c n := by
  rw [blockIdem_mul, mul_blockIdem]

lemma blockIdem_idempotent (n : ℕ) : blockIdem c n * blockIdem c n = blockIdem c n := by
  rw [blockIdem_mul]
  simp [blockIdem]

lemma blockIdem_orthogonal {n m : ℕ} (h : n ≠ m) :
    blockIdem c n * blockIdem c m = 0 := by
  rw [blockIdem_mul, blockIdem, eval_singleBlock_ne c h]
  exact eventual_ext c (by simp) (fun j => by
    by_cases hj : j = n
    · subst j
      simp
    · simp [eval_singleBlock_ne c hj])

lemma finite_blockIdem_fixed [∀ n, Finite (A n)] (n : ℕ) :
    Finite {r : Eventual c // blockIdem c n * r = r} := by
  apply Finite.of_injective (fun r => evalBlock c n r.val)
  intro a b hab
  change evalBlock c n a.val = evalBlock c n b.val at hab
  apply Subtype.ext
  rw [← a.property, ← b.property, blockIdem_mul, blockIdem_mul, hab]

lemma decompose_aug_zero (r : Eventual c) (h : aug c r = 0) :
    ∃ s : Finset ℕ, ∑ n ∈ s, blockIdem c n * r = r := by
  obtain ⟨N, hN⟩ := r.property
  refine ⟨Finset.range N, eventual_ext c ?_ (fun j => ?_)⟩
  · simp [h, blockIdem]
  · simp only [map_sum, blockIdem_mul]
    by_cases hj : j ∈ Finset.range N
    · rw [Finset.sum_eq_single_of_mem j hj]
      · simp
      · intro b _ hb
        rw [eval_singleBlock_ne c (Ne.symm hb)]
    · rw [Finset.sum_eq_zero]
      · symm
        refine (hN j (by simpa [Finset.mem_range] using hj)).trans ?_
        have hz : r.val.1 = 0 := h
        rw [hz, map_zero]
      · intro b hb
        exact eval_singleBlock_ne c (show j ≠ b from fun h => hj (h ▸ hb)) _

end Eventual

end Mo7279



namespace Mo7279

def K := ULift.{u} (ZMod 2)

instance : Field K.{u} := inferInstanceAs (Field (ULift.{u} (ZMod 2)))

instance : Finite K.{u} := inferInstanceAs (Finite (ULift.{u} (ZMod 2)))

abbrev Diag (n : ℕ) := Fin (n + 1) → K.{u}

abbrev Arrow (n : ℕ) := Fin n → K.{u}

def leftAction (n : ℕ) : Diag.{u} n →+* Arrow.{u} n where
  toFun d i := d i.castSucc
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def rightAction (n : ℕ) : (Diag.{u} n)ᵐᵒᵖ →+* Arrow.{u} n where
  toFun d i := d.unop i.succ
  map_one' := rfl
  map_zero' := rfl
  map_mul' a b := funext fun i => mul_comm (b.unop i.succ) (a.unop i.succ)
  map_add' _ _ := rfl

instance (n : ℕ) : Module (Diag.{u} n) (Arrow.{u} n) :=
  Module.compHom _ (leftAction n)

instance (n : ℕ) : Module (Diag.{u} n)ᵐᵒᵖ (Arrow.{u} n) :=
  Module.compHom _ (rightAction n)

instance (n : ℕ) : SMulCommClass (Diag.{u} n) (Diag.{u} n)ᵐᵒᵖ (Arrow.{u} n) where
  smul_comm r s x := funext fun i => by
    change r i.castSucc * (s.unop i.succ * x i) = s.unop i.succ * (r i.castSucc * x i)
    exact mul_left_comm _ _ _

abbrev Block (n : ℕ) := TrivSqZeroExt (Diag.{u} n) (Arrow.{u} n)

instance (n : ℕ) : Finite (Block.{u} n) :=
  inferInstanceAs (Finite (Diag.{u} n × Arrow.{u} n))

def const (n : ℕ) : K.{u} →+* Block.{u} n :=
  (TrivSqZeroExt.inlHom _ _).comp {
    toFun := fun a _ => a
    map_one' := rfl
    map_zero' := rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

@[simp] lemma const_fst (n : ℕ) (a : K.{u}) (j : Fin (n + 1)) :
    (const n a).fst j = a := rfl

@[simp] lemma const_snd (n : ℕ) (a : K.{u}) (j : Fin n) :
    (const n a).snd j = 0 := rfl

def vertex (n : ℕ) (i : Fin (n+1)) : Block.{u} n →+* K.{u} where
  toFun a := a.fst i
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma mulArrow {n : ℕ} (r s : Block.{u} n) (i : Fin n) :
    (r * s).snd i = r.fst i.castSucc * s.snd i + s.fst i.succ * r.snd i := rfl


def edgeEnd {n : ℕ} (i : Fin n) (r : Block.{u} n) : Module.End K.{u} (K.{u} × K.{u}) where
  toFun x := (r.fst i.castSucc * x.1 + r.snd i * x.2, r.fst i.succ * x.2)
  map_add' x y := by
    apply Prod.ext
    · change _ * (x.1 + y.1) + _ * (x.2 + y.2) = _
      simp only [Prod.fst_add]
      ring
    · change _ * (x.2 + y.2) = _
      simp only [Prod.snd_add]
      ring
  map_smul' c x := by
    apply Prod.ext
    · change _ * (c * x.1) + _ * (c * x.2) = c * (_ * x.1 + _ * x.2)
      ring
    · change _ * (c * x.2) = c * (_ * x.2)
      ring

def edgeRepr {n : ℕ} (i : Fin n) : Block.{u} n →+* Module.End K.{u} (K.{u} × K.{u}) where
  toFun := edgeEnd i
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change 1 * x.1 + 0 * x.2 = x.1
      simp
    · change 1 * x.2 = x.2
      simp
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change 0 * x.1 + 0 * x.2 = 0
      simp
    · change 0 * x.2 = 0
      simp
  map_add' r s := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change (r.fst i.castSucc + s.fst i.castSucc) * x.1 +
        (r.snd i + s.snd i) * x.2 = _
      change _ = (r.fst i.castSucc * x.1 + r.snd i * x.2) +
        (s.fst i.castSucc * x.1 + s.snd i * x.2)
      ring
    · change (r.fst i.succ + s.fst i.succ) * x.2 = r.fst i.succ * x.2 + s.fst i.succ * x.2
      ring
  map_mul' r s := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change (r.fst i.castSucc * s.fst i.castSucc) * x.1 +
        (r * s).snd i * x.2 = r.fst i.castSucc * (s.fst i.castSucc * x.1 + s.snd i * x.2) +
        r.snd i * (s.fst i.succ * x.2)
      rw [mulArrow]
      ring
    · change (r.fst i.succ * s.fst i.succ) * x.2 = r.fst i.succ * (s.fst i.succ * x.2)
      rw [mul_assoc]

end Mo7279



namespace Mo7279

variable {R : Type u} [Ring R]
variable {X : Type u} [AddCommGroup X] [Module R X]

def fixed (e : R) (he : ∀ r, e * r = r * e) : Submodule R X where
  carrier := {x | e • x = x}
  zero_mem' := smul_zero e
  add_mem' := by
    intro x y hx hy
    change e • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' := by
    intro r x hx
    change e • (r • x) = r • x
    rw [← mul_smul, he r, mul_smul, hx]

def fixedProj (e : R) (he : ∀ r, e * r = r * e) (hidem : e * e = e) :
    X →ₗ[R] fixed (X := X) e he where
  toFun x := ⟨e • x, by change e • (e • x) = e • x; rw [← mul_smul, hidem]⟩
  map_add' x y := Subtype.ext (smul_add e x y)
  map_smul' r x := Subtype.ext (by
    change e • (r • x) = r • (e • x)
    rw [← mul_smul, he r, mul_smul])

lemma directSumExtends (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, Module.Injective R (M i)) (I : Ideal R) (g : I →ₗ[R] DirectSum ℕ M)
    (s : Finset ℕ) (hs : ∀ x i, i ∉ s → g x i = 0) :
    ∃ h : R →ₗ[R] DirectSum ℕ M, ∀ x : I, h x = g x := by
  classical
  have extn i := (Module.Baer.of_injective (hM i)) I ((DirectSum.component R ℕ M i).comp g)
  choose f hf using extn
  let h : R →ₗ[R] DirectSum ℕ M := ∑ i ∈ s, (DirectSum.lof R ℕ M i).comp (f i)
  use h
  intro x
  ext i
  change (DirectSum.component R ℕ M i) (h x) = g x i
  simp only [h, LinearMap.sum_apply, map_sum, LinearMap.comp_apply]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi]
    · rw [DirectSum.component.lof_self, DirectSum.apply_eq_component R]
      exact hf i x.val x.property
    · intro j _ hji
      change DFinsupp.single j (f j x.val) i = 0
      exact DFinsupp.single_eq_of_ne hji.symm
  · rw [hs x i hi]
    apply Finset.sum_eq_zero
    intro j hj
    change DFinsupp.single j (f j x.val) i = 0
    exact DFinsupp.single_eq_of_ne (show i ≠ j from fun h => hi (h ▸ hj))

lemma finiteFixedSumInjective (e : R) (he : ∀ r, e * r = r * e) (hidem : e * e = e)
    (hFinite : Finite {r : R // e * r = r})
    (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, Module.Injective R (M i)) :
    Module.Injective R (fixed (X := DirectSum ℕ M) e he) := by
  classical
  apply Module.Baer.injective
  intro I g
  let C := {x : I // e * x.val = x.val}
  letI := hFinite
  haveI : Finite C := Finite.of_injective
    (fun x : C => (⟨x.val.val, x.property⟩ : {r : R // e * r = r}))
    (by
      intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : {r : R // e * r = r} => z.val) h)))
  letI := Fintype.ofFinite C
  let g' : I →ₗ[R] DirectSum ℕ M := (fixed e he).subtype.comp g
  let s := Finset.univ.biUnion (fun x : C => (g' x.val).support)
  have hSupport (x : I) (i : ℕ) (hi : i ∉ s) : g' x i = 0 := by
    let y : C := ⟨e • x, by change e * (e * x.val) = e * x.val; rw [← mul_assoc, hidem]⟩
    have hy : g' y.val = g' x := by
      change g' (e • x) = g' x
      rw [map_smul]
      exact (g x).property
    rw [← hy]
    apply DFinsupp.notMem_support_iff.mp
    intro h
    exact hi (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, h⟩)
  obtain ⟨f, hf⟩ := directSumExtends M hM I g' s hSupport
  refine ⟨(fixedProj e he hidem).comp f, fun r hr => Subtype.ext ?_⟩
  change e • f r = (g ⟨r, hr⟩).val
  rw [hf ⟨r, hr⟩]
  exact (g ⟨r, hr⟩).property

section Augmented

variable {K : Type u} [Field K]

lemma annihilatedInjective (aug : R →+* K) (hSurj : Function.Surjective aug)
    (e : ℕ → R) (hDecomp : ∀ r, aug r = 0 → ∃ s : Finset ℕ, ∑ n ∈ s, e n * r = r)
    (hX : ∀ n (x : X), e n • x = 0) : Module.Injective R X := by
  classical
  apply Module.Baer.injective
  intro I g
  have hZero (x : I) (hx : aug x.val = 0) : g x = 0 := by
    obtain ⟨s, hs⟩ := hDecomp x.val hx
    have heq : ∑ n ∈ s, e n • x = x := Subtype.ext (by
      change I.subtype (∑ n ∈ s, e n • x) = x.val
      rw [map_sum]
      exact hs)
    rw [← heq, map_sum]
    simp [hX]
  by_cases h : ∃ x : I, aug x.val = 1
  · obtain ⟨x, hx⟩ := h
    refine ⟨LinearMap.toSpanSingleton R X (g x), fun r hr => ?_⟩
    have hz : g ((⟨r, hr⟩ : I) - r • x) = 0 :=
      hZero _ (by change aug (r - r * x.val) = 0; simp [hx])
    rw [map_sub, map_smul, sub_eq_zero] at hz
    exact hz.symm
  · refine ⟨0, fun r hr => (hZero ⟨r, hr⟩ ?_).symm⟩
    by_contra hr0
    obtain ⟨a, ha⟩ := hSurj (aug r)⁻¹
    exact h ⟨a • (⟨r, hr⟩ : I), by change aug (a * r) = 1; simp [ha, hr0]⟩

def annihilated (e : ℕ → R) (hc : ∀ n r, e n * r = r * e n) : Submodule R X where
  carrier := {x | ∀ n, e n • x = 0}
  zero_mem' n := smul_zero _
  add_mem' := by
    intro x y hx hy n
    change e n • (x + y) = 0
    simp [smul_add, hx n, hy n]
  smul_mem' := by
    intro r x hx n
    change e n • (r • x) = 0
    rw [← mul_smul, hc n r, mul_smul, hx n, smul_zero]

lemma productInjective {Y : Type u} [AddCommGroup Y] [Module R Y]
    (hX : Module.Injective R X) (hY : Module.Injective R Y) : Module.Injective R (X × Y) := by
  apply Module.Baer.injective
  intro I g
  obtain ⟨a, ha⟩ := Module.Baer.of_injective hX I ((LinearMap.fst R X Y).comp g)
  obtain ⟨b, hb⟩ := Module.Baer.of_injective hY I ((LinearMap.snd R X Y).comp g)
  exact ⟨a.prod b, fun x hx => Prod.ext (ha x hx) (hb x hx)⟩

lemma sumOneStep (aug : R →+* K) (hSurj : Function.Surjective aug)
    (e : ℕ → R) (hDecomp : ∀ r, aug r = 0 → ∃ s : Finset ℕ, ∑ n ∈ s, e n * r = r)
    (hc : ∀ n r, e n * r = r * e n)
    (hi : ∀ n, e n * e n = e n)
    (ho : ∀ n m, n ≠ m → e n * e m = 0)
    (hf : ∀ n, Finite {r : R // e n * r = r})
    (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, Module.Injective R (M i)) :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
      ∃ f : DirectSum ℕ M →ₗ[R] P, Function.Injective f ∧ Module.Injective R P ∧
        Module.Injective R (P ⧸ LinearMap.range f) := by
  let S := DirectSum ℕ M
  let T := annihilated (X := S) e hc
  let C (n : ℕ) := fixed (X := S) (e n) (hc n)
  have hT : Module.Injective R T := annihilatedInjective aug hSurj e hDecomp
    (fun n x => Subtype.ext (x.property n))
  obtain ⟨p, hp⟩ := hT.out T.subtype T.subtype_injective (LinearMap.id : T →ₗ[R] T)
  let f : S →ₗ[R] (T × (∀ n, C n)) :=
    p.prod (LinearMap.pi (fun n => fixedProj (e n) (hc n) (hi n)))
  have hInj : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : f x = 0 := LinearMap.mem_ker.mp hx
    have hZero n : e n • x = 0 :=
      congrArg (fun a : T × (∀ n, C n) => (a.2 n).val) hx'
    let t : T := ⟨x, hZero⟩
    have ht := hp t
    rw [show p (T.subtype t) = 0 from congrArg Prod.fst hx'] at ht
    exact congrArg Subtype.val ht.symm
  letI : ∀ n, Module.Injective R (C n) :=
    fun n => finiteFixedSumInjective (e n) (hc n) (hi n) (hf n) M hM
  refine ⟨_, _, _, f, hInj, productInjective hT (Module.Injective.pi R (fun n => C n)), ?_⟩
  apply annihilatedInjective aug hSurj e hDecomp
  intro n y
  obtain ⟨a, rfl⟩ := (LinearMap.range f).mkQ_surjective y
  rw [← map_smul]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ]
  refine ⟨(a.2 n).val, Prod.ext ?_ ?_⟩
  · change p (a.2 n).val = e n • a.1
    rw [← (a.2 n).property, map_smul]
    apply Subtype.ext
    change e n • (p (a.2 n).val).val = e n • a.1.val
    rw [(p (a.2 n).val).property n, a.1.property n]
  · funext m
    apply Subtype.ext
    change e m • (a.2 n).val = e n • (a.2 m).val
    by_cases h : m = n
    · subst m
      rfl
    · calc
        e m • (a.2 n).val = 0 := by
          rw [← (a.2 n).property, ← mul_smul, ho m n h, zero_smul]
        _ = e n • (a.2 m).val := by
          rw [← (a.2 m).property, ← mul_smul, ho n m (Ne.symm h), zero_smul]

end Augmented

end Mo7279

namespace Mo7279


abbrev WitnessRing := Eventual (fun n => const.{u} n)

def Simple (n : ℕ) (_ : Fin (n + 1)) := K.{u}

def Edge (n : ℕ) (_ : Fin n) := K.{u} × K.{u}

instance (n : ℕ) (i : Fin (n + 1)) : AddCommGroup (Simple.{u} n i) :=
  inferInstanceAs (AddCommGroup K.{u})

instance (n : ℕ) (i : Fin n) : AddCommGroup (Edge.{u} n i) :=
  inferInstanceAs (AddCommGroup (K.{u} × K.{u}))

instance (n : ℕ) (i : Fin (n + 1)) : Module WitnessRing.{u} (Simple.{u} n i) :=
  Module.compHom K.{u} ((vertex n i).comp (evalBlock const n))

instance (n : ℕ) (i : Fin n) : Module WitnessRing.{u} (Edge.{u} n i) :=
  Module.compHom (K.{u} × K.{u}) ((edgeRepr i).comp (evalBlock const n))

def simpleVal {n : ℕ} {i : Fin (n + 1)} (x : Simple.{u} n i) : K.{u} := x

def simpleMk (n : ℕ) (i : Fin (n + 1)) (a : K.{u}) : Simple.{u} n i := a

def edgeVal {n : ℕ} {i : Fin n} (x : Edge.{u} n i) : K.{u} × K.{u} := x

def edgeMk (n : ℕ) (i : Fin n) (a : K.{u} × K.{u}) : Edge.{u} n i := a

lemma simpleVal_injective {n : ℕ} {i : Fin (n + 1)} :
    Function.Injective (@simpleVal.{u} n i) :=
  fun _ _ h => congrArg (simpleMk n i) h

lemma edgeVal_injective {n : ℕ} {i : Fin n} :
    Function.Injective (@edgeVal.{u} n i) :=
  fun _ _ h => congrArg (edgeMk n i) h

@[simp] lemma simpleVal_mk {n : ℕ} {i : Fin (n+1)} (a : K.{u}) :
    simpleVal (simpleMk n i a) = a := rfl

@[simp] lemma simpleVal_zero {n : ℕ} {i : Fin (n+1)} :
    simpleVal (0 : Simple.{u} n i) = 0 := rfl

@[simp] lemma edgeVal_mk {n : ℕ} {i : Fin n} (a : K.{u} × K.{u}) :
    edgeVal (edgeMk n i a) = a := rfl

@[simp] lemma simpleVal_add {n : ℕ} {i : Fin (n+1)} (x y : Simple.{u} n i) :
    simpleVal (x+y) = simpleVal x + simpleVal y := rfl

@[simp] lemma edgeVal_add {n : ℕ} {i : Fin n} (x y : Edge.{u} n i) :
    edgeVal (x+y) = edgeVal x + edgeVal y := rfl

@[simp] lemma simpleVal_smul {n : ℕ} {i : Fin (n+1)} (r : WitnessRing.{u}) (x : Simple.{u} n i) :
    simpleVal (r • x) = (evalBlock const n r).fst i * simpleVal x := rfl

@[simp] lemma edgeVal_smul {n : ℕ} {i : Fin n} (r : WitnessRing.{u}) (x : Edge.{u} n i) :
    edgeVal (r • x) = ((evalBlock const n r).fst i.castSucc * (edgeVal x).1 +
      (evalBlock const n r).snd i * (edgeVal x).2, (evalBlock const n r).fst i.succ * (edgeVal x).2) :=
  rfl

def diagonalUnit (n : ℕ) (i : Fin (n+1)) : WitnessRing.{u} :=
  singleBlock const n (TrivSqZeroExt.inl (Function.update (0 : Diag.{u} n) i 1))

def arrowUnit (n : ℕ) (i : Fin n) : WitnessRing.{u} :=
  singleBlock const n (TrivSqZeroExt.inr (Function.update (0 : Arrow.{u} n) i 1))

def simpleInclusion (n : ℕ) (i : Fin n) :
    Simple.{u} n i.castSucc →ₗ[WitnessRing.{u}] Edge.{u} n i where
  toFun x := edgeMk n i (simpleVal x, 0)
  map_add' x y := edgeVal_injective (by simp)
  map_smul' r x := edgeVal_injective (by simp)

def simpleQuotient (n : ℕ) (i : Fin n) :
    Edge.{u} n i →ₗ[WitnessRing.{u}] Simple.{u} n i.succ where
  toFun x := simpleMk n i.succ (edgeVal x).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma simpleInclusion_injective (n : ℕ) (i : Fin n) :
    Function.Injective (simpleInclusion.{u} n i) := by
  intro x y h
  apply simpleVal_injective
  exact congrArg (fun v => (edgeVal v).1) h

lemma simpleQuotient_surjective (n : ℕ) (i : Fin n) :
    Function.Surjective (simpleQuotient.{u} n i) :=
  fun x => ⟨edgeMk n i (0, simpleVal x), rfl⟩

lemma simpleEdge_exact (n : ℕ) (i : Fin n) :
    Function.Exact (simpleInclusion.{u} n i) (simpleQuotient.{u} n i) := by
  intro x
  constructor
  · intro hx
    refine ⟨simpleMk n i.castSucc (edgeVal x).1, edgeVal_injective (Prod.ext rfl ?_)⟩
    exact (congrArg simpleVal hx).symm
  · rintro ⟨a, rfl⟩
    rfl

lemma simple_not_injective (n : ℕ) (i : Fin n) :
    ¬ Module.Injective WitnessRing.{u} (Simple.{u} n i.castSucc) := by
  intro h
  obtain ⟨g, hg⟩ := h.out (simpleInclusion n i) (simpleInclusion_injective n i)
    (LinearMap.id : Simple.{u} n i.castSucc →ₗ[WitnessRing.{u}] _)
  let a := arrowUnit.{u} n i
  let x := simpleMk n i.castSucc (1 : K.{u})
  let v := edgeMk n i (0, 1)
  have hav : a • v = simpleInclusion n i x := by
    apply edgeVal_injective
    simp [a, v, x, simpleInclusion, arrowUnit]
  have hzero : a • g v = 0 := by
    apply simpleVal_injective
    simp [a, arrowUnit]
  have heq : x = 0 := calc
    _ = g (simpleInclusion n i x) := (hg x).symm
    _ = g (a • v) := congrArg g hav.symm
    _ = a • g v := g.map_smul a v
    _ = 0 := hzero
  exact one_ne_zero (congrArg simpleVal heq : (1 : K.{u}) = 0)

instance : Module K.{u} WitnessRing.{u} := Module.compHom WitnessRing.{u} (scalar const)

lemma witness_smul (c : K.{u}) (r : WitnessRing.{u}) :
    c • r = scalar const c * r := rfl

instance : IsScalarTower K.{u} WitnessRing.{u} WitnessRing.{u} where
  smul_assoc c r s := by
    change (scalar const c * r) * s = scalar const c * (r * s)
    exact mul_assoc _ _ _

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1200000 in
lemma extendViaField {V : Type u} [AddCommGroup V] [Module WitnessRing.{u} V]
    (L : V →+ K.{u}) (hL : ∀ (c : K.{u}) (v : V),
      L ((scalar const c : WitnessRing.{u}) • v) = c * L v)
    (I : Ideal WitnessRing.{u}) (g : I →ₗ[WitnessRing.{u}] V) :
    ∃ F : WitnessRing.{u} →ₗ[K.{u}] K.{u}, ∀ x : I, F x.val = L (g x) := by
  let J : Submodule K.{u} WitnessRing.{u} := I.restrictScalars K.{u}
  let L' : J →ₗ[K.{u}] K.{u} :=
    { toFun := fun x => L (g ⟨x.val, x.property⟩)
      map_add' := by
        intro x y
        change L (g ((⟨x.val, x.property⟩ : I) + ⟨y.val, y.property⟩)) = _
        rw [map_add, map_add]
      map_smul' := by
        intro c x
        change L (g ((scalar const c : WitnessRing.{u}) • (⟨x.val, x.property⟩ : I))) = c * L (g ⟨x.val, x.property⟩)
        rw [map_smul, hL] }
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (K := K.{u}) (p := J) L'
  exact ⟨F, fun x => congrArg (fun f : J →ₗ[K.{u}] K.{u} => f ⟨x.val, x.property⟩) hF⟩

lemma map_scalar_mul (F : WitnessRing.{u} →ₗ[K.{u}] K.{u}) (c : K.{u})
    (r : WitnessRing.{u}) : F (scalar const c * r) = c * F r := by
  exact F.map_smul c r

lemma extend_mul {V : Type u} [AddCommGroup V] [Module WitnessRing.{u} V]
    {I : Ideal WitnessRing.{u}} {g : I →ₗ[WitnessRing.{u}] V} {L : V →+ K.{u}}
    {F : WitnessRing.{u} →ₗ[K.{u}] K.{u}} (hF : ∀ x : I, F x.val = L (g x))
    (p : WitnessRing.{u}) (x : I) : F (p * x.val) = L (p • g x) :=
  (hF (p • x)).trans (congrArg L (g.map_smul p x))

lemma diagonal_edge_mul (n : ℕ) (i : Fin n) (r : WitnessRing.{u}) :
    diagonalUnit n i.castSucc * r =
      scalar const ((evalBlock const n r).fst i.castSucc) * diagonalUnit n i.castSucc +
      scalar const ((evalBlock const n r).snd i) * arrowUnit n i := by
  apply eventual_ext (fun n => const n)
  · simp [diagonalUnit, arrowUnit]
  · intro j
    by_cases hj : j = n
    · subst j
      simp only [diagonalUnit, arrowUnit, map_mul, map_add, eval_singleBlock_same]
      apply TrivSqZeroExt.ext <;> funext k
      · change Function.update (0 : Diag.{u} n) i.castSucc 1 k * (evalBlock const n r).fst k =
          (evalBlock const n r).fst i.castSucc * Function.update (0 : Diag.{u} n) i.castSucc 1 k + 0
        by_cases hk : k = i.castSucc
        · subst k
          simp
        · simp [Function.update_of_ne hk]
      · change Function.update (0 : Diag.{u} n) i.castSucc 1 k.castSucc * (evalBlock const n r).snd k +
          (evalBlock const n r).fst k.succ * 0 =
          ((evalBlock const n r).fst i.castSucc * 0 + 0) +
          ((evalBlock const n r).snd i * Function.update (0 : Arrow.{u} n) i 1 k + 0)
        by_cases hk : k = i
        · subst k
          simp
        · simp [Function.update_of_ne hk, Function.update_of_ne ((Fin.castSucc_injective n).ne hk)]
    · simp [diagonalUnit, arrowUnit, eval_singleBlock_ne const hj]

lemma arrow_right_mul (n : ℕ) (i : Fin n) (r : WitnessRing.{u}) :
    arrowUnit n i * r = scalar const ((evalBlock const n r).fst i.succ) * arrowUnit n i := by
  apply eventual_ext (fun n => const n)
  · simp [arrowUnit]
  · intro j
    by_cases hj : j = n
    · subst j
      simp only [arrowUnit, map_mul, eval_singleBlock_same]
      apply TrivSqZeroExt.ext <;> funext k
      · change 0 * (evalBlock const n r).fst k = (evalBlock const n r).fst i.succ * 0
        simp
      · change 0 * (evalBlock const n r).snd k +
          (evalBlock const n r).fst k.succ * Function.update (0 : Arrow.{u} n) i 1 k =
          (evalBlock const n r).fst i.succ * Function.update (0 : Arrow.{u} n) i 1 k + 0
        by_cases hk : k = i
        · subst k
          simp
        · simp [Function.update_of_ne hk]
    · simp [arrowUnit, eval_singleBlock_ne const hj]

lemma diagonal_last_mul (n : ℕ) (r : WitnessRing.{u}) :
    diagonalUnit n (Fin.last n) * r =
      scalar const ((evalBlock const n r).fst (Fin.last n)) * diagonalUnit n (Fin.last n) := by
  apply eventual_ext (fun n => const n)
  · simp [diagonalUnit]
  · intro j
    by_cases hj : j = n
    · subst j
      simp only [diagonalUnit, map_mul, eval_singleBlock_same]
      apply TrivSqZeroExt.ext <;> funext k
      · change Function.update (0 : Diag.{u} n) (Fin.last n) 1 k * (evalBlock const n r).fst k =
          (evalBlock const n r).fst (Fin.last n) * Function.update (0 : Diag.{u} n) (Fin.last n) 1 k
        by_cases hk : k = Fin.last n
        · subst k
          simp
        · simp [Function.update_of_ne hk]
      · change Function.update (0 : Diag.{u} n) (Fin.last n) 1 k.castSucc * (evalBlock const n r).snd k +
          (evalBlock const n r).fst k.succ * 0 = (evalBlock const n r).fst (Fin.last n) * 0 + 0
        simp
    · simp [diagonalUnit, eval_singleBlock_ne const hj]

lemma edge_injective (n : ℕ) (i : Fin n) :
    Module.Injective WitnessRing.{u} (Edge.{u} n i) := by
  apply Module.Baer.injective
  intro I g
  let L : Edge.{u} n i →+ K.{u} :=
    { toFun := fun x => (edgeVal x).1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨F, hF⟩ := extendViaField L (fun c x => by
    change c * (edgeVal x).1 + 0 * (edgeVal x).2 = c * (edgeVal x).1
    simp) I g
  let p := diagonalUnit.{u} n i.castSucc
  let a := arrowUnit.{u} n i
  let G : WitnessRing.{u} →ₗ[WitnessRing.{u}] Edge.{u} n i :=
    { toFun := fun r => edgeMk n i (F (p * r), F (a * r))
      map_add' := fun x y => edgeVal_injective (by simp [mul_add, map_add])
      map_smul' := by
        intro r x
        apply edgeVal_injective
        apply Prod.ext
        · change F (p * (r * x)) =
            (evalBlock const n r).fst i.castSucc * F (p * x) +
            (evalBlock const n r).snd i * F (a * x)
          rw [← mul_assoc, diagonal_edge_mul, add_mul]
          simp [p, a, mul_assoc, map_scalar_mul]
        · change F (a * (r * x)) = (evalBlock const n r).fst i.succ * F (a * x)
          rw [← mul_assoc, arrow_right_mul]
          simp [a, mul_assoc, map_scalar_mul] }
  refine ⟨G, fun r hr => edgeVal_injective (Prod.ext ?_ ?_)⟩
  · change F (p * r) = (edgeVal (g ⟨r, hr⟩)).1
    refine (extend_mul hF p ⟨r, hr⟩).trans ?_
    change (edgeVal (p • g ⟨r, hr⟩)).1 = (edgeVal (g ⟨r, hr⟩)).1
    simp [p, diagonalUnit]
  · change F (a * r) = (edgeVal (g ⟨r, hr⟩)).2
    refine (extend_mul hF a ⟨r, hr⟩).trans ?_
    change (edgeVal (a • g ⟨r, hr⟩)).1 = (edgeVal (g ⟨r, hr⟩)).2
    simp [a, arrowUnit]

lemma simple_last_injective (n : ℕ) :
    Module.Injective WitnessRing.{u} (Simple.{u} n (Fin.last n)) := by
  apply Module.Baer.injective
  intro I g
  let L : Simple.{u} n (Fin.last n) →+ K.{u} :=
    { toFun := simpleVal, map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨F, hF⟩ := extendViaField L (fun _ _ => rfl) I g
  let p := diagonalUnit.{u} n (Fin.last n)
  let G : WitnessRing.{u} →ₗ[WitnessRing.{u}] Simple.{u} n (Fin.last n) :=
    { toFun := fun r => simpleMk n (Fin.last n) (F (p * r))
      map_add' := fun x y => simpleVal_injective (by simp [mul_add, map_add])
      map_smul' := by
        intro r x
        apply simpleVal_injective
        change F (p * (r * x)) = (evalBlock const n r).fst (Fin.last n) * F (p * x)
        rw [← mul_assoc, diagonal_last_mul]
        simp [p, mul_assoc, map_scalar_mul] }
  refine ⟨G, fun r hr => simpleVal_injective ?_⟩
  change F (p * r) = simpleVal (g ⟨r, hr⟩)
  refine (extend_mul hF p ⟨r, hr⟩).trans ?_
  change simpleVal (p • g ⟨r, hr⟩) = simpleVal (g ⟨r, hr⟩)
  simp [p, diagonalUnit]

end Mo7279

namespace Mo7279


open CategoryTheory OMA.S_mo_7279

lemma simpleEdge_shortExact (n : ℕ) (i : Fin n) :
    (ModuleCat.shortComplexOfCompEqZero (simpleInclusion.{u} n i) (simpleQuotient.{u} n i)
      (simpleEdge_exact n i).linearMap_comp_eq_zero).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (simpleEdge_exact n i)
    (simpleInclusion_injective n i) (simpleQuotient_surjective n i)

lemma simpleBounds (d n : ℕ) (i : Fin (n + 1)) (hi : n - i.val = d) :
    HasInjectiveDimensionLE (ModuleCat.of WitnessRing.{u} (Simple.{u} n i)) d ∧
    ∀ m, m < d → ¬ HasInjectiveDimensionLE (ModuleCat.of WitnessRing.{u} (Simple.{u} n i)) m := by
  induction d generalizing i with
  | zero =>
    have hLast : i = Fin.last n := Fin.ext (by
      change i.val = n
      have := i.isLt
      omega)
    subst i
    exact ⟨injective_iff_hasInjectiveDimensionLT_one.mp
      ((Module.injective_iff_injective_object _ _).mp (simple_last_injective n)),
      fun m hm => (Nat.not_lt_zero m hm).elim⟩
  | succ d ih =>
    have hNotLast : i ≠ Fin.last n := by
      intro heq
      subst i
      simpa using hi
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hNotLast
    have hNext : n - j.succ.val = d := by
      change n - (j.val + 1) = d
      change n - j.val = d + 1 at hi
      omega
    obtain ⟨hUpper, hLower⟩ := ih j.succ hNext
    have hExact := simpleEdge_shortExact.{u} n j
    have hI := (Module.injective_iff_injective_object _ _).mp (edge_injective.{u} n j)
    refine ⟨(hExact.hasInjectiveDimensionLT_X₃_iff d hI).mp hUpper, ?_⟩
    intro m hm hSmall
    cases m with
    | zero =>
      exact simple_not_injective n j
        ((Module.injective_iff_injective_object _ _).mpr (injective_iff_hasInjectiveDimensionLT_one.mpr hSmall))
    | succ m =>
      exact hLower m (by omega) ((hExact.hasInjectiveDimensionLT_X₃_iff m hI).mpr hSmall)

lemma witness_sums_injective (M : ℕ → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module WitnessRing.{u} (M i)]
    (hM : ∀ i, Module.Injective WitnessRing.{u} (M i)) :
    ∃ n, InjDimLE WitnessRing.{u} n (DirectSum ℕ M) := by
  refine ⟨1, ?_⟩
  exact sumOneStep (aug const) (fun a => ⟨scalar const a, rfl⟩) (blockIdem const)
    (decompose_aug_zero const) (blockIdem_central const) (blockIdem_idempotent const)
    (fun _ _ hne => blockIdem_orthogonal const hne) (finite_blockIdem_fixed const) M hM

lemma witness_finite_sums_false
    (h : ∀ (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module WitnessRing.{u} (M i)],
      (∀ i, ∃ n, InjDimLE WitnessRing.{u} n (M i)) →
        ∃ n, InjDimLE WitnessRing.{u} n (DirectSum ℕ M)) : False := by
  let M (i : ℕ) := Simple.{u} (i + 1) 0
  apply sumNoFiniteBound (R := WitnessRing.{u}) M
  · intro i hb
    exact (simpleBounds.{u} (i + 1) (i + 1) 0 (by simp)).2 i (Nat.lt_succ_self i)
      ((injDimLE_iff _ _).mp hb)
  · apply h M
    intro i
    exact ⟨i + 1, (injDimLE_iff _ _).mpr
      ((simpleBounds.{u} (i + 1) (i + 1) 0 (by simp)).1)⟩

end Mo7279

open Mo7279 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7279.main) := by
  intro h
  exact witness_finite_sums_false ((h WitnessRing).mp witness_sums_injective)
