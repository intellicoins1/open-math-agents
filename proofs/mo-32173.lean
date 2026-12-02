import OMAStatements.S_mo_32173
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement

open CategoryTheory CategoryTheory.Limits

namespace OMA32173

abbrev FiniteModule : ObjectProperty (ModuleCat.{0} ℤ) := fun M => Finite M

instance : FiniteModule.IsClosedUnderSubobjects where
  prop_of_mono {_ Y} f _ h := by
    have : Finite Y := h
    exact Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance)

instance : FiniteModule.IsClosedUnderQuotients where
  prop_of_epi {X _} f _ h := by
    have : Finite X := h
    exact Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp inferInstance)

instance : FiniteModule.ContainsZero := by
  refine ⟨⟨ModuleCat.of ℤ PUnit, ?_, inferInstance⟩⟩
  exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance

instance : FiniteModule.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    constructor
    rintro X ⟨p⟩
    let M := fun j : J => p.diag.obj ⟨j⟩
    letI (j : J) : Finite (M j) := p.prop_diag_obj ⟨j⟩
    let q := (Cone.postcompose (Discrete.natIsoFunctor (F := p.diag)).symm.hom).obj
      (ModuleCat.productCone M)
    have hq : IsLimit q :=
      (IsLimit.postcomposeHomEquiv (Discrete.natIsoFunctor (F := p.diag)).symm _).symm
        (ModuleCat.productConeIsLimit M)
    have hfinite : Finite q.pt := by
      change Finite (∀ j, M j)
      infer_instance
    let e := p.isLimit.conePointUniqueUpToIso hq
    exact @Finite.of_injective _ _ hfinite e.hom.hom
      ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)

abbrev FiniteModules := FiniteModule.FullSubcategory

abbrev FiniteCode : Type := Σ n : ℕ, AddCommGroup (Fin n)

def fromCode (c : FiniteCode) : FiniteModules :=
  letI := c.2
  ⟨ModuleCat.of ℤ (Fin c.1), inferInstance⟩

abbrev SmallFiniteModules := InducedCategory FiniteModules fromCode

abbrev codeFunctor : SmallFiniteModules ⥤ FiniteModules := inducedFunctor fromCode

instance : codeFunctor.EssSurj where
  mem_essImage M := by
    classical
    letI : Finite M.obj := M.property
    letI := Fintype.ofFinite M.obj
    let e := Fintype.equivFin M.obj
    letI : AddCommGroup (Fin (Fintype.card M.obj)) := e.symm.addCommGroup
    let c : FiniteCode := ⟨Fintype.card M.obj, inferInstance⟩
    exact ⟨c, ⟨FiniteModule.ι.preimageIso (LinearEquiv.toModuleIso
      (AddEquiv.toIntLinearEquiv (e.symm.addEquiv)))⟩⟩

instance : codeFunctor.IsEquivalence where

noncomputable instance : Preadditive SmallFiniteModules :=
  .ofFullyFaithful (fullyFaithfulInducedFunctor fromCode)

instance : codeFunctor.Additive :=
  (fullyFaithfulInducedFunctor fromCode).additive_ofFullyFaithful

noncomputable instance : HasFiniteProducts SmallFiniteModules :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence codeFunctor⟩

noncomputable instance : Abelian SmallFiniteModules :=
  abelianOfEquivalence codeFunctor

def modulus (i : ℕ) := (i + 1).factorial

instance (i : ℕ) : NeZero (modulus i) :=
  ⟨Nat.factorial_ne_zero _⟩

def reduction {i j : ℕ} (h : i ≤ j) :
    ZMod (modulus j) →+* ZMod (modulus i) :=
  ZMod.castHom (Nat.factorial_dvd_factorial (Nat.succ_le_succ h)) _

lemma reduction_kills {i j d : ℕ} (h : i ≤ j) (hd : 0 < d)
    (hdiv : modulus i * d ∣ modulus j)
    (z : ZMod (modulus j)) (hz : d • z = 0) : reduction h z = 0 := by
  have hz' : modulus j ∣ d * z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using hz
  have hval : modulus i ∣ z.val := by
    apply Nat.dvd_of_mul_dvd_mul_left hd
    simpa [Nat.mul_comm (modulus i) d] using hdiv.trans hz'
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hval

def towerObject (i : ℕ) : FiniteModules :=
  ⟨ModuleCat.of ℤ (ZMod (modulus i)), inferInstance⟩

def towerMap {i j : ℕ} (h : i ≤ j) : towerObject j ⟶ towerObject i :=
  FiniteModule.homMk (ModuleCat.ofHom (reduction h).toAddMonoidHom.toIntLinearMap)

def tower : ℕ ⥤ FiniteModulesᵒᵖ where
  obj i := Opposite.op (towerObject i)
  map f := (towerMap (leOfHom f)).op
  map_id i := by
    apply Quiver.Hom.unop_inj
    apply FiniteModule.ι.map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun ZMod.castHom_self x
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply FiniteModule.ι.map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (DFunLike.congr_fun (ZMod.castHom_comp
      (Nat.factorial_dvd_factorial (Nat.succ_le_succ (leOfHom f)))
      (Nat.factorial_dvd_factorial (Nat.succ_le_succ (leOfHom g)))) x).symm

lemma tower_mono {i j : ℕ} (f : i ⟶ j) : Mono (tower.map f) := by
  change Mono (towerMap (leOfHom f)).op
  have he : Epi (FiniteModule.ι.map (towerMap (leOfHom f))) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (ZMod.castHom_surjective (Nat.factorial_dvd_factorial (Nat.succ_le_succ (leOfHom f))))
  have : Epi (towerMap (leOfHom f)) := Functor.epi_of_epi_map FiniteModule.ι he
  infer_instance

lemma tower_cocone_app_zero (s : Cocone tower) (i : ℕ) : s.ι.app i = 0 := by
  apply Quiver.Hom.unop_inj
  apply FiniteModule.ι.map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let M := s.pt.unop.obj
  letI : Finite M := s.pt.unop.property
  let d := Nat.card M
  have hd : 0 < d := Nat.card_pos
  let j := i + modulus i * d
  have hij : i ≤ j := Nat.le_add_right _ _
  have hdiv : modulus i * d ∣ modulus j :=
    Nat.dvd_factorial (Nat.mul_pos (Nat.factorial_pos _) hd) (by
      dsimp [modulus, j]
      omega)
  have hnat := congrArg (fun m => (FiniteModule.ι.map m.unop).hom x)
    (s.w (homOfLE hij))
  change reduction hij ((FiniteModule.ι.map (s.ι.app j).unop).hom x) =
    (FiniteModule.ι.map (s.ι.app i).unop).hom x at hnat
  have hz : d • (FiniteModule.ι.map (s.ι.app j).unop).hom x = 0 := by
    have hdx : d • x = 0 := by
      change Nat.card M • x = 0
      exact card_nsmul_eq_zero'
    rw [← map_nsmul, hdx, map_zero]
  change _ = (0 : ZMod (modulus i))
  exact hnat.symm.trans (reduction_kills hij hd hdiv _ hz)

def zeroObject : FiniteModulesᵒᵖ :=
  Opposite.op ⟨ModuleCat.of ℤ PUnit, inferInstance⟩

lemma zeroObject_isZero : IsZero zeroObject := by
  apply IsZero.op
  apply IsZero.of_full_of_faithful_of_isZero FiniteModule.ι
  change IsZero (ModuleCat.of ℤ PUnit)
  exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance

def zeroCocone : Cocone tower :=
  { pt := zeroObject, ι := 0 }

noncomputable def zeroCoconeIsColimit : IsColimit zeroCocone where
  desc _ := 0
  fac s j := by
    change 0 ≫ 0 = s.ι.app j
    rw [zero_comp, tower_cocone_app_zero]
  uniq s m _ := zeroObject_isZero.eq_of_src m 0

universe u

theorem no_embedding (R : Type u) [Ring R]
    (V : AsSmall.{u} (SmallFiniteModulesᵒᵖ) ⥤ ModuleCat.{u} R)
    [V.Full] [V.Faithful] [PreservesFiniteLimits V]
    [PreservesColimitsOfShape (AsSmall.{u} ℕ) V] : False := by
  let E : FiniteModulesᵒᵖ ≌ AsSmall.{u} (SmallFiniteModulesᵒᵖ) :=
    codeFunctor.asEquivalence.symm.op.trans AsSmall.equiv
  let W := E.functor ⋙ V
  let down : AsSmall.{u} ℕ ⥤ ℕ := AsSmall.down
  have : down.IsEquivalence :=
    inferInstanceAs ((AsSmall.equiv (C := ℕ)).inverse.IsEquivalence)
  let c := zeroCocone.whisker down
  haveI : ∀ (i j : AsSmall.{u} ℕ) (f : i ⟶ j), Mono (((down ⋙ tower) ⋙ W).map f) := by
    intro i j f
    have := tower_mono (down.map f)
    change Mono (W.map (tower.map (down.map f)))
    infer_instance
  have hc₀ : IsColimit c :=
    (Functor.Final.isColimitWhiskerEquiv down zeroCocone).symm zeroCoconeIsColimit
  have hc := isColimitOfPreserves W hc₀
  let one : AsSmall.{u} ℕ := ⟨1⟩
  have hm := hc.mono_ι_app_of_isFiltered one
  change Mono (W.map (0 : tower.obj 1 ⟶ zeroObject)) at hm
  rw [W.map_zero] at hm
  haveI := hm
  have hz := IsZero.of_mono_zero (W.obj (tower.obj 1)) (W.obj zeroObject)
  have hi : 𝟙 (tower.obj 1) = 0 := by
    apply W.map_injective
    rw [W.map_id, W.map_zero]
    exact hz.eq_of_src _ _
  have hh := congrArg (fun (g : tower.obj 1 ⟶ tower.obj 1) =>
    (FiniteModule.ι.map g.unop).hom (1 : ZMod (modulus 1))) hi
  have hn : (1 : ZMod (modulus 1)) = 0 := hh
  exact (by decide : ¬ modulus 1 ∣ 1) ((ZMod.natCast_eq_zero_iff 1 (modulus 1)).mp hn)

end OMA32173

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_32173.main) := by
  intro h
  obtain ⟨R, r, V, hfull, hfaithful, hlimits, _, _, hfiltered⟩ :=
    h (AsSmall (OMA32173.SmallFiniteModulesᵒᵖ))
  letI : Ring R := r
  letI : V.Full := hfull
  letI : V.Faithful := hfaithful
  letI : PreservesFiniteLimits V := hlimits
  letI := hfiltered (AsSmall ℕ)
  exact OMA32173.no_embedding R V
