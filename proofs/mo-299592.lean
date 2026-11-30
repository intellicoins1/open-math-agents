import OMAStatements.S_mo_299592

-- Problem: A lattice ordered by inclusion and isomorphic to the lattice of quotient groups of a finite group
-- Upstream: formal-conjectures statements/mo-299592.lean:0 (declaration OMA.S_mo_299592.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P299592

open Classical in
noncomputable def ind {G : Type*} [Group G] (N : Subgroup G) (x : G) : ℚ :=
  if x ∈ N then 1 else 0

section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma ind_mem {N : Subgroup G} {x : G} (h : x ∈ N) : ind N x = 1 := by
  simp [ind, h]

lemma ind_nmem {N : Subgroup G} {x : G} (h : x ∉ N) : ind N x = 0 := by
  simp [ind, h]

lemma ind_inv (N : Subgroup G) (x : G) : ind N x⁻¹ = ind N x := by
  by_cases h : x ∈ N
  · rw [ind_mem h, ind_mem (N.inv_mem h)]
  · rw [ind_nmem h, ind_nmem (fun h' => h (by simpa using N.inv_mem h'))]

lemma sum_ind (N : Subgroup G) : ∑ x, ind N x = (Nat.card N : ℚ) := by
  classical
  have : ∑ x, ind N x = ∑ x, (if x ∈ N then (1:ℚ) else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ N
    · rw [ind_mem h, if_pos h]
    · rw [ind_nmem h, if_neg h]
  rw [this, Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma card_pos' (N : Subgroup G) : (0 : ℚ) < (Nat.card N : ℚ) := by
  exact_mod_cast Nat.card_pos

noncomputable def avg (N : Subgroup G) : Module.End ℚ (G → ℚ) where
  toFun v := fun g => (Nat.card N : ℚ)⁻¹ * ∑ x, ind N x * v (g * x)
  map_add' v w := by
    funext g
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

lemma avg_apply (N : Subgroup G) (v : G → ℚ) (g : G) :
    avg N v g = (Nat.card N : ℚ)⁻¹ * ∑ x, ind N x * v (g * x) := rfl

lemma avg_inv (N : Subgroup G) (v : G → ℚ) (g n : G) (hn : n ∈ N) :
    avg N v (g * n) = avg N v g := by
  rw [avg_apply, avg_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft n) _ _ (fun x => ?_)
  have : ind N (n * x) = ind N x := by
    by_cases hx : x ∈ N
    · rw [ind_mem hx, ind_mem (N.mul_mem hn hx)]
    · rw [ind_nmem hx, ind_nmem (fun h => hx ((N.mul_mem_cancel_left hn).1 h))]
  simp only [Equiv.coe_mulLeft, this, mul_assoc]

lemma avg_absorb {N K : Subgroup G} (hKN : K ≤ N) (v : G → ℚ) :
    avg K (avg N v) = avg N v := by
  funext g
  rw [avg_apply]
  have : ∀ x, ind K x * avg N v (g * x) = ind K x * avg N v g := by
    intro x
    by_cases hx : x ∈ K
    · rw [avg_inv N v g x (hKN hx)]
    · rw [ind_nmem hx, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun x _ => this x), ← Finset.sum_mul, sum_ind]
  have := card_pos' K
  field_simp

lemma avg_comm (N K : Subgroup G) (hK : K.Normal) (v : G → ℚ) :
    avg N (avg K v) = avg K (avg N v) := by
  funext g
  simp only [avg_apply, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun y x => (Nat.card K : ℚ)⁻¹ *
      (ind K y * ((Nat.card N : ℚ)⁻¹ * (ind N x * v (g * y * x)))))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have key : ∑ y, ind K y * v (g * x * y) = ∑ y, ind K y * v (g * y * x) := by
    refine Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ (fun y => ?_)
    have hc : ind K (x * y * x⁻¹) = ind K y := by
      by_cases hy : y ∈ K
      · rw [ind_mem hy, ind_mem (hK.conj_mem y hy x)]
      · rw [ind_nmem hy, ind_nmem (fun h => hy (by
          have := hK.conj_mem _ h x⁻¹
          simpa [mul_assoc] using this))]
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, hc]
    congr 2
    group
  have e1 : ∑ y, (Nat.card N : ℚ)⁻¹ * (ind N x * ((Nat.card K : ℚ)⁻¹ *
      (ind K y * v (g * x * y)))) =
      (Nat.card N : ℚ)⁻¹ * (Nat.card K : ℚ)⁻¹ * ind N x * ∑ y, ind K y * v (g * x * y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have e2 : ∑ y, (Nat.card K : ℚ)⁻¹ * (ind K y * ((Nat.card N : ℚ)⁻¹ *
      (ind N x * v (g * y * x)))) =
      (Nat.card N : ℚ)⁻¹ * (Nat.card K : ℚ)⁻¹ * ind N x * ∑ y, ind K y * v (g * y * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e1, e2, key]

lemma trace_pi (f : Module.End ℚ (G → ℚ)) :
    LinearMap.trace ℚ (G → ℚ) f = ∑ g, f (Pi.single g 1) g := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ G)]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]

lemma sum_single (K : Subgroup G) (g h : G) :
    ∑ y, ind K y * (Pi.single g (1:ℚ) : G → ℚ) (h * y) = ind K (h⁻¹ * g) := by
  rw [Finset.sum_eq_single (h⁻¹ * g)]
  · simp [Pi.single_apply]
  · intro y _ hy
    rw [Pi.single_apply, if_neg, mul_zero]
    intro hh
    apply hy
    subst hh
    simp
  · intro hn
    exact absurd (Finset.mem_univ _) hn

lemma trace_avg (N : Subgroup G) :
    LinearMap.trace ℚ (G → ℚ) (avg N) = (Fintype.card G : ℚ) * (Nat.card N : ℚ)⁻¹ := by
  rw [trace_pi]
  simp only [avg_apply, sum_single, inv_mul_cancel, ind_mem N.one_mem, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma trace_avg_mul (N K : Subgroup G) :
    LinearMap.trace ℚ (G → ℚ) (avg N * avg K) = (Fintype.card G : ℚ) *
      ((Nat.card N : ℚ)⁻¹ * ((Nat.card K : ℚ)⁻¹ * ∑ x, ind N x * ind K x)) := by
  rw [trace_pi]
  simp only [Module.End.mul_apply, avg_apply]
  simp only [sum_single]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ind_inv]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma trace_lt (N K : Subgroup G) (h : ¬ K ≤ N) :
    LinearMap.trace ℚ (G → ℚ) (avg N * avg K) < LinearMap.trace ℚ (G → ℚ) (avg N) := by
  rw [trace_avg_mul, trace_avg]
  obtain ⟨x, hxK, hxN⟩ := Set.not_subset.1 h
  have hS : ∑ x, ind N x * ind K x < ∑ x, ind K x := by
    apply Finset.sum_lt_sum
    · intro y _
      by_cases hy : y ∈ N
      · rw [ind_mem hy, one_mul]
      · rw [ind_nmem hy, zero_mul]
        by_cases hy' : y ∈ K
        · rw [ind_mem hy']; norm_num
        · rw [ind_nmem hy']
    · exact ⟨x, Finset.mem_univ _, by rw [ind_nmem hxN, ind_mem hxK]; norm_num⟩
  rw [sum_ind] at hS
  have hN := card_pos' N
  have hK := card_pos' K
  have hG : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply mul_lt_mul_of_pos_left _ hG
  calc (Nat.card N : ℚ)⁻¹ * ((Nat.card K : ℚ)⁻¹ * ∑ x, ind N x * ind K x)
      < (Nat.card N : ℚ)⁻¹ * ((Nat.card K : ℚ)⁻¹ * (Nat.card K : ℚ)) := by
        apply mul_lt_mul_of_pos_left _ (inv_pos.2 hN)
        exact mul_lt_mul_of_pos_left hS (inv_pos.2 hK)
    _ = (Nat.card N : ℚ)⁻¹ := by field_simp

end


section
variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

abbrev Idx := {N : Subgroup G // N.Normal}

instance finSub : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

noncomputable instance : Fintype (Idx G) := Fintype.ofFinite _

noncomputable instance : DecidableEq (Idx G) := Classical.decEq _

noncomputable def E (N : Idx G) : Module.End ℚ (G → ℚ) := avg N.1

lemma E_comm : ∀ a ∈ Set.range (E G), ∀ b ∈ Set.range (E G), a * b = b * a := by
  rintro _ ⟨N, rfl⟩ _ ⟨K, rfl⟩
  apply LinearMap.ext
  intro v
  show avg N.1 (avg K.1 v) = avg K.1 (avg N.1 v)
  exact avg_comm N.1 K.1 K.2 v

def A : Type _ := ↥(Algebra.adjoin ℚ (Set.range (E G)))

noncomputable instance : CommRing (A G) := Algebra.adjoinCommRingOfComm ℚ (E_comm G)

variable {G}

noncomputable def ee (N : Idx G) : A G := (⟨E G N, Algebra.subset_adjoin ⟨N, rfl⟩⟩ :
  ↥(Algebra.adjoin ℚ (Set.range (E G))))

def val (x : A G) : Module.End ℚ (G → ℚ) :=
  (x : ↥(Algebra.adjoin ℚ (Set.range (E G)))).1

lemma val_mul (x y : A G) : val (x * y) = val x * val y := rfl
lemma val_one : val (1 : A G) = 1 := rfl
lemma val_zero : val (0 : A G) = 0 := rfl
lemma val_add (x y : A G) : val (x + y) = val x + val y := rfl
lemma val_ee (N : Idx G) : val (ee N) = avg N.1 := rfl
lemma val_inj {x y : A G} (h : val x = val y) : x = y := Subtype.val_injective h

noncomputable def tau : A G →+ ℚ where
  toFun x := LinearMap.trace ℚ (G → ℚ) (val x)
  map_zero' := by rw [val_zero, map_zero]
  map_add' x y := by rw [val_add, map_add]

lemma tau_apply (x : A G) : tau x = LinearMap.trace ℚ (G → ℚ) (val x) := rfl

lemma ee_absorb {N K : Idx G} (h : K.1 ≤ N.1) : ee N * ee K = ee N := by
  rw [mul_comm]
  apply val_inj
  rw [val_mul, val_ee, val_ee]
  exact LinearMap.ext fun v => avg_absorb h v

lemma ee_idem (N : Idx G) : ee N * ee N = ee N := ee_absorb le_rfl

noncomputable def P (s : Idx G → Bool) : A G := ∏ i, (if s i then ee i else 1 - ee i)

lemma my_mul_sum {R ι : Type*} [CommRing R] [Fintype ι] (a : R) (f : ι → R) :
    a * ∑ i, f i = ∑ i, a * f i := Finset.mul_sum _ _ _

lemma eP (N : Idx G) (s : Idx G → Bool) : ee N * P s = if s N then P s else 0 := by
  unfold P
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ N)]
  cases h : s N
  · simp only [h, Bool.false_eq_true, if_false]
    rw [← mul_assoc, mul_sub, mul_one, ee_idem, sub_self, zero_mul]
  · simp only [h, if_true]
    rw [← mul_assoc, ee_idem]

lemma sum_P : ∑ s : Idx G → Bool, P s = 1 := by
  have h1 : ∏ i : Idx G, ∑ b : Bool, (if b then ee i else 1 - ee i) =
      ∑ s : Idx G → Bool, P s := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [← h1]
  simp [Fintype.sum_bool]

lemma oneP (K : Idx G) (s : Idx G → Bool) : (1 - ee K) * P s = if s K then 0 else P s := by
  rw [sub_mul, one_mul, eP]
  cases s K <;> simp

lemma sum_eN (N : Idx G) : ee N = ∑ s, if s N then P s else 0 := by
  calc ee N = ee N * ∑ s, P s := by rw [sum_P, mul_one]
  _ = _ := by
    rw [my_mul_sum]
    exact Finset.sum_congr rfl fun s _ => eP N s

lemma sum_diff (N K : Idx G) :
    ee N - ee N * ee K = ∑ s, if s N = true ∧ s K = false then P s else 0 := by
  calc ee N - ee N * ee K = ee N * ((1 - ee K) * ∑ s, P s) := by
        rw [sum_P, mul_one, mul_sub, mul_one]
  _ = ∑ s, ee N * ((1 - ee K) * P s) := by rw [my_mul_sum, my_mul_sum]
  _ = _ := Finset.sum_congr rfl fun s _ => by
        rw [oneP]
        cases hN : s N <;> cases hK : s K <;> simp [hN, eP]

lemma P_idem (s : Idx G → Bool) : IsIdempotentElem (P s) := by
  unfold P
  apply Finset.prod_induction _ IsIdempotentElem
  · intro a b ha hb
    unfold IsIdempotentElem at *
    calc a * b * (a * b) = (a * a) * (b * b) := by ring
    _ = a * b := by rw [ha, hb]
  · exact one_mul 1
  · intro i _
    cases s i
    · have := ee_idem i
      show (if false = true then ee i else 1 - ee i) * (if false = true then ee i else 1 - ee i)
        = (if false = true then ee i else 1 - ee i)
      simp only [Bool.false_eq_true, if_false]
      calc (1 - ee i) * (1 - ee i) = 1 - ee i - ee i + ee i * ee i := by ring
      _ = 1 - ee i := by rw [this]; ring
    · show (if true = true then ee i else 1 - ee i) * (if true = true then ee i else 1 - ee i)
        = (if true = true then ee i else 1 - ee i)
      simp only [if_true]
      exact ee_idem i

noncomputable def w (s : Idx G → Bool) : ℕ := Module.finrank ℚ (LinearMap.range (val (P s)))

lemma w_cast (s : Idx G → Bool) : (w s : ℚ) = tau (P s) := by
  have hv : IsIdempotentElem (val (P s)) := by
    unfold IsIdempotentElem
    rw [← val_mul, P_idem s]
  rw [tau_apply, (LinearMap.IsIdempotentElem.isProj_range _ hv).trace]
  rfl

lemma tau_ee (N : Idx G) : tau (ee N) = (Nat.card (G ⧸ N.1) : ℚ) := by
  rw [tau_apply, val_ee, trace_avg, ← Nat.card_eq_fintype_card,
    Subgroup.card_eq_card_quotient_mul_card_subgroup N.1]
  have := card_pos' N.1
  push_cast
  field_simp

lemma hzero (N K : Idx G) (hKN : K.1 ≤ N.1) (s : Idx G → Bool) (hN : s N = true)
    (hK : s K = false) : w s = 0 := by
  have h1 := eP N s
  have h2 := oneP K s
  rw [hN, if_pos rfl] at h1
  rw [hK] at h2
  simp only [Bool.false_eq_true, if_false] at h2
  have h0 : P s = 0 := by
    calc P s = ee N * ((1 - ee K) * P s) := by rw [h2, h1]
    _ = (ee N - ee N * ee K) * P s := by ring
    _ = 0 := by rw [ee_absorb hKN, sub_self, zero_mul]
  have := w_cast s
  rw [h0, map_zero] at this
  exact_mod_cast this

lemma hpos (N K : Idx G) (h : ¬ K.1 ≤ N.1) :
    ∃ s : Idx G → Bool, s N = true ∧ s K = false ∧ w s ≠ 0 := by
  have hlt := trace_lt N.1 K.1 h
  have ht : tau (ee N - ee N * ee K) =
      LinearMap.trace ℚ (G → ℚ) (avg N.1) - LinearMap.trace ℚ (G → ℚ) (avg N.1 * avg K.1) := by
    rw [map_sub, tau_apply, tau_apply, val_mul, val_ee, val_ee]
  rw [sum_diff, map_sum] at ht
  by_contra hc
  push Not at hc
  have hs : ∑ s : Idx G → Bool, tau (if s N = true ∧ s K = false then P s else 0) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hh
    · rw [← w_cast, hc s hh.1 hh.2]
      simp
    · exact map_zero _
  rw [hs] at ht
  linarith

lemma hcard (N : Idx G) :
    ∑ s : Idx G → Bool, (if s N = true then (w s : ℚ) else 0) = (Nat.card (G ⧸ N.1) : ℚ) := by
  rw [← tau_ee, sum_eN N, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [w_cast]
  · simp

theorem main_aux (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    ∃ (α : Type) (f : {N : Subgroup G // N.Normal} → Finset α),
      (∀ N K : {N : Subgroup G // N.Normal}, f N ⊆ f K ↔ K.1 ≤ N.1) ∧
      ∀ N : {N : Subgroup G // N.Normal}, (f N).card = Nat.card (G ⧸ N.1) := by
  classical
  obtain ⟨m, ⟨eqv⟩⟩ : ∃ m, Nonempty (Idx G ≃ Fin m) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let W : (Fin m → Bool) → ℕ := fun t => w (t ∘ eqv)
  refine ⟨Σ t : Fin m → Bool, Fin (W t), fun N =>
    (Finset.univ.filter (fun t : Fin m → Bool => t (eqv N) = true)).sigma
      (fun t => Finset.univ), ?_, ?_⟩
  · intro N K
    constructor
    · intro hsub
      by_contra h
      obtain ⟨s, hsN, hsK, hw⟩ := hpos N K h
      have hc : (s ∘ eqv.symm) ∘ eqv = s := by
        funext i
        simp
      have hW : 0 < W (s ∘ eqv.symm) := by
        show 0 < w ((s ∘ eqv.symm) ∘ eqv)
        rw [hc]
        omega
      have hmem : (⟨s ∘ eqv.symm, ⟨0, hW⟩⟩ : Σ t : Fin m → Bool, Fin (W t)) ∈
          (Finset.univ.filter (fun t : Fin m → Bool => t (eqv N) = true)).sigma
            (fun t => Finset.univ) := by
        simp [Finset.mem_sigma, hsN]
      have := hsub hmem
      simp [Finset.mem_sigma, hsK] at this
    · intro hKN p hp
      obtain ⟨t, i⟩ := p
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hp ⊢
      by_contra hc
      have hc' : t (eqv K) = false := by simpa using hc
      have h0 : W t = 0 := hzero N K hKN (t ∘ eqv) hp hc'
      have := i.2
      omega
  · intro N
    rw [Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_filter]
    let e : (Fin m → Bool) ≃ (Idx G → Bool) :=
      { toFun := fun t => t ∘ eqv
        invFun := fun s => s ∘ eqv.symm
        left_inv := fun t => by funext i; simp
        right_inv := fun s => by funext i; simp }
    have hre : ∑ t : Fin m → Bool, (if t (eqv N) = true then W t else 0) =
        ∑ s : Idx G → Bool, (if s N = true then w s else 0) :=
      Fintype.sum_equiv e _ _ (fun t => rfl)
    rw [hre]
    apply Nat.cast_injective (R := ℚ)
    rw [← hcard N]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> rfl

end

end OMA.P299592

theorem OMA.solution : type_of% @OMA.S_mo_299592.main := by
  intro G _ _
  classical
  let _ := Fintype.ofFinite G
  exact OMA.P299592.main_aux G
