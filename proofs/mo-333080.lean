import OMAStatements.S_mo_333080

open Filter Set Topology

-- Problem: The product of Lindelöf spaces
-- Upstream: formal-conjectures statements/mo-333080.lean:0 (declaration OMA.S_mo_333080.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO333080

abbrev Pt := ℕ → Ordinal.{0}

def Pos (G : Filter Pt) (S : Set Pt) : Prop := ∀ A ∈ G, (A ∩ S).Nonempty

lemma pos_mono {G : Filter Pt} {S S' : Set Pt} (h : Pos G S) (hs : S ⊆ S') : Pos G S' :=
  fun A hA => (h A hA).mono (inter_subset_inter_right _ hs)

lemma not_pos_empty {G : Filter Pt} [G.NeBot] : ¬ Pos G ∅ := by
  intro h
  obtain ⟨x, hx⟩ := h univ univ_mem
  exact hx.2

noncomputable def xs (G : Filter Pt) (n : ℕ) (T : Set Pt) : Ordinal.{0} :=
  sInf {a | Pos G (T ∩ (fun f : Pt => f n) ⁻¹' Iic a)}

noncomputable def TT (G : Filter Pt) : ℕ → Set Pt
  | 0 => univ
  | n + 1 => TT G n ∩ (fun f : Pt => f n) ⁻¹' Iic (xs G n (TT G n))

lemma TT_succ (G : Filter Pt) (n : ℕ) :
    TT G (n + 1) = TT G n ∩ (fun f : Pt => f n) ⁻¹' Iic (xs G n (TT G n)) := rfl

lemma TT_anti (G : Filter Pt) : Antitone (TT G) :=
  antitone_nat_of_succ_le (fun n => by rw [TT_succ]; exact inter_subset_left)

lemma TT_succ_sub (G : Filter Pt) (n : ℕ) :
    TT G (n + 1) ⊆ (fun f : Pt => f n) ⁻¹' Iic (xs G n (TT G n)) := by
  rw [TT_succ]; exact inter_subset_right

lemma lindelof_step (X : ℕ → Set Ordinal.{0}) (hL : ∀ n, IsLindelof (X n))
    (G : Filter Pt) [CountableInterFilter G] (hG : G ≤ 𝓟 (Set.pi univ X))
    (T : Set Pt) (hT : Pos G T) (n : ℕ) :
    ∃ y ∈ X n, ∀ U ∈ 𝓝 y, Pos G (T ∩ (fun f : Pt => f n) ⁻¹' U) := by
  have : (G ⊓ 𝓟 T).NeBot := inf_principal_neBot_iff.2 hT
  have hle : map (fun f : Pt => f n) (G ⊓ 𝓟 T) ≤ 𝓟 (X n) := by
    rw [le_principal_iff, mem_map]
    apply mem_inf_of_left
    apply mem_of_superset (le_principal_iff.1 hG)
    intro f hf
    exact hf n (mem_univ n)
  obtain ⟨y, hy, hc⟩ := hL n hle
  refine ⟨y, hy, fun U hU A hA => ?_⟩
  have h1 : (fun f : Pt => f n) '' (A ∩ T) ∈ map (fun f : Pt => f n) (G ⊓ 𝓟 T) :=
    image_mem_map (inter_mem_inf hA (mem_principal_self T))
  obtain ⟨z, hzU, f, ⟨hfA, hfT⟩, rfl⟩ := Filter.NeBot.nonempty_of_mem hc (inter_mem_inf hU h1)
  exact ⟨f, hfA, hfT, hzU⟩

lemma iic_mem_nhds (y : Ordinal.{0}) : Iic y ∈ 𝓝 y := by
  rw [← Order.Iio_succ]
  exact Iio_mem_nhds (Order.lt_succ y)

lemma pos_TT (X : ℕ → Set Ordinal.{0}) (hL : ∀ n, IsLindelof (X n))
    (G : Filter Pt) [G.NeBot] [CountableInterFilter G] (hG : G ≤ 𝓟 (Set.pi univ X)) :
    ∀ n, Pos G (TT G n) := by
  intro n
  induction n with
  | zero => intro A hA; simpa [TT] using (NeBot.nonempty_of_mem ‹G.NeBot› hA)
  | succ n ih =>
    obtain ⟨y, -, hy⟩ := lindelof_step X hL G hG (TT G n) ih n
    have hne : {a | Pos G (TT G n ∩ (fun f : Pt => f n) ⁻¹' Iic a)}.Nonempty :=
      ⟨y, hy _ (iic_mem_nhds y)⟩
    rw [TT_succ]
    exact csInf_mem hne

lemma xs_mem (X : ℕ → Set Ordinal.{0}) (hL : ∀ n, IsLindelof (X n))
    (G : Filter Pt) [G.NeBot] [CountableInterFilter G] (hG : G ≤ 𝓟 (Set.pi univ X)) (n : ℕ) :
    xs G n (TT G n) ∈ X n := by
  obtain ⟨y, hyX, hy⟩ := lindelof_step X hL G hG (TT G (n + 1)) (pos_TT X hL G hG (n + 1)) n
  suffices hxy : y = xs G n (TT G n) by rw [← hxy]; exact hyX
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    apply not_pos_empty (G := G)
    have := hy _ (Ioi_mem_nhds hlt)
    convert this using 1
    ext f
    simp only [mem_empty_iff_false, false_iff]
    rintro ⟨h1, h2⟩
    exact absurd (show xs G n (TT G n) < f n from h2) (not_lt.2 (TT_succ_sub G n h1))
  · apply csInf_le'
    exact pos_mono (hy _ (iic_mem_nhds y))
      (inter_subset_inter_left _ (TT_anti G (Nat.le_succ n)))


lemma lt_xs (G : Filter Pt) (n : ℕ) (b : Ordinal.{0}) (hb : b < xs G n (TT G n)) :
    ∃ A ∈ G, A ∩ TT G n ⊆ (fun f : Pt => f n) ⁻¹' Ioi b := by
  have hnot : b ∉ {a | Pos G (TT G n ∩ (fun f : Pt => f n) ⁻¹' Iic a)} :=
    fun hmem => absurd (csInf_le' hmem) (not_le.2 hb)
  simp only [mem_setOf_eq, Pos, not_forall] at hnot
  obtain ⟨A, hA, hne⟩ := hnot
  refine ⟨A, hA, fun f hf => ?_⟩
  simp only [mem_preimage, mem_Ioi]
  by_contra h
  push Not at h
  exact hne ⟨f, hf.1, hf.2, h⟩

theorem main_thm (X : ℕ → Set Ordinal.{0}) (hL : ∀ n, IsLindelof (X n)) :
    IsLindelof (Set.pi univ X) := by
  intro G hGne hGc hG
  let x : Pt := fun n => xs G n (TT G n)
  refine ⟨x, fun n _ => xs_mem X hL G hG n, ?_⟩
  let H : Filter Pt := ⨅ n, G ⊓ 𝓟 (TT G n)
  have hdir : Directed (· ≥ ·) (fun n => G ⊓ 𝓟 (TT G n)) := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · exact inf_le_inf_left _ (principal_mono.2 (TT_anti G (le_max_left i j)))
    · exact inf_le_inf_left _ (principal_mono.2 (TT_anti G (le_max_right i j)))
  have : ∀ n, (G ⊓ 𝓟 (TT G n)).NeBot := fun n =>
    inf_principal_neBot_iff.2 (pos_TT X hL G hG n)
  have : H.NeBot := iInf_neBot_of_directed hdir (fun n => inferInstance)
  have hHG : H ≤ G := (iInf_le _ 0).trans inf_le_left
  have hHx : H ≤ 𝓝 x := by
    rw [nhds_pi, le_pi]
    intro i
    rw [Tendsto, nhds_eq_order]
    refine le_inf (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
    · rw [le_principal_iff, mem_map]
      obtain ⟨A, hA, hsub⟩ := lt_xs G i b hb
      exact mem_iInf_of_mem i (mem_of_superset (inter_mem_inf hA (mem_principal_self _)) hsub)
    · rw [le_principal_iff, mem_map]
      refine mem_iInf_of_mem (i + 1) (mem_inf_of_right (mem_principal.2 ?_))
      intro f hf
      exact lt_of_le_of_lt (TT_succ_sub G i hf) (show xs G i (TT G i) < b from hb)
  exact NeBot.mono ‹H.NeBot› (le_inf hHx hHG)

end MO333080

theorem OMA.solution : type_of% @OMA.S_mo_333080.main := by
  intro X _ hL
  exact MO333080.main_thm X hL
