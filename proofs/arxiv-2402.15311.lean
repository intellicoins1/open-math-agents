import OMAStatements.S_arxiv_2402_15311

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0 T hT
  let w (i : V) (t : ℝ) := u t i - v t i
  let S : Set ℝ := {t | ∀ i, 0 ≤ w i t}
  have hd (x : ℝ) (hx : 0 ≤ x) (i : V) :
      HasDerivWithinAt (w i) (du x i - dv x i) (Ici 0) x :=
    (hu x hx i).sub (hv x hx i)
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    have hcoord (i : V) : IsClosed {x ∈ Icc (0 : ℝ) T | 0 ≤ w i x} :=
      isClosed_Icc.isClosed_le continuousOn_const
        (fun x hx => (hd x hx.1 i).continuousWithinAt.mono Icc_subset_Ici_self)
    have heq : S ∩ Icc 0 T = Icc 0 T ∩ ⋂ i : V, {x ∈ Icc (0 : ℝ) T | 0 ≤ w i x} := by
      ext x
      constructor
      · rintro ⟨hxs, hxI⟩
        exact ⟨hxI, mem_iInter.mpr fun i => ⟨hxI, hxs i⟩⟩
      · rintro ⟨hxI, hxall⟩
        exact ⟨fun i => (mem_iInter.mp hxall i).2, hxI⟩
    rw [heq]
    exact isClosed_Icc.inter (isClosed_iInter hcoord)
  have hright (x : ℝ) (hx : 0 ≤ x) (hxs : x ∈ S) : S ∈ 𝓝[>] x := by
    change ∀ᶠ y in 𝓝[>] x, ∀ i, 0 ≤ w i y
    apply Filter.eventually_all.mpr
    intro i
    have hwi : 0 ≤ w i x := hxs i
    have hsub : Ioi x ⊆ Ici (0 : ℝ) := fun _ hy => hx.trans (le_of_lt hy)
    have hdx := (hd x hx i).mono hsub
    by_cases hp : 0 < w i x
    · have hc : Tendsto (w i) (𝓝[>] x) (𝓝 (w i x)) := hdx.continuousWithinAt
      exact (hc.eventually (Ioi_mem_nhds hp)).mono fun _ hy => le_of_lt hy
    · have hz : u x i - v x i = 0 := le_antisymm (le_of_not_gt hp) hwi
      have hsum : (∑ j ∈ N i, a x i j * (v x j - v x i)) ≤
          ∑ j ∈ N i, a x i j * (u x j - u x i) := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (ha x hx i j hj)
        have hwj : 0 ≤ u x j - v x j := hxs j
        linarith
      have hpos : 0 < du x i - dv x i := by linarith [hineq x hx i]
      have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hdx
      have hslope : ∀ᶠ y in 𝓝[>] x, 0 < slope (w i) x y :=
        hlim.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hslope, self_mem_nhdsWithin] with y hy hxy
      exact hwi.trans ((slope_pos_iff_of_le (f := w i) (le_of_lt hxy)).mp hy).le
  have hstart : (0 : ℝ) ∈ S := fun i => sub_nonneg.mpr (h0 i)
  have hend : T ∈ S :=
    hclosed.Icc_subset_of_forall_mem_nhdsWithin hstart
      (fun x hx => hright x hx.2.1 hx.1) ⟨hT, le_rfl⟩
  exact fun i => sub_nonneg.mp (hend i)
