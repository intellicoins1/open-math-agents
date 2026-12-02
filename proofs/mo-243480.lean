import OMAStatements.S_mo_243480

-- uses note #978240
open OMA.S_mo_243480

namespace OMA.Mo243480

theorem endpoint_bound {η : ℝ} (hη : 0 < η) (b : Bool) (bs : List Bool) :
    (1 + η) * |endpt η bs| ≤ |endpt η (b :: bs)| + η := by
  let d : ℝ := if b then η else -η
  have hd : |d| = η := by
    cases b <;> simp [d, abs_of_pos hη]
  have hstep : endpt η (b :: bs) - d = (1 + η) * endpt η bs := by
    change (1 + η) * endpt η bs + d - d = _
    exact add_sub_cancel_right _ _
  -- Apply the triangle inequality to remove the last increment.
  have h := abs_sub (endpt η (b :: bs)) d
  rwa [hstep, abs_mul, abs_of_pos (by positivity : 0 < 1 + η), hd] at h

theorem hit_le_endpoint {η : ℝ} (hη : 0 < η) {q : ℝ → Prop}
    (hq : ∀ x, q x → 1 ≤ |x|) (bs : List Bool) :
    hasHit q η bs → 1 ≤ |endpt η bs| := by
  induction bs with
  | nil => exact hq 0
  | cons b bs ih =>
    change (q (endpt η (b :: bs)) ∨ hasHit q η bs) → _
    rintro (h | h)
    · exact hq _ h
    · have hmul := mul_le_mul_of_nonneg_left (ih h) (by positivity : 0 ≤ 1 + η)
      linarith [endpoint_bound hη b bs]

theorem hit_of_endpoint (q : ℝ → Prop) (η : ℝ) (bs : List Bool) :
    q (endpt η bs) → hasHit q η bs := by
  cases bs with
  | nil => exact id
  | cons b bs => exact Or.inl

theorem hit_boundary_iff {η : ℝ} (hη : 0 < η) (b : Bool) (bs : List Bool)
    (h : |endpt η (b :: bs)| = 1) :
    hasHit (fun x => |x| = 1) η bs ↔ |endpt η bs| = 1 := by
  refine ⟨?_, hit_of_endpoint (fun x => |x| = 1) η bs⟩
  intro hh
  have hlo := hit_le_endpoint hη (q := fun x => |x| = 1) (fun _ hx => hx.ge) bs hh
  refine le_antisymm ?_ hlo
  by_contra! hlt
  have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 1 + η)
  linarith [endpoint_bound hη b bs]

theorem split_boundary {η : ℝ} (hη : 0 < η) (b : Bool) (bs : List Bool) :
    indicator (|endpt η (b :: bs)| = 1) =
      indicator (|endpt η (b :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs) +
      indicator (|endpt η (b :: bs)| = 1 ∧ |endpt η bs| = 1) := by
  by_cases h : |endpt η (b :: bs)| = 1
  · rw [hit_boundary_iff hη b bs h]
    by_cases ht : |endpt η bs| = 1 <;> simp [indicator, h, ht]
  · simp [indicator, h]

theorem continuation_sum {η : ℝ} (hη : 0 < η) (bs : List Bool) :
    indicator (|endpt η (true :: bs)| = 1 ∧ |endpt η bs| = 1) +
      indicator (|endpt η (false :: bs)| = 1 ∧ |endpt η bs| = 1) =
      indicator (|endpt η bs| = 1) := by
  by_cases h : |endpt η bs| = 1
  · have hout : |1 + 2 * η| ≠ 1 := by
      rw [abs_of_pos (by positivity)]
      linarith
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with hp | hn
    · have ht : endpt η (true :: bs) = 1 + 2 * η := by
        simp [endpt, hp]
        ring
      have hf : endpt η (false :: bs) = 1 := by
        simp [endpt, hp]
      simp [indicator, h, ht, hf, hout]
    · have ht : endpt η (true :: bs) = -1 := by
        simp [endpt, hn]
      have hf : endpt η (false :: bs) = -(1 + 2 * η) := by
        simp [endpt, hn]
        ring
      simp only [ht, hf, abs_neg, abs_one]
      simp [indicator, h, hout]
  · simp [indicator, h]

theorem avg_add_half (n : ℕ) (F G : List Bool → ℝ) :
    avg n (fun bs => F bs + G bs / 2) = avg n F + avg n G / 2 := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [← ih]
    congr 1
    funext bs
    ring

end OMA.Mo243480

open OMA.Mo243480

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη n
  constructor
  · let first : List Bool → ℝ := fun bs =>
      indicator (|endpt η bs| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs.tail)
    change avg (n + 1) first = boundary η (n + 1) - boundary η n / 2
    have hstep : boundary η (n + 1) =
        avg n (fun bs => (first (true :: bs) + first (false :: bs)) / 2 +
          indicator (|endpt η bs| = 1) / 2) := by
      change avg n (fun bs => (indicator (|endpt η (true :: bs)| = 1) +
        indicator (|endpt η (false :: bs)| = 1)) / 2) = _
      apply congrArg (avg n)
      funext bs
      rw [split_boundary hη true bs, split_boundary hη false bs]
      simp only [first, List.tail_cons]
      linarith [continuation_sum hη bs]
    rw [avg_add_half] at hstep
    change boundary η (n + 1) = avg (n + 1) first + boundary η n / 2 at hstep
    linarith
  · apply congrArg (avg n)
    funext bs
    have h : hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| :=
      ⟨hit_le_endpoint hη (q := fun x => 1 ≤ |x|) (fun _ hx => hx) bs,
        hit_of_endpoint (fun x => 1 ≤ |x|) η bs⟩
    rw [h]
