module

public import FourierInference.Angles

/-!
# Deletion inequality

One induction applies to unnormalised moments, the absolute norm of a
series, and the construction of a randomized decision tree. In the first
case no nonvanishing hypothesis is needed.
-/

open Finset Real
open scoped symmDiff

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [Fintype ι]
variable {A : J → Finset ι} {z : J → ℂ} {B : Finset J} {S : Finset ι}

/-- Only the sites in the queried label need the full angular bound. -/
def Controlled (A : J → Finset ι) (z : J → ℂ) (B : Finset J) : Prop :=
  ∀ S : Finset ι, (∀ i ∈ S, angle A z B i ≤ π / 4) →
    ∀ i ∈ S, ‖moment A z B S‖ ≤ tan (angle A z B i) * ‖moment A z B ∅‖

theorem Controlled.coarse (hc : Controlled A z B) (hS : ∀ i ∈ S, angle A z B i ≤ π / 4) :
    ‖moment A z B S‖ ≤ ‖moment A z B ∅‖ := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact le_rfl
  · exact (hc S hS i hi).trans (mul_le_of_le_one_left (norm_nonneg _)
      (tan_budget_le_one (angle_nonneg _ _ _ _) (hS i hi)))

variable [DecidableEq J] {j : J}

/-- The reverse triangle inequality, used with either the tangent or 1. -/
theorem partition_lower_step (hj : j ∈ B) {u : ℝ}
    (hu : ‖moment A z (B.erase j) (A j)‖ ≤ u * ‖moment A z (B.erase j) ∅‖) :
    (1 - ‖z j‖ * u) * ‖moment A z (B.erase j) ∅‖ ≤ ‖moment A z B ∅‖ := by
  rw [partition_erase hj, sub_mul, one_mul, mul_assoc]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) _).trans ?_
  simpa only [norm_neg, norm_mul, sub_neg_eq_add] using
    norm_sub_norm_le (moment A z (B.erase j) ∅) (-(z j * moment A z (B.erase j) (A j)))

/-- A common inequality for two uses of deletion. For pointwise bounds,
N and D are the numerator and denominator norms. For sums of absolute
Taylor coefficients N measures the ratio itself and D is identically one. -/
structure HasDeletion (A : J → Finset ι) (z : J → ℂ)
    (N : Finset J → Finset ι → ℝ) (D : Finset J → ℝ) : Prop where
  nonneg : ∀ B, 0 ≤ D B
  empty : ∀ B, N B ∅ ≤ D B
  untouched : ∀ {B S i}, i ∈ S → (∀ j ∈ B, i ∉ A j) → N B S = 0
  step : ∀ {B j S} {u p : ℝ}, j ∈ B → 0 ≤ p → 0 < 1 - ‖z j‖ * u →
    N (B.erase j) (A j) ≤ u * D (B.erase j) →
    N (B.erase j) S + ‖z j‖ * N (B.erase j) (S ∆ A j) ≤
      ((1 - ‖z j‖ * u) * p) * D (B.erase j) →
    N B S ≤ p * D B

theorem moment_hasDeletion :
    HasDeletion A z (fun B S => ‖moment A z B S‖) (fun B => ‖moment A z B ∅‖) := by
  refine ⟨fun _ => norm_nonneg _, fun _ => le_rfl, ?_, ?_⟩
  · intro B S i hi hu
    rw [moment_untouched hi hu, norm_zero]
  · intro B j S u p hj hp _ hu h
    calc
      _ ≤ ‖moment A z (B.erase j) S‖ +
          ‖z j‖ * ‖moment A z (B.erase j) (S ∆ A j)‖ := by
        rw [moment_erase hj, ← norm_mul]
        exact norm_add_le _ _
      _ ≤ _ := h
      _ ≤ _ := by
        rw [mul_comm _ p, mul_assoc]
        exact mul_le_mul_of_nonneg_left (partition_lower_step hj hu) hp

/-- A conclusion R B S p under budget p. The three subqueries correspond
to skipping a column, switching syndrome, and making a denominator copy. -/
structure DeletionRule (A : J → Finset ι) (z : J → ℂ)
    (R : Finset J → Finset ι → ℝ → Prop) : Prop where
  weaken : ∀ {B S a b}, 0 ≤ a → a ≤ b → R B S a → R B S b
  empty : ∀ B, R B ∅ 1
  untouched : ∀ {B S i} {p : ℝ}, i ∈ S → (∀ j ∈ B, i ∉ A j) → 0 ≤ p → R B S p
  step : ∀ {B j S} {u p a b : ℝ}, j ∈ B → 0 ≤ u → 0 ≤ p → 0 ≤ a → 0 ≤ b →
    0 < 1 - ‖z j‖ * u → ‖z j‖ * u ≤ 1/2 → R (B.erase j) (A j) u → R (B.erase j) S a →
    R (B.erase j) (S ∆ A j) b → a + ‖z j‖ * b ≤ (1 - ‖z j‖ * u) * p → R B S p

/-- A feedback branch has probability at most one quarter at a pivot. -/
theorem feedback_le_quarter {s u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hd : 0 < 1 - s * u) (h : v * (1 - s * u) = u + s) : s * u ≤ 1/4 := by
  have hh : u + s ≤ 1 := by
    rw [← h]
    exact (mul_le_of_le_one_left hd.le hv).trans (sub_le_self _ (mul_nonneg hs hu))
  nlinarith [sq_nonneg (u-s)]

section General

variable {N : Finset J → Finset ι → ℝ} {D : Finset J → ℝ}
variable {R : Finset J → Finset ι → ℝ → Prop}

omit [Fintype ι] in
theorem HasDeletion.rule (h : HasDeletion A z N D) :
    DeletionRule A z (fun B S p => N B S ≤ p * D B) := by
  refine ⟨fun _ hab ha => ha.trans (mul_le_mul_of_nonneg_right hab (h.nonneg _)),
    fun B => by simpa using h.empty B, ?_, ?_⟩
  · intro B S i p hi hu hp
    rw [h.untouched hi hu]
    exact mul_nonneg hp (h.nonneg _)
  · intro B j S u p a b hj _ hp _ _ hd _ hu ha hb hab
    apply h.step hj hp hd hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hab (h.nonneg _))
    rw [add_mul, mul_assoc]
    exact add_le_add ha (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

omit [Fintype ι] in
/-- The deletion invariant. The incident column can be chosen afresh at each site. -/
theorem DeletionRule.single (hN : DeletionRule A z R) (ht : Trimmed A z B) :
    ∀ S : Finset ι, (∀ i ∈ S, angle A z B i ≤ π / 4) →
      ∀ i ∈ S, R B S (tan (angle A z B i)) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro S hS i hi
    have hn := tan_budget_nonneg (angle_nonneg _ _ _ _) (hS i hi)
    by_cases h : ∃ j ∈ B, i ∈ A j
    · obtain ⟨j, hj, hij⟩ := h
      have hc := ih _ (erase_ssubset hj) (ht.subset (erase_subset j B))
      have hA := ht j hj
      have hS' : ∀ k ∈ S, angle A z (B.erase j) k ≤ π / 4 :=
        fun k hk => (angle_mono z k (erase_subset j B)).trans (hS k hk)
      have hd : ∀ k ∈ S ∆ A j, angle A z (B.erase j) k ≤ π / 4 := by
        intro k hk
        rcases mem_symmDiff.mp hk with h | h
        · exact hS' k h.1
        · exact hA k h.1
      have hstep := angle_step (angle_nonneg _ _ _ _) (norm_nonneg _)
        (angle_erase hj hij) (hS i hi)
      have hd' : R (B.erase j) (S ∆ A j) 1 := by
        rcases (S ∆ A j).eq_empty_or_nonempty with h | ⟨l, hl⟩
        · rw [h]; exact hN.empty _
        exact hN.weaken (tan_budget_nonneg (angle_nonneg _ _ _ _) (hd l hl))
          (tan_budget_le_one (angle_nonneg _ _ _ _) (hd l hl)) (hc _ hd l hl)
      have hu := tan_budget_nonneg (angle_nonneg _ _ _ _) (hS' i hi)
      have htq := feedback_le_quarter (norm_nonneg _) hu
        (tan_budget_le_one (angle_nonneg _ _ _ _) (hS i hi)) hstep.1 hstep.2.1
      apply hN.step hj hu hn hu zero_le_one hstep.1 (htq.trans (by norm_num)) (hc (A j) hA i hij) (hc S hS' i hi) hd'
      rw [mul_comm (1 - _), hstep.2.1, mul_one]
    · push Not at h
      exact hN.untouched hi h hn

omit [Fintype ι] in
theorem DeletionRule.coarse (hN : DeletionRule A z R) (ht : Trimmed A z B)
    (hS : ∀ i ∈ S, angle A z B i ≤ π / 4) : R B S 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact hN.empty _
  exact hN.weaken (tan_budget_nonneg (angle_nonneg _ _ _ _) (hS i hi))
    (tan_budget_le_one (angle_nonneg _ _ _ _) (hS i hi)) (hN.single ht S hS i hi)

end General

theorem Trimmed.controlled (ht : Trimmed A z B) : Controlled A z B :=
  moment_hasDeletion.rule.single ht

/-- General nonvanishing criterion, allowing constant factors (zero columns). -/
theorem Trimmed.nonzero (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1) :
    moment A z B ∅ ≠ 0 := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    have ht' := ht.subset (erase_subset j B)
    have hpos := norm_pos_iff.mpr (ih _ (erase_ssubset hj) ht'
      (fun k hk => hz k (mem_of_mem_erase hk)))
    have hden := partition_lower_step (u := 1) hj
      (by rw [one_mul]; exact ht'.controlled.coarse (ht j hj))
      (A := A) (z := z)
    rw [mul_one] at hden
    exact norm_pos_iff.mp ((mul_pos (sub_pos.mpr (hz j hj)) hpos).trans_le hden)

/-- Normalised moments follow without including a nonvanishing hypothesis. -/
theorem Trimmed.norm_ratio_le (ht : Trimmed A z B) (hS : ∀ i ∈ S, angle A z B i ≤ π / 4)
    {i : ι} (hi : i ∈ S) :
    ‖moment A z B S / moment A z B ∅‖ ≤ tan (angle A z B i) := by
  rw [norm_div]
  exact div_le_of_le_mul₀ (norm_nonneg _) (tan_budget_nonneg (angle_nonneg _ _ _ _) (hS i hi))
    (ht.controlled S hS i hi)

end FourierInference
