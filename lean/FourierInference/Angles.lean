module

public import FourierInference.Cube
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Basic

/-!
# Local angular budgets

The budget at a site adds the arctangents of incident absolute activities.
For a parity-check matrix we need the budget only *after* removing one incident
column. This weaker hypothesis is hereditary, even in the presence of zero columns.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference

theorem mem_tan_interval {x : ℝ} (hx : 0 ≤ x) (h : x ≤ π / 4) :
    x ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  constructor <;> linarith [pi_pos]

theorem cos_budget_pos {x : ℝ} (hx : 0 ≤ x) (h : x ≤ π / 4) : 0 < cos x :=
  cos_pos_of_mem_Ioo (mem_tan_interval hx h)

theorem tan_budget_nonneg {x : ℝ} (hx : 0 ≤ x) (h : x ≤ π / 4) : 0 ≤ tan x :=
  tan_nonneg_of_nonneg_of_le_pi_div_two hx (mem_tan_interval hx h).2.le

theorem tan_budget_le_one {x : ℝ} (hx : 0 ≤ x) (h : x ≤ π / 4) : tan x ≤ 1 := by
  simpa only [tan_pi_div_four] using
    strictMonoOn_tan.monotoneOn (mem_tan_interval hx h)
      (mem_tan_interval (hx.trans h) le_rfl) h

/-- All the trigonometry needed to restore a single factor. -/
theorem angle_step {x y s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hy : y = x + arctan s) (h : y ≤ π / 4) :
    0 < 1 - s * tan x ∧ tan y * (1 - s * tan x) = tan x + s ∧
      cos y = cos (arctan s) * (1 - s * tan x) * cos x := by
  have hxy : x ≤ y := by rw [hy]; exact le_add_of_nonneg_right (arctan_nonneg.mpr hs)
  have hxc := cos_budget_pos hx (hxy.trans h)
  have hyc := cos_budget_pos (hx.trans hxy) h
  have hsc := cos_arctan_pos s
  have sx : tan x * cos x = sin x := by rw [tan_eq_sin_div_cos, div_mul_cancel₀ _ hxc.ne']
  have ss : s * cos (arctan s) = sin (arctan s) := by
    conv_lhs => lhs; rw [← tan_arctan s, tan_eq_sin_div_cos]
    exact div_mul_cancel₀ _ hsc.ne'
  have hc : cos y = cos (arctan s) * cos x * (1 - s * tan x) := by
    rw [hy, cos_add, ← sx, ← ss]
    ring
  have hp := pos_of_mul_pos_right (hc ▸ hyc : 0 < cos (arctan s) * cos x * (1 - s * tan x))
    (mul_pos hsc hxc).le
  refine ⟨hp, ?_, ?_⟩
  · have hxt := mem_tan_interval hx (hxy.trans h)
    have hts : tan x * s < 1 := by rw [mul_comm]; exact sub_pos.mp hp
    have ha := arctan_add hts
    rw [arctan_tan hxt.1 hxt.2, ← hy] at ha
    rw [ha, tan_arctan, mul_comm s, div_mul_cancel₀ _ (sub_pos.mpr hts).ne']
  · rw [hc]
    ring

variable {ι J : Type*} [DecidableEq ι]

/-- Sum of incident angles. -/
def angle (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (i : ι) : ℝ :=
  ∑ j ∈ B, if i ∈ A j then arctan ‖z j‖ else 0

variable {A : J → Finset ι} {z : J → ℂ} {B C : Finset J} {i : ι}

theorem angle_nonneg (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (i : ι) :
    0 ≤ angle A z B i := by
  apply sum_nonneg
  intro j _
  split
  · exact arctan_nonneg.mpr (norm_nonneg _)
  · exact le_rfl

theorem angle_mono (z : J → ℂ) (i : ι) (h : C ⊆ B) : angle A z C i ≤ angle A z B i := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro j _ _
  split
  · exact arctan_nonneg.mpr (norm_nonneg _)
  · exact le_rfl

variable [DecidableEq J] {j : J}

theorem angle_erase (hj : j ∈ B) (hi : i ∈ A j) :
    angle A z B i = angle A z (B.erase j) i + arctan ‖z j‖ := by
  unfold angle
  rw [← sum_erase_add _ _ hj, ite_eq_left hi]

theorem angle_erase_of_notMem (hj : j ∈ B) (hi : i ∉ A j) :
    angle A z B i = angle A z (B.erase j) i := by
  unfold angle
  rw [← sum_erase_add _ _ hj, ite_eq_right hi, add_zero]

/-- At each site, removing *any* incident factor brings the angle to at most π/4. -/
def Trimmed (A : J → Finset ι) (z : J → ℂ) (B : Finset J) : Prop :=
  ∀ j ∈ B, ∀ i ∈ A j, angle A z (B.erase j) i ≤ π / 4

theorem Trimmed.subset (ht : Trimmed A z B) (h : C ⊆ B) : Trimmed A z C := by
  intro j hj i hi
  exact (angle_mono z i (erase_subset_erase j h)).trans (ht j (h hj) i hi)

theorem trimmed_of_angle (h : ∀ i, angle A z B i ≤ π / 4) : Trimmed A z B := by
  intro j _ i _
  exact (angle_mono z i (erase_subset j B)).trans (h i)

end FourierInference
