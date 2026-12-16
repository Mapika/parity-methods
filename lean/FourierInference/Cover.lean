module

public import FourierInference.Deletion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A fractional cover improvement

For nonnegative site weights whose sum on each support is at least one, charge
each cosine to its weight. At each insertion, the best available ratio controls
the product of all weighted ratios. Keeping the exact angular identity also
saves one factor of cos (arctan ‖z‖) for each column.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*}

/-- A fractional vertex cover of the supports of the active factors. -/
def IsCover (A : J → Finset ι) (B : Finset J) (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ j ∈ B, 1 ≤ ∑ i ∈ A j, p i

variable {A : J → Finset ι} {B : Finset J} {p : ι → ℝ}

theorem IsCover.nonempty (hp : IsCover A B p) {j : J} (hj : j ∈ B) :
    (A j).Nonempty := by
  by_contra! h
  have := hp.2 j hj
  norm_num [h] at this

theorem IsCover.subset (hp : IsCover A B p) {C : Finset J} (h : C ⊆ B) : IsCover A C p :=
  ⟨hp.1, fun j hj => hp.2 j (h hj)⟩

theorem cover_one (hne : ∀ j ∈ B, (A j).Nonempty) : IsCover A B (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  intro j hj
  simpa using (show (1 : ℝ) ≤ ((A j).card : ℝ) by exact_mod_cast (hne j hj).card_pos)

variable [Fintype ι] [DecidableEq ι]

private theorem weighted_step {S : Finset ι} {f g : ι → ℝ} {d : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : 1 ≤ ∑ i ∈ S, p i) (hd : 0 < d) (hd' : d ≤ 1)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hin : ∀ i ∈ S, f i ≤ d * g i) (hout : ∀ i ∉ S, f i = g i) :
    ∏ i, f i ^ p i ≤ d * ∏ i, g i ^ p i := by
  calc
    _ ≤ ∏ i, (if i ∈ S then d ^ p i else 1) * g i ^ p i := by
      apply prod_le_prod₀ (fun i _ => rpow_nonneg (hf i) _)
      intro i _
      split
      next h =>
        rw [← Real.mul_rpow hd.le (hg i)]
        exact rpow_le_rpow (hf i) (hin i h) (hp i)
      next h => rw [hout i h, one_mul]
    _ = d ^ (∑ i ∈ S, p i) * ∏ i, g i ^ p i := by
      rw [prod_mul_distrib, ← prod_filter, rpow_sum_of_pos hd]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_self_of_le_one hd.le hd' hs)
      (prod_nonneg fun i _ => rpow_nonneg (hg i) _)

variable [DecidableEq J] {z : J → ℂ}

/-- Fractional cover bound with the exact normalisation of each linear factor. -/
theorem partition_cover (hp : IsCover A B p) (h : ∀ i, angle A z B i ≤ π / 4) :
    ∏ i, cos (angle A z B i) ^ p i ≤ (∏ j ∈ B, cos (arctan ‖z j‖)) * ‖moment A z B ∅‖ := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp [angle]
    have h' (l : ι) : angle A z (B.erase j) l ≤ π / 4 :=
      (angle_mono z l (erase_subset j B)).trans (h l)
    have hind := ih _ (erase_ssubset hj) (hp.subset (erase_subset j B)) h'
    obtain ⟨i, hi, hmin⟩ := exists_min_image (A j)
      (fun l => tan (angle A z (B.erase j) l)) (hp.nonempty hj)
    let e := 1 - ‖z j‖ * tan (angle A z (B.erase j) i)
    let d := cos (arctan ‖z j‖) * e
    have hc := (trimmed_of_angle h').controlled
    have hden := partition_lower_step hj (hc (A j) (fun l _ => h' l) i hi)
    have hstep (l : ι) (hl : l ∈ A j) :=
      angle_step (angle_nonneg _ _ _ _) (norm_nonneg _) (angle_erase hj hl) (h l)
    have he : 0 < e := (hstep i hi).1
    have hd : 0 < d := mul_pos (cos_arctan_pos _) he
    have hd' : d ≤ 1 := by
      refine (mul_le_of_le_one_left he.le (cos_le_one _)).trans ?_
      exact sub_le_self _ (mul_nonneg (norm_nonneg _)
        (tan_budget_nonneg (angle_nonneg _ _ _ _) (h' i)))
    have hin (l : ι) (hl : l ∈ A j) :
        cos (angle A z B l) ≤ d * cos (angle A z (B.erase j) l) := by
      rw [(hstep l hl).2.2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left (hmin l hl) (norm_nonneg _)) _)
        (cos_arctan_pos _).le) (cos_budget_pos (angle_nonneg _ _ _ _) (h' l)).le
    have hout (l : ι) (hl : l ∉ A j) :
        cos (angle A z B l) = cos (angle A z (B.erase j) l) := by rw [angle_erase_of_notMem hj hl]
    refine le_trans (weighted_step hp.1 (hp.2 j hj) hd hd'
      (fun l => (cos_budget_pos (angle_nonneg _ _ _ _) (h l)).le)
      (fun l => (cos_budget_pos (angle_nonneg _ _ _ _) (h' l)).le) hin hout) ?_
    refine (mul_le_mul_of_nonneg_left hind hd.le).trans ?_
    rw [← mul_prod_erase B (fun k => cos (arctan ‖z k‖)) hj]
    unfold d
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left hden
      (mul_pos (cos_arctan_pos _) (prod_pos fun _ _ => cos_arctan_pos _)).le

/-- Drop the linear-factor normalisation to obtain a bound stable under limits. -/
theorem partition_lower_cover (hp : IsCover A B p) (h : ∀ i, angle A z B i ≤ π / 4) :
    ∏ i, cos (angle A z B i) ^ p i ≤ ‖moment A z B ∅‖ := by
  refine (partition_cover hp h).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact prod_le_one₀ (fun _ _ => (cos_arctan_pos _).le) fun _ _ => cos_le_one _

/-- The all-sites cosine product in the original deletion proof. -/
theorem partition_lower (hne : ∀ j ∈ B, (A j).Nonempty)
    (h : ∀ i, angle A z B i ≤ π / 4) :
    ∏ i, cos (angle A z B i) ≤ ‖moment A z B ∅‖ := by
  simpa using partition_lower_cover (cover_one hne) h

end FourierInference
