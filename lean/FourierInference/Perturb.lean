module

public import FourierInference.Core

/-!
# Stability under simultaneous perturbations

An exact multilinear expansion turns the packing bounds at one point
into a quantitative neighbourhood in all coordinates, even at equality
in the angular test. This also supplies the conditioning estimate for
rational interpolation at nearby points.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [DecidableEq J]
variable {A : J → Finset ι} {y z : J → ℂ} {B C D : Finset J} {j : J}
variable {p : J → ι → ℝ}

omit [DecidableEq J] in
theorem angle_le_of_norm_le (hy : ∀ j ∈ B, ‖y j‖ ≤ ‖z j‖) (i : ι) :
    angle A y B i ≤ angle A z B i := by
  apply sum_le_sum
  intro j hj
  by_cases hi : i ∈ A j
  · simpa only [hi, ↓reduceIte] using arctan_mono (hy j hj)
  · simp [hi]

theorem Trimmed.of_norm_le (ht : Trimmed A z B)
    (hy : ∀ j ∈ B, ‖y j‖ ≤ ‖z j‖) : Trimmed A y B := by
  intro j hj i hi
  exact (angle_le_of_norm_le (fun k hk => hy k (mem_of_mem_erase hk)) i).trans (ht j hj i hi)

/-- Deleting other labels or decreasing moduli can only reduce the column cost. -/
theorem columnBudget_mono (ht : Trimmed A z B) (hy : ∀ j ∈ B, ‖y j‖ ≤ ‖z j‖)
    (hC : C ⊆ B) (hj : j ∈ C) (hp : IsPacking A (B.erase j) (A j) (p j)) :
    columnBudget A y C p j ≤ columnBudget A z B p j := by
  have ha := ((ht.of_norm_le hy).subset hC) j hj
  have hn (i : ι) (hi : i ∈ A j) :=
    tan_budget_nonneg (angle_nonneg _ _ _ _) (ha i hi)
  have he := erase_subset_erase j hC
  refine mul_le_mul (hy j (hC hj)) ?_
    (prod_nonneg fun i hi => rpow_nonneg (hn i hi) _) (norm_nonneg _)
  apply prod_le_prod₀ (fun i hi => rpow_nonneg (hn i hi) _)
  intro i hi
  refine rpow_le_rpow (hn i hi) (strictMonoOn_tan.monotoneOn
    (mem_tan_interval (angle_nonneg _ _ _ _) (ha i hi))
    (mem_tan_interval (angle_nonneg _ _ _ _) (ht j (hC hj) i hi)) ?_) (hp.1 _)
  exact (angle_le_of_norm_le (fun k hk => hy k (hC (mem_of_mem_erase hk))) i).trans
    (angle_mono z i he)

variable [Fintype ι]

theorem weightEnumerator_add (A : J → Finset ι) (B : Finset J) (y w : J → ℂ) :
    weightEnumerator A (y + w) B =
      ∑ D ∈ B.powerset, (∏ j ∈ D, w j) * moment A y (B \ D) (syndrome A D) := by
  rw [weightEnumerator_eq_moment, moment_empty_label]
  unfold moment
  simp_rw [← mean_smul, ← mean_sum]
  congr 1
  funext σ
  have he (j : J) : 1 + (y + w) j * chi (A j) σ =
      w j * chi (A j) σ + (1 + y j * chi (A j) σ) := by
    rw [Pi.add_apply]
    ring
  simp_rw [he]
  rw [prod_add]
  apply sum_congr rfl
  intro T _
  rw [prod_mul_distrib, chi_syndrome, mul_assoc]

theorem deletion_product (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hy : ∀ j ∈ B, ‖y j‖ ≤ ‖z j‖) (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j))
    (hd : D ⊆ B) :
    (∏ j ∈ D, (1 - columnBudget A z B p j)) * ‖moment A y (B \ D) ∅‖ ≤
      ‖moment A y B ∅‖ := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    obtain ⟨hb, hd⟩ := insert_subset_iff.mp hd
    have hc : j ∈ B \ D := mem_sdiff.mpr ⟨hb, hj⟩
    have hs : B \ D ⊆ B := sdiff_subset
    have ht' := (ht.of_norm_le hy).subset hs
    have he := erase_subset_erase j hs
    have hl := partition_lower_step hc
      ((ht'.subset (erase_subset _ _)).packing (ht' j hc) (Subset.refl (A j))
        ((hp j hb).subset he (Subset.refl _)))
    rw [prod_insert hj, sdiff_insert, mul_comm (1 - _), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg ?_)) (ih hd)
    · refine le_trans ?_ hl
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact sub_le_sub_left (columnBudget_mono ht hy hs hc (hp j hb)) _
    · intro k hk
      exact sub_nonneg.mpr ((columnBudget_bounds ht (hd hk) (hp k (hd hk))).2.trans
        (hz k (hd hk)).le)

theorem syndrome_admissible (ht : Trimmed A z B) (hd : D ⊆ B) :
    ∀ i ∈ syndrome A D, angle A z (B \ D) i ≤ π / 4 := by
  intro i hi
  have hex : ∃ j ∈ D, i ∈ A j := by
    by_contra! h
    rw [mem_syndrome, rowWeight, filter_eq_empty_iff.mpr h, card_empty] at hi
    exact hi Even.zero
  obtain ⟨j, hj, hi⟩ := hex
  refine le_trans (angle_mono _ _ ?_) (ht j (hd hj) i hi)
  exact subset_erase.mpr ⟨sdiff_subset, fun h => (mem_sdiff.mp h).2 hj⟩

/-- Absolute estimate of every mixed coefficient at y, before summation. -/
theorem mixed_coefficient (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hy : ∀ j ∈ B, ‖y j‖ ≤ ‖z j‖) (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j))
    (hd : D ⊆ B) (w : J → ℂ) :
    ‖(∏ j ∈ D, w j) * moment A y (B \ D) (syndrome A D)‖ ≤
      (∏ j ∈ D, ‖w j‖ / (1 - columnBudget A z B p j)) * ‖weightEnumerator A y B‖ := by
  have hd' : 0 < ∏ j ∈ D, (1 - columnBudget A z B p j) := by
    apply prod_pos
    exact fun j hj => sub_pos.mpr
      ((columnBudget_bounds ht (hd hj) (hp j (hd hj))).2.trans_lt (hz j (hd hj)))
  have ht' := ht.of_norm_le hy
  have hc := (ht'.subset (sdiff_subset (t := D))).controlled.coarse
    (syndrome_admissible ht' hd)
  rw [norm_mul, norm_prod, prod_div_distrib, div_mul_eq_mul_div, mul_div_assoc,
    weightEnumerator_eq_moment]
  refine mul_le_mul_of_nonneg_left (hc.trans ?_) (prod_nonneg fun _ _ => norm_nonneg _)
  rw [le_div_iff₀ hd', mul_comm]
  exact deletion_product ht hz hy hp hd

omit [DecidableEq J] in
@[simp] theorem syndrome_empty (A : J → Finset ι) : syndrome A ∅ = ∅ := by
  ext i
  simp [rowWeight]

/-- Perturbation bound on the full product polydisk. -/
theorem simultaneous_perturbation (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hy : ∀ j ∈ B, ‖y j‖ ≤ ‖z j‖) (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j))
    (w : J → ℂ) :
    ‖weightEnumerator A (y + w) B / weightEnumerator A y B - 1‖ ≤
      (∏ j ∈ B, (1 + ‖w j‖ / (1 - columnBudget A z B p j))) - 1 := by
  have hn := weightEnumerator_ne_zero (ht.of_norm_le hy) (fun j hj => (hy j hj).trans_lt (hz j hj))
  have he : ∅ ∈ B.powerset := mem_powerset.mpr (empty_subset _)
  have he₁ := sum_erase_eq_sub (f := fun D =>
    (∏ j ∈ D, w j) * moment A y (B \ D) (syndrome A D)) he
  have he₂ := sum_erase_eq_sub (f := fun D =>
    ∏ j ∈ D, ‖w j‖ / (1 - columnBudget A z B p j)) he
  simp only [prod_empty, one_mul, sdiff_empty, syndrome_empty, ← weightEnumerator_eq_moment] at he₁ he₂
  rw [← div_self hn, ← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn),
      weightEnumerator_add, ← he₁, prod_one_add, ← he₂, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun D hD =>
    mixed_coefficient ht hz hy hp (mem_powerset.mp (mem_of_mem_erase hD)) w)

/-- A nonzero neighbourhood including points outside the original test. -/
theorem perturbed_ne_zero (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hy : ∀ j ∈ B, ‖y j‖ ≤ ‖z j‖) (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j))
    {w : J → ℂ}
    (hw : (∏ j ∈ B, (1 + ‖w j‖ / (1 - columnBudget A z B p j))) < 2) :
    weightEnumerator A (y + w) B ≠ 0 := by
  intro h
  have he := simultaneous_perturbation ht hz hy hp w
  rw [h, zero_div, zero_sub, norm_neg, norm_one] at he
  linarith

/-- Uniform ℓ¹ stability on the reduced system. -/
theorem core_perturbation (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hy : ∀ j ∈ B, ‖y j‖ ≤ ‖z j‖)
    (hc : ∀ j ∈ B, ∃ i ∈ A j, 3 ≤ (B.filter (fun k => i ∈ A k)).card) (w : J → ℂ) :
    ‖weightEnumerator A (y + w) B / weightEnumerator A y B - 1‖ ≤
      exp (2 * ∑ j ∈ B, ‖w j‖) - 1 := by
  obtain ⟨p,hp,hd,_⟩ := core_budget ht hc
  refine (simultaneous_perturbation ht hz hy hp w).trans (sub_le_sub ?_ le_rfl)
  rw [mul_sum, exp_sum]
  have hh (j : J) (hj : j ∈ B) : 1/2 ≤ 1 - columnBudget A z B p j := by
    nlinarith [hd j hj, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply prod_le_prod₀
  · intro j hj
    exact add_nonneg zero_le_one (div_nonneg (norm_nonneg _) (by linarith [hh j hj]))
  intro j hj
  refine le_trans ?_ (add_one_le_exp (2 * ‖w j‖))
  rw [add_comm]
  apply add_le_add_left
  rw [div_le_iff₀ (by linarith [hh j hj] : 0 < 1 - columnBudget A z B p j)]
  nlinarith [mul_le_mul_of_nonneg_left (hh j hj) (norm_nonneg (w j))]

end FourierInference
