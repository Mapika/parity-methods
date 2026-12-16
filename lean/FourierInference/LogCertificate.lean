module

public import FourierInference.LogSeries
public import FourierInference.Parity
public import FourierInference.Packing

/-!
# An activity-sensitive log certificate

Apply the fractional packing theorem after deleting each column. The resulting
sum of column budgets replaces the degree bound in the geometric remainder.
-/

open Finset Metric Real

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [Fintype ι]
variable (A : J → Finset ι) (z : J → ℂ) (B : Finset J)

/-- Weight enumerator on a complex line. The final evaluation will be at
a point q strictly inside the unit disk. -/
def radial (t : ℂ) : ℂ := weightEnumerator A (fun j => t * z j) B

theorem radial_eq (t : ℂ) : radial A z B t = moment A (fun j => t * z j) B ∅ :=
  weightEnumerator_eq_moment _ _ _

@[simp] theorem radial_zero : radial A z B 0 = 1 := by
  rw [radial_eq, moment_empty_label]
  simp

theorem differentiable_moment (S : Finset ι) :
    Differentiable ℂ (fun t => moment A (fun j => t * z j) B S) := by
  unfold moment mean
  fun_prop

theorem differentiable_radial : Differentiable ℂ (radial A z B) := by
  rw [show radial A z B = _ from funext (radial_eq A z B)]
  exact differentiable_moment A z B ∅

variable [DecidableEq J]

/-- Contribution of one column to the logarithmic derivative. -/
def contribution (j : J) (t : ℂ) : ℂ :=
  t * z j * moment A (fun k => t * z k) (B.erase j) (A j) / radial A z B t

theorem deriv_radial (t : ℂ) :
    deriv (radial A z B) t =
      ∑ j ∈ B, z j * moment A (fun k => t * z k) (B.erase j) (A j) := by
  let f (σ : ι → Bool) (j : J) (x : ℂ) := 1 + x * z j * chi (A j) σ
  have hf (σ : ι → Bool) (j : J) (_ : j ∈ B) :
      HasDerivAt (f σ j) (z j * chi (A j) σ) t := by
    simpa [f] using (((hasDerivAt_id' t).mul_const (z j)).mul_const
      (chi (A j) σ)).const_add 1
  have h := (HasDerivAt.fun_sum (u := univ)
    (fun σ _ => HasDerivAt.fun_finsetProd (hf σ))).div_const ((2 : ℂ) ^ Fintype.card ι)
  have he : radial A z B = fun x => (∑ σ, ∏ j ∈ B, f σ j x) / 2 ^ Fintype.card ι := by
    funext x
    rw [radial_eq, moment_empty_label]
    rfl
  rw [he, h.deriv, sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  unfold moment mean
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro σ _
  unfold f
  rw [smul_eq_mul]
  ring

theorem sum_contribution (t : ℂ) :
    t * (deriv (radial A z B) t / radial A z B t) = ∑ j ∈ B, contribution A z B j t := by
  rw [deriv_radial, Finset.sum_div, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [contribution, ← mul_div_assoc, ← mul_assoc]

omit [Fintype ι] [DecidableEq J] in
theorem scaled_angle_le {t : ℂ} (ht : ‖t‖ ≤ 1) (i : ι) :
    angle A (fun j => t * z j) B i ≤ angle A z B i := by
  apply sum_le_sum
  intro j _
  by_cases hi : i ∈ A j
  · simp only [hi, ↓reduceIte, norm_mul]
    exact arctan_mono (mul_le_of_le_one_left (norm_nonneg _) ht)
  · simp [hi]

/-- At each column the packing is chosen on its row support after deletion. -/
def columnBudget (p : J → ι → ℝ) (j : J) : ℝ :=
  ‖z j‖ * ∏ i ∈ A j, tan (angle A z (B.erase j) i) ^ p j i

variable {A z B} {p : J → ι → ℝ} {j : J}

theorem Trimmed.radial_ne_zero (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    {t : ℂ} (h : ‖t‖ ≤ 1) : radial A z B t ≠ 0 := by
  have ht' : Trimmed A (fun j => t * z j) B := by
    intro j hj i hi
    exact (scaled_angle_le A z _ h i).trans (ht j hj i hi)
  apply weightEnumerator_ne_zero ht'
  intro j hj
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt (hz j hj)

omit [Fintype ι] in
theorem columnBudget_bounds (ht : Trimmed A z B) (hj : j ∈ B)
    (hp : IsPacking A (B.erase j) (A j) (p j)) :
    0 ≤ columnBudget A z B p j ∧ columnBudget A z B p j ≤ ‖z j‖ := by
  have hn (i : ι) (hi : i ∈ A j) :=
    tan_budget_nonneg (angle_nonneg _ _ _ _) (ht j hj i hi)
  have hc (i : ι) (hi : i ∈ A j) := rpow_nonneg (hn i hi) (p j i)
  refine ⟨mul_nonneg (norm_nonneg _) (prod_nonneg hc), ?_⟩
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact prod_le_one₀ hc fun i hi => rpow_le_one (hn i hi)
    (tan_budget_le_one (angle_nonneg _ _ _ _) (ht j hj i hi)) (hp.1 i)

theorem contribution_disk (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1) (hj : j ∈ B)
    (hp : IsPacking A (B.erase j) (A j) (p j)) {t : ℂ} (h : ‖t‖ = 1) :
    ‖contribution A z B j t‖ ≤ columnBudget A z B p j * ‖1 - contribution A z B j t‖ := by
  let z' (k : J) := t * z k
  have ha (C : Finset J) (i : ι) : angle A z' C i = angle A z C i := by
    simp [angle, z', h]
  have ht' : Trimmed A z' B := by
    intro k hk i hi
    rw [ha]
    exact ht k hk i hi
  have hpack := (ht'.subset (erase_subset j B)).packing (ht' j hj)
    (Subset.refl (A j)) hp
  simp_rw [ha] at hpack
  have he : 1 - contribution A z B j t = moment A z' (B.erase j) ∅ / radial A z B t := by
    have hn := ht.radial_ne_zero hz h.le
    rw [contribution, ← div_self hn, ← sub_div]
    congr 1
    rw [radial_eq, partition_erase hj, add_sub_cancel_right]
  rw [he, contribution, norm_div, norm_div, ← mul_div_assoc, norm_mul, norm_mul, h, one_mul,
    columnBudget, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpack (norm_nonneg _))
    (norm_nonneg _)

theorem differentiableOn_contribution (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (j : J) : DifferentiableOn ℂ (contribution A z B j) (closedBall 0 1) := by
  refine DifferentiableOn.div ?_ (differentiable_radial A z B).differentiableOn ?_
  · exact ((differentiable_id.mul_const _).mul
      (differentiable_moment A z (B.erase j) (A j))).differentiableOn
  · exact fun _ h => ht.radial_ne_zero hz (by simpa [mem_closedBall] using h)

/-- The certified approximation. The bound is valid for one analytic branch
simultaneously for all evaluation points and all orders. -/
theorem log_certificate (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j)) :
    ∃ L, IsLogBranch (radial A z B) L ∧ ∀ q : ℂ, ‖q‖ < 1 → ∀ K : ℕ,
      ‖L q - truncation L K q‖ ≤ tailBound (∑ j ∈ B, columnBudget A z B p j) ‖q‖ K := by
  have hn (t : ℂ) (h : t ∈ closedBall (0 : ℂ) 1) : radial A z B t ≠ 0 :=
    ht.radial_ne_zero hz (by simpa [mem_closedBall] using h)
  obtain ⟨L, hL⟩ := exists_logBranch (differentiable_radial A z B) (radial_zero _ _ _)
    (fun t h => hn t (ball_subset_closedBall h))
  refine ⟨L, hL, ?_⟩
  intro q hq K
  apply truncation_error hL.differentiableOn _ hq
  intro n hn'
  refine hL.column_budget (fun t _ => sum_contribution A z B t) ?_ ?_ ?_ ?_ hn'
  · exact fun j _ => differentiableOn_contribution ht hz j
  · intro j _
    simp [contribution]
  · intro j hj
    obtain ⟨h₁, h₂⟩ := columnBudget_bounds ht hj (hp j hj)
    exact ⟨h₁, h₂.trans (hz j hj).le⟩
  · intro j hj t h
    exact contribution_disk ht hz hj (hp j hj) (by simpa [mem_sphere] using h)

end FourierInference
