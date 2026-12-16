module

public import FourierInference.Wiener
public import FourierInference.ActiveRow

/-!
# Absolute convergence of the deletion expansion

Activity j may be any analytic germ with zero constant term. Its sum of
absolute coefficients through the order in question must fit the given
budget. Even the radial special case bounds the sum of absolute coefficients
of a moment ratio, a stronger statement than a uniform bound on the disk.
-/

open Filter Finset Real
open scoped Topology symmDiff

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
variable {A : J → Finset ι} {z : J → ℂ} {B : Finset J} {S : Finset ι}
variable {w : J → ℂ → ℂ}

/-- The normalized shifted numerator along an analytic activity path. -/
def response (A : J → Finset ι) (w : J → ℂ → ℂ) (B : Finset J) (S : Finset ι) (t : ℂ) :=
  ratio A (fun j => w j t) B S

omit [DecidableEq J] in
theorem analytic_moment (hw : ∀ j, AnalyticAt ℂ (w j) 0) :
    AnalyticAt ℂ (fun t => moment A (fun j => w j t) B S) 0 := by
  unfold moment mean
  refine AnalyticAt.fun_div (analyticAt_fun_sum _ ?_) analyticAt_const (by simp)
  intro σ _
  refine analyticAt_const.fun_mul (analyticAt_fun_prod _ ?_)
  intro j _
  exact analyticAt_const.fun_add ((hw j).fun_mul analyticAt_const)

omit [DecidableEq J] in
theorem moment_zero_weight (hw₀ : ∀ j, w j 0 = 0) :
    moment A (fun j => w j 0) B ∅ = 1 := by simp [moment_empty_label, hw₀]

omit [DecidableEq J] in
theorem analytic_response (A : J → Finset ι) (B : Finset J) (S : Finset ι)
    (hw : ∀ j, AnalyticAt ℂ (w j) 0) (hw₀ : ∀ j, w j 0 = 0) :
    AnalyticAt ℂ (response A w B S) 0 :=
  (analytic_moment hw).fun_div (analytic_moment hw)
    ((moment_zero_weight hw₀).trans_ne one_ne_zero)

omit [DecidableEq J] in
theorem eventually_moment_ne (A : J → Finset ι) (B : Finset J)
    (hw : ∀ j, AnalyticAt ℂ (w j) 0) (hw₀ : ∀ j, w j 0 = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), moment A (fun j => w j t) B ∅ ≠ 0 :=
  (analytic_moment hw).continuousAt.eventually_ne
    ((moment_zero_weight hw₀).trans_ne one_ne_zero)

theorem response_erase {j : J} (hj : j ∈ B)
    (hw : ∀ j, AnalyticAt ℂ (w j) 0) (hw₀ : ∀ j, w j 0 = 0) :
    response A w B S =ᶠ[𝓝 0] fun t =>
      response A w (B.erase j) S t + w j t * response A w (B.erase j) (S ∆ A j) t -
        w j t * response A w (B.erase j) (A j) t * response A w B S t := by
  filter_upwards [eventually_moment_ne A B hw hw₀,
    eventually_moment_ne A (B.erase j) hw hw₀] with t h h'
  unfold response ratio
  rw [eq_sub_iff_add_eq, ← one_add_mul, ← mul_div_assoc (w j t), ← mul_div_assoc (w j t),
    ← add_div, ← moment_erase hj, ← div_self h', ← add_div, ← partition_erase hj]
  field_simp

/-- The deletion proof works in the truncated Wiener norm with D = 1. -/
theorem mass_hasDeletion (A : J → Finset ι) {K : ℕ}
    (hw : ∀ j, AnalyticAt ℂ (w j) 0) (hw₀ : ∀ j, w j 0 = 0)
    (hb : ∀ j, mass K (w j) ≤ ‖z j‖) :
    HasDeletion A z (fun B S => mass K (response A w B S)) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, ?_, ?_, ?_⟩
  · intro B
    have he : response A w B ∅ =ᶠ[𝓝 0] fun _ => 1 := by
      filter_upwards [eventually_moment_ne A B hw hw₀] with t h
      exact div_self h
    rw [mass_congr K he, mass_const, norm_one]
  · intro B S i hi hu
    have he : response A w B S = fun _ => 0 := by
      funext t
      rw [response, ratio, moment_untouched hi hu, zero_div]
    rw [he, mass_const, norm_zero]
  · intro B j S u p hj _ hpos hu h
    rw [mul_one] at h hu ⊢
    have ha (T : Finset ι) := analytic_response A (B.erase j) T hw hw₀
    have hmul (T : Finset ι) :
        mass K (fun t => w j t * response A w (B.erase j) T t) ≤
          ‖z j‖ * mass K (response A w (B.erase j) T) :=
      (mass_mul K (hw j) (ha T)).trans
        (mul_le_mul_of_nonneg_right (hb j) (mass_nonneg _ _))
    apply le_of_mul_le_mul_left _ hpos
    refine le_trans (mass_solve (analytic_response A B S hw hw₀)
      ((ha S).fun_add ((hw j).fun_mul (ha (S ∆ A j))))
      ((hw j).fun_mul (ha (A j))) (response_erase hj hw hw₀)
      ((hmul (A j)).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))) ?_
    exact (mass_add K (ha S) ((hw j).fun_mul (ha (S ∆ A j)))).trans
      ((add_le_add le_rfl (hmul (S ∆ A j))).trans h)

/-- The absolute coefficient bound along arbitrary admissible analytic paths. -/
theorem response_mass {K : ℕ} {p : ι → ℝ} (ht : Trimmed A z B)
    (hS : ∀ i ∈ S, angle A z B i ≤ π / 4) (hp : IsPacking A B S p)
    (hw : ∀ j, AnalyticAt ℂ (w j) 0) (hw₀ : ∀ j, w j 0 = 0)
    (hb : ∀ j, mass K (w j) ≤ ‖z j‖) :
    mass K (response A w B S) ≤ ∏ i ∈ S, tan (angle A z B i) ^ p i := by
  simpa only [mul_one] using
    (mass_hasDeletion A hw hw₀ hb).rule.packing ht hS (Subset.refl _) hp

/-- On a radial line the estimate is uniform through every Taylor order. -/
theorem response_summable {p : ι → ℝ} (ht : Trimmed A z B)
    (hS : ∀ i ∈ S, angle A z B i ≤ π / 4) (hp : IsPacking A B S p) :
    let f := response A (fun j t => t * z j) B S
    Summable (fun n => ‖coeff f n‖) ∧
      ∑' n, ‖coeff f n‖ ≤ ∏ i ∈ S, tan (angle A z B i) ^ p i :=
  mass_sum_bound fun K => response_mass ht hS hp
    (fun j => analyticAt_id.fun_mul analyticAt_const) (by simp) (fun j => mass_linear K _)

variable {p : J → ι → ℝ} {j : J}

theorem contribution_erase (z : J → ℂ) (hj : j ∈ B) :
    let f := contribution A z B j
    let U := fun t => t * z j * response A (fun k a => a * z k) (B.erase j) (A j) t
    AnalyticAt ℂ f 0 ∧ (f =ᶠ[𝓝 0] fun t => U t - U t * f t) := by
  let w (k : J) (t : ℂ) := t * z k
  let U (t : ℂ) := w j t * response A w (B.erase j) (A j) t
  let f := contribution A z B j
  have hw (k : J) : AnalyticAt ℂ (w k) 0 := analyticAt_id.fun_mul analyticAt_const
  have hw₀ (k : J) : w k 0 = 0 := by simp [w]
  have he : f =ᶠ[𝓝 0] fun t => U t - U t * f t := by
    filter_upwards [eventually_moment_ne A B hw hw₀,
      eventually_moment_ne A (B.erase j) hw hw₀] with t hn hn'
    have h : radial A z B t ≠ 0 := by rw [radial_eq]; exact hn
    have hh : 1 - f t = moment A (fun k => w k t) (B.erase j) ∅ / radial A z B t := by
      unfold f contribution
      rw [← div_self h, ← sub_div]
      congr 1
      rw [radial_eq, partition_erase hj, add_sub_cancel_right]
    rw [← mul_one_sub, hh]
    change w j t * moment A (fun k => w k t) (B.erase j) (A j) / radial A z B t =
      (w j t * (moment A (fun k => w k t) (B.erase j) (A j) /
        moment A (fun k => w k t) (B.erase j) ∅)) * _
    field_simp
  have hf : AnalyticAt ℂ f 0 := by
    refine AnalyticAt.fun_div ((hw j).fun_mul (analytic_moment hw))
      ((differentiable_radial A z B).analyticAt _) ?_
    simp
  exact ⟨hf, he⟩

/-- Separating one column gives f = U - U f near zero, with U a deleted
response charged to the packing budget. -/
theorem contribution_series (ht : Trimmed A z B) (hj : j ∈ B)
    (hp : IsPacking A (B.erase j) (A j) (p j)) :
    let f := contribution A z B j
    ∃ U : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ U 0 ∧
      (f =ᶠ[𝓝 0] fun t => U t - U t * f t) ∧ (∀ K, mass K U ≤ columnBudget A z B p j) := by
  dsimp only
  let w (k : J) (t : ℂ) := t * z k
  let U (t : ℂ) := w j t * response A w (B.erase j) (A j) t
  let f := contribution A z B j
  let δ := columnBudget A z B p j
  have hw (k : J) : AnalyticAt ℂ (w k) 0 := analyticAt_id.fun_mul analyticAt_const
  have hw₀ (k : J) : w k 0 = 0 := by simp [w]
  have hU : AnalyticAt ℂ U 0 :=
    (hw j).fun_mul (analytic_response _ _ _ hw hw₀)
  obtain ⟨hf, he⟩ := contribution_erase (A := A) z hj
  refine ⟨U, hf, hU, he, ?_⟩
  intro K
  exact
    (mass_mul K (hw j) (analytic_response _ _ _ hw hw₀)).trans
      (mul_le_mul (mass_linear _ _)
        (response_mass (ht.subset (erase_subset j B)) (ht j hj) hp hw hw₀
          (fun k => mass_linear K _)) (mass_nonneg _ _) (norm_nonneg _))

/-- Sum of the absolute coefficients of column j of t L'(t). -/
theorem contribution_mass (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hj : j ∈ B) (hp : IsPacking A (B.erase j) (A j) (p j)) (K : ℕ) :
    mass K (contribution A z B j) ≤ columnBudget A z B p j / (1 - columnBudget A z B p j) := by
  obtain ⟨U, hf, hU, he, h⟩ := contribution_series ht hj hp
  have hd := sub_pos.mpr ((columnBudget_bounds ht hj hp).2.trans_lt (hz j hj))
  rw [le_div_iff₀ hd, mul_comm]
  exact (mass_solve hf hU hU he (h K)).trans (h K)

end FourierInference
