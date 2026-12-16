module

public import FourierInference.Draw
public import FourierInference.Boundary

/-!
# Sampling by deletion

One finite random draw generates the Taylor polynomial of a response
through any order. Normalization uses the fractional packing theorem.
Applying the same construction at the outermost column and dividing by
the degree gives a bounded estimator of a truncated logarithm.
-/

open Filter Finset Real
open scoped Topology symmDiff

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
variable {A : J → Finset ι} {z y : J → ℂ} {B : Finset J} {S : Finset ι}

/-- The feedback branch needs one less column in its first call and one
less degree in the second. Real radii can dominate complex activities. -/
theorem draw_rule (A : J → Finset ι) (hy : ∀ j, ‖y j‖ ≤ ‖z j‖) :
    DeletionRule A z (fun B S c => Drawable (B.card+1) c
      (response A (fun j t => t * y j) B S)) := by
  let w (j : J) (t : ℂ) := t * y j
  have hw (j : J) : AnalyticAt ℂ (w j) 0 := analyticAt_id.fun_mul analyticAt_const
  have hw₀ (j : J) : w j 0 = 0 := by simp [w]
  refine ⟨fun ha hab h => h.weaken ha hab, ?_, ?_, ?_⟩
  · intro B
    apply Drawable.one
    filter_upwards [eventually_moment_ne A B hw hw₀] with t h
    exact div_self h
  · intro B S i p hi hu _
    have he : response A w B S = fun _ => 0 := by
      funext t
      rw [response, ratio, moment_untouched hi hu, zero_div]
    exact he.symm ▸ Drawable.zero _ _
  · intro B j S u c a b hj hu hc ha hb hd hsmall dv dg dh hab
    have hc' : (B.erase j).card + 1 = B.card := card_erase_add_one hj
    rw [hc'] at dv dg dh
    exact drawable_feedback (analytic_response _ _ _ hw hw₀)
      (analytic_response _ _ _ hw hw₀) (analytic_response _ _ _ hw hw₀)
      (analytic_response _ _ _ hw hw₀) (response_erase hj hw hw₀)
      ha hb hu hc (hy j) hd hab (workCap_step hsmall _) dg dh dv

theorem drawable_response (ht : Trimmed A z B) (hy : ∀ j, ‖y j‖ ≤ ‖z j‖)
    (hS : ∀ i ∈ S, angle A z B i ≤ π / 4) {p : ι → ℝ} (hp : IsPacking A B S p) :
    Drawable (B.card+1) (∏ i ∈ S, tan (angle A z B i) ^ p i)
      (response A (fun j t => t * y j) B S) :=
  (draw_rule A hy).packing ht hS (Subset.refl _) hp

variable {p : J → ι → ℝ} {j : J}

/-- Cap on a single estimator of a column of the log derivative. -/
def drawBudget (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (p : J → ι → ℝ) (j : J) :=
  columnBudget A z B p j / (1 - columnBudget A z B p j)

theorem drawable_contribution (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hy : ∀ j, ‖y j‖ ≤ ‖z j‖) (hj : j ∈ B) (hp : IsPacking A (B.erase j) (A j) (p j)) :
    DrawsWithin (B.card+1) (drawBudget A z B p j) (contribution A y B j)
      ((1 + workCap B.card) / (1 - columnBudget A z B p j)) := by
  let v := response A (fun j t => t * y j) (B.erase j) (A j)
  let u := ∏ i ∈ A j, tan (angle A z (B.erase j) i) ^ p j i
  have hu : 0 ≤ u := prod_nonneg fun i hi =>
    rpow_nonneg (tan_budget_nonneg (angle_nonneg _ _ _ _) (ht j hj i hi)) _
  have dv := drawable_response (ht.subset (erase_subset j B)) hy (ht j hj) hp
  rw [card_erase_add_one hj] at dv
  have hv : AnalyticAt ℂ v 0 := analytic_response _ _ _
    (fun _ => analyticAt_id.fun_mul analyticAt_const) (fun _ => by simp)
  have hd : 0 < 1 - ‖z j‖ * u := sub_pos.mpr
    ((columnBudget_bounds ht hj hp).2.trans_lt (hz j hj))
  obtain ⟨hf, he⟩ := contribution_erase (A := A) y hj
  refine drawable_feedback (g := fun _ => 0) analyticAt_const hv hv hf ?_ le_rfl hu hu
    (div_nonneg (columnBudget_bounds ht hj hp).1 hd.le) (hy j) hd ?_ ?_
    (Drawable.zero _ _) dv dv
  · simpa only [zero_add] using he
  · change 0 + ‖z j‖ * u ≤ (1 - ‖z j‖ * u) * (‖z j‖ * u / (1 - ‖z j‖ * u))
    rw [zero_add, mul_div_cancel₀ _ hd.ne']
  · change 1 + workCap B.card ≤ (1 - ‖z j‖ * u) *
      ((1 + workCap B.card) / (1 - ‖z j‖ * u))
    rw [mul_div_cancel₀ _ hd.ne']


/-- The factor 1/n integrates t L'(t). At degree zero Lean's division
convention gives zero, the correct contribution to the logarithm. -/
theorem draw_mean {K : ℕ} {L : ℂ → ℂ} (hL : IsLogBranch (radial A y B) L)
    (ht : Trimmed A y B) (hy : ∀ j ∈ B, ‖y j‖ < 1)
    {c : J → ℝ} {T : J → Lottery}
    (hT : ∀ j ∈ B, (T j).Generates K (B.card+1) (c j) (contribution A y B j))
    (q : ℂ) :
    ∑ j ∈ B, (c j : ℂ) * Lottery.mean (fun n => q ^ n / n) (T j) =
      truncation L K q := by
  calc
    _ = ∑ j ∈ B, ∑ n ∈ range (K+1),
        coeff (contribution A y B j) n * (q ^ n / (n : ℂ)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [(hT j hj).safe.mean_eq, mul_sum]
      exact sum_congr rfl fun n hn => by
        rw [← mul_assoc, (hT j hj).exact_coeff n (Nat.le_of_lt_succ (mem_range.mp hn))]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_mul]
      by_cases hn : 0 < n
      · rw [← hL.weighted_coeff ht hy n hn]
        have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
      · simp [Nat.eq_zero_of_not_pos hn, coeff, hL.zero]

/-- End to end from the angular hypothesis to finite decision trees, their
worst-case work and the difference between their mean and the logarithm.
This is a bias bound. It does not assert concentration of an empirical mean. -/
theorem draw_log_certificate (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j))
    {w : J → ι → ℝ} (hw : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (w j)) :
    ∃ L, IsLogBranch (radial A z B) L ∧ ∀ K, ∃ T : J → Lottery,
      (∀ j ∈ B, (T j).Generates K (B.card+1) (drawBudget A z B p j)
        (contribution A z B j)) ∧ ∀ q : ℂ, ‖q‖ ≤ 1 →
      Complex.exp (L q) = radial A z B q ∧
      ‖L q - ∑ j ∈ B, (drawBudget A z B p j : ℂ) *
        Lottery.mean (fun n => q ^ n / n) (T j)‖ ≤ ∑ j ∈ B,
        passageBound (columnBudget A z B p j) ‖q‖ K ⌈∑ i ∈ A j, w j i⌉₊ := by
  obtain ⟨L, hL, h⟩ := boundary_log_certificate ht hz hp hw
  refine ⟨L, hL, fun K => ?_⟩
  have ex (j : J) : ∃ t : Lottery, j ∈ B → t.Generates K (B.card+1)
      (drawBudget A z B p j) (contribution A z B j) := by
    by_cases hj : j ∈ B
    · obtain ⟨t, h', _⟩ := drawable_contribution ht hz (y := z) (fun _ => le_rfl) hj (hp j hj) K
      exact ⟨t, fun _ => h'⟩
    · exact ⟨.zero, fun hj' => False.elim (hj hj')⟩
  choose T hT using ex
  refine ⟨T, hT, fun q hq => ⟨(h q hq).1, ?_⟩⟩
  rw [draw_mean hL ht hz hT]
  exact (h q hq).2 K

end FourierInference
