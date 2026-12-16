module

public import FourierInference.Sampling

/-!
# A uniform bound after removing rows of width one and two

A residual column entering a check with two other variables is cheap even
when its own activity is arbitrarily close to one. The bound is attained
by a triple at equal activity tan(π/8).
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference

theorem triple_cap {x s : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 4) (hs : 0 ≤ s)
    (h : x + 2 * arctan s ≤ π / 2) : s * tan x ≤ √2 - 1 := by
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr' : 0 < √2 - 1 := by nlinarith [sqrt_nonneg (2 : ℝ)]
  by_cases hs' : s ≤ √2 - 1
  · exact (mul_le_of_le_one_right hs (tan_budget_le_one hx hx')).trans hs'
  have hs₀ : 0 < s := hr'.trans (lt_of_not_ge hs')
  have ha := arctan_pos.mpr hs₀
  have hu : tan x ≤ tan (π / 2 - 2 * arctan s) :=
    strictMonoOn_tan.monotoneOn (mem_tan_interval hx hx')
      ⟨by linarith [pi_pos], by linarith⟩ (by linarith)
  rw [tan_pi_div_two_sub, tan_two_mul, tan_arctan, inv_div] at hu
  have h' := (le_div_iff₀ (by positivity : 0 < 2 * s)).mp hu
  nlinarith [sq_nonneg (s - (√2 - 1)), mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs')) hr'.le]

variable {ι J : Type*} [DecidableEq ι] [DecidableEq J]
variable {A : J → Finset ι} {z : J → ℂ} {B : Finset J} {j : J} {i : ι}

/-- Remove each of two different neighbours in turn, then add the two
trimmed inequalities. No assumption on the other checks is used. -/
theorem trimmed_triple (ht : Trimmed A z B) (hj : j ∈ B) (hi : i ∈ A j)
    (h : 3 ≤ (B.filter (fun k => i ∈ A k)).card) :
    ‖z j‖ * tan (angle A z (B.erase j) i) ≤ √2 - 1 := by
  apply triple_cap (angle_nonneg _ _ _ _) (ht j hj i hi) (norm_nonneg _)
  have h' : 1 < ((B.erase j).filter (fun k => i ∈ A k)).card := by
    rw [filter_erase]
    have := card_erase_add_one (s := B.filter (fun k => i ∈ A k)) (mem_filter.mpr ⟨hj, hi⟩)
    omega
  obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.mp h'
  obtain ⟨hk, hik⟩ := mem_filter.mp hk
  obtain ⟨hl, hil⟩ := mem_filter.mp hl
  have hk' := mem_of_mem_erase hk
  have hl' := mem_of_mem_erase hl
  have hl'' := mem_erase.mpr ⟨Ne.symm hkl, hl⟩
  have hr := angle_nonneg A z (((B.erase j).erase k).erase l) i
  linarith only [ht k hk' i hik, ht l hl' i hil, hr, angle_erase (z := z) hj hi,
    angle_erase (z := z) hk' hik, angle_erase (z := z) hl' hil,
    angle_erase (z := z) hk hik, angle_erase (z := z) hl'' hil]


theorem drawBudget_of_triple {p : J → ι → ℝ}
    (hd : columnBudget A z B p j ≤ √2 - 1) : drawBudget A z B p j ≤ 1 / √2 := by
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp : 0 < 1 - columnBudget A z B p j := by nlinarith
  rw [drawBudget, div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hd (sqrt_nonneg (2 : ℝ))]

/-- Every remaining column has a witness row of width at least three.
Singleton packings suffice to keep the total normalization linear. -/
theorem core_budget (ht : Trimmed A z B)
    (hc : ∀ j ∈ B, ∃ i ∈ A j, 3 ≤ (B.filter (fun k => i ∈ A k)).card) :
    ∃ p : J → ι → ℝ, (∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j)) ∧
      (∀ j ∈ B, columnBudget A z B p j ≤ √2 - 1) ∧
      ∑ j ∈ B, drawBudget A z B p j ≤ (B.card : ℝ) / √2 := by
  have hex (j : J) : ∃ U : Finset ι, j ∈ B → U ⊆ A j ∧
      (∀ k ∈ B.erase j, (U ∩ A k).card ≤ 1) ∧
      ‖z j‖ * ∏ i ∈ U, tan (angle A z (B.erase j) i) ≤ √2 - 1 := by
    by_cases hj : j ∈ B
    · obtain ⟨i, hi, h⟩ := hc j hj
      refine ⟨{i}, fun _ => ⟨singleton_subset_iff.mpr hi, fun k _ => ?_, ?_⟩⟩
      · exact (card_le_card inter_subset_left).trans (card_singleton i).le
      · rw [prod_singleton]; exact trimmed_triple ht hj hi h
    · exact ⟨∅, fun h => False.elim (hj h)⟩
  choose U hU using hex
  let p (j : J) (i : ι) : ℝ := if i ∈ U j then 1 else 0
  have hd (j : J) (hj : j ∈ B) : columnBudget A z B p j ≤ √2 - 1 := by
    rw [columnBudget_indicator U (hU j hj).1]
    exact (hU j hj).2.2
  refine ⟨p, fun j hj => packing_of_disjoint (hU j hj).1 (hU j hj).2.1, hd, ?_⟩
  refine (sum_le_sum fun j hj => drawBudget_of_triple (hd j hj)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- A coarse but uniform choice of cutoff. -/
theorem passageBound_le {δ q : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (K d : ℕ) :
    passageBound δ q K d ≤ δ / (1 - δ) / ((K : ℝ) + 1) := by
  have hpos := sub_pos.mpr hd'
  have h : 1 - δ ≤ 1 - δ * q ^ (d+1) :=
    sub_le_sub_left (mul_le_of_le_one_right hd (pow_le_one₀ hq hq')) _
  have hn := mul_le_of_le_one_right hd (pow_le_one₀ hq hq' (n := max (K+1) (d+1)))
  exact div_le_div₀ (div_nonneg hd hpos.le) (div_le_div₀ hd hn hpos h)
    (by positivity) (by exact_mod_cast le_max_left (K+1) (d+1))


/-- Both the range parameter and the bias of the integrated estimator
are uniform in the row widths and in the slack of the angular test. -/
theorem core_sampling [Fintype ι] (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hc : ∀ j ∈ B, ∃ i ∈ A j, 3 ≤ (B.filter (fun k => i ∈ A k)).card) :
    ∃ (L : ℂ → ℂ) (c : J → ℝ), IsLogBranch (radial A z B) L ∧
      (∀ j ∈ B, 0 ≤ c j) ∧ (∑ j ∈ B, c j) ≤ (B.card : ℝ) / √2 ∧
      ∀ K, ∃ T : J → Lottery,
        (∀ j ∈ B, (T j).Generates K (B.card+1) (c j) (contribution A z B j)) ∧
        ∀ q : ℂ, ‖q‖ ≤ 1 → Complex.exp (L q) = radial A z B q ∧
          ‖L q - ∑ j ∈ B, (c j : ℂ) * Lottery.mean (fun n => q ^ n / n) (T j)‖ ≤
            (B.card : ℝ) / √2 / ((K : ℝ) + 1) := by
  obtain ⟨p, hp, _, hsum⟩ := core_budget ht hc
  obtain ⟨L, hL, h⟩ := draw_log_certificate ht hz hp hp
  have hd (j : J) (hj : j ∈ B) :
      0 ≤ columnBudget A z B p j ∧ columnBudget A z B p j < 1 :=
    ⟨(columnBudget_bounds ht hj (hp j hj)).1,
      (columnBudget_bounds ht hj (hp j hj)).2.trans_lt (hz j hj)⟩
  refine ⟨L, drawBudget A z B p, hL,
    fun j hj => div_nonneg (hd j hj).1 (sub_nonneg.mpr (hd j hj).2.le), hsum, fun K => ?_⟩
  obtain ⟨T, hT, hq⟩ := h K
  refine ⟨T, hT, fun q hq' => ⟨(hq q hq').1, (hq q hq').2.trans ?_⟩⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right hsum (by positivity))
  rw [sum_div]
  exact sum_le_sum fun j hj => passageBound_le (hd j hj).1 (hd j hj).2 (norm_nonneg _) hq' _ _

end FourierInference
