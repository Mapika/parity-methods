module

public import FourierInference.Absolute
public import FourierInference.FirstPassage
public import FourierInference.Delayed

/-!
# Logarithmic tails up to and including the boundary

On each column use one packing to bound its total absolute mass and another
to delay its first possible coefficient. A first-passage estimate avoids the
factor 1/(1-q) of the separate coefficient bounds.
-/

open Filter Finset Metric Real

@[expose] public section

noncomputable section
namespace FourierInference

/-- Here d is a lower bound for the weight required after deleting the column. -/
def passageBound (δ q : ℝ) (K d : ℕ) : ℝ :=
  δ * q ^ max (K+1) (d+1) / (1 - δ * q ^ (d+1)) / ((max (K+1) (d+1) : ℕ) : ℝ)

theorem passage_window {f U : ℂ → ℂ} {δ : ℝ} {d : ℕ}
    (hf : AnalyticAt ℂ f 0) (hU : AnalyticAt ℂ U 0)
    (he : f =ᶠ[nhds 0] fun t => U t - U t * f t) (hb : ∀ K, mass K U ≤ δ)
    (hd₁ : δ < 1) (hz : ∀ n ≤ d, coeff f n = 0)
    {q : ℂ} (hq : ‖q‖ ≤ 1) (K N : ℕ) :
    (∑ n ∈ range N, if K+1 ≤ n then ‖coeff f n / (n : ℂ) * q ^ n‖ else 0) ≤
      passageBound δ ‖q‖ K d := by
  let l := max (K+1) (d+1)
  have hl : 0 < (l : ℝ) := by unfold l; positivity
  have hw := series_passage hf hU he hb hd₁ (Nat.succ_pos d)
    (fun n h => hz n (Nat.le_of_lt_succ h)) (norm_nonneg q) hq (K+1) N
  refine le_trans ?_ (div_le_div_of_nonneg_right hw hl.le)
  unfold window
  rw [Finset.sum_div]
  refine sum_le_sum fun n _ => ?_
  split_ifs with h
  · by_cases hn : n ≤ d
    · simp [hz n hn]
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, mul_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hl (by exact_mod_cast
      (show l ≤ n from max_le h (by omega)))
  · simp


/-- A general way to pass from finite bounds to a Taylor remainder. -/
theorem truncation_le_of_windows {L : ℂ → ℂ} {q : ℂ} {K : ℕ} {C : ℝ}
    (hs : HasSum (fun n => coeff L n * q ^ n) (L q))
    (h : ∀ N, (∑ n ∈ range N, if K+1 ≤ n then ‖coeff L n * q ^ n‖ else 0) ≤ C) :
    ‖L q - truncation L K q‖ ≤ C := by
  have hh := (hasSum_nat_add_iff' (K+1)).mpr hs
  refine le_of_tendsto hh.tendsto_sum_nat.norm (Eventually.of_forall fun N => ?_)
  refine (norm_sum_le _ _).trans ?_
  have hN := h (K+1+N)
  rw [sum_range_add, sum_eq_zero (s := range (K+1)) (fun n hn =>
    ite_eq_right (not_le_of_gt (mem_range.mp hn))), zero_add] at hN
  simpa only [Nat.le_add_left, ite_true, Nat.add_comm (K+1)] using hN

variable {ι J : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
variable {A : J → Finset ι} {z : J → ℂ} {B : Finset J} {L : ℂ → ℂ}

theorem IsLogBranch.weighted_coeff (hL : IsLogBranch (radial A z B) L)
    (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (n : ℕ) (hn : 0 < n) :
    (n : ℂ) * coeff L n = ∑ j ∈ B, coeff (contribution A z B j) n := by
  rw [← coeff_mul_deriv hL.differentiableOn hn]
  exact hL.coeff_sum (fun t _ => sum_contribution A z B t)
    (fun j _ => differentiableOn_contribution ht hz j) n

/-- Transfer any family of finite column estimates to the logarithm. -/
theorem log_certificate_of_columns (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (C : ℂ → ℕ → J → ℝ)
    (hc : ∀ q : ℂ, ‖q‖ ≤ 1 → ∀ K N : ℕ, ∀ j ∈ B, (∑ n ∈ range N,
      if K+1 ≤ n then ‖coeff (contribution A z B j) n / (n : ℂ) * q ^ n‖ else 0) ≤ C q K j) :
    ∃ L, IsLogBranch (radial A z B) L ∧ ∀ q : ℂ, ‖q‖ ≤ 1 →
      Complex.exp (L q) = radial A z B q ∧ ∀ K : ℕ,
      ‖L q - truncation L K q‖ ≤ ∑ j ∈ B, C q K j := by
  obtain ⟨L, hL, h⟩ := exists_closed_logBranch (differentiable_radial A z B) (by simp)
    (fun _ ht' => ht.radial_ne_zero hz (by simpa [mem_closedBall] using ht'))
  refine ⟨L, hL, fun q hq => ⟨(h q hq).1, ?_⟩⟩
  intro K
  refine truncation_le_of_windows (h q hq).2 ?_
  intro N
  let a (j : J) (n : ℕ) :=
    if K+1 ≤ n then ‖coeff (contribution A z B j) n / (n : ℂ) * q ^ n‖ else 0
  refine le_trans (b := ∑ n ∈ range N, ∑ j ∈ B, a j n) (sum_le_sum ?_) ?_
  · intro n _
    by_cases hn : K+1 ≤ n
    · have hpos : 0 < n := by omega
      have he : coeff L n = (∑ j ∈ B, coeff (contribution A z B j) n) / (n : ℂ) := by
        rw [eq_div_iff (by exact_mod_cast hpos.ne' : (n : ℂ) ≠ 0), mul_comm]
        exact hL.weighted_coeff ht hz n hpos
      simp only [a, ite_eq_left hn, he, Finset.sum_div, Finset.sum_mul]
      exact norm_sum_le _ _
    · simp only [a, ite_eq_right hn, sum_const_zero, le_refl]
  · rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    exact hc q hq K N j hj

/-- The first-passage estimate gives a quantitative logarithm certificate
even on the closed disk. -/
theorem boundary_log_certificate (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    {p w : J → ι → ℝ} (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j))
    (hw : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (w j)) :
    ∃ L, IsLogBranch (radial A z B) L ∧ ∀ q : ℂ, ‖q‖ ≤ 1 →
      Complex.exp (L q) = radial A z B q ∧ ∀ K : ℕ,
      ‖L q - truncation L K q‖ ≤ ∑ j ∈ B,
        passageBound (columnBudget A z B p j) ‖q‖ K ⌈∑ i ∈ A j, w j i⌉₊ := by
  refine log_certificate_of_columns ht hz
    (fun q K j => passageBound (columnBudget A z B p j) ‖q‖ K ⌈∑ i ∈ A j, w j i⌉₊) ?_
  intro q hq K N j hj
  obtain ⟨U, hf, hU, he, hb⟩ := contribution_series ht hj (hp j hj)
  exact passage_window hf hU he hb ((columnBudget_bounds ht hj (hp j hj)).2.trans_lt
    (hz j hj)) (fun _ h' => contribution_coeff_zero ht hz (hw j hj) h') hq K N


/-- Integrating one column loses a factor of the degree. This bound
controls the full absolute series *before* that division. -/
theorem IsLogBranch.weighted_summable (hL : IsLogBranch (radial A z B) L)
    (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    {p : J → ι → ℝ} (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j)) :
    Summable (fun n : ℕ => (n : ℝ) * ‖coeff L n‖) ∧
    ∑' n : ℕ, (n : ℝ) * ‖coeff L n‖ ≤ ∑ j ∈ B,
      columnBudget A z B p j / (1 - columnBudget A z B p j) := by
  let a (n : ℕ) := (n : ℝ) * ‖coeff L n‖
  have ha (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  suffices hh : ∀ N, (∑ n ∈ range N, a n) ≤ ∑ j ∈ B,
      columnBudget A z B p j / (1 - columnBudget A z B p j) from
    ⟨summable_of_sum_range_le ha hh, Real.tsum_le_of_sum_range_le ha hh⟩
  intro N
  refine le_trans (b := ∑ n ∈ range (N+1), ∑ j ∈ B, ‖coeff (contribution A z B j) n‖) ?_ ?_
  · refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N))
      (fun i _ _ => ha i)).trans (sum_le_sum fun n _ => ?_)
    by_cases hn : 0 < n
    · unfold a
      rw [← Complex.norm_natCast, ← norm_mul, hL.weighted_coeff ht hz n hn]
      exact norm_sum_le _ _
    · simp only [a, Nat.eq_zero_of_not_pos hn, Nat.cast_zero, zero_mul]
      exact sum_nonneg fun _ _ => norm_nonneg _
  · rw [sum_comm]
    exact sum_le_sum fun j hj => contribution_mass ht hz hj (hp j hj) N

/-- A signed real certificate with disjoint rows for both budgets. -/
theorem boundary_real_certificate {y : J → ℝ} (ht : Trimmed A (fun j => y j) B)
    (hz : ∀ j ∈ B, ‖(y j : ℂ)‖ < 1)
    (U : J → Finset ι) (hU : ∀ j ∈ B, U j ⊆ A j)
    (hd : ∀ j ∈ B, ∀ k ∈ B.erase j, (U j ∩ A k).card ≤ 1) :
    ∃ L, IsLogBranch (radial A (fun j => y j) B) L ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ K : ℕ,
        |Real.log (radial A (fun j => y j) B q).re - (truncation L K q).re| ≤
          ∑ j ∈ B, passageBound (|y j| * ∏ i ∈ U j,
            tan (angle A (fun k => y k) (B.erase j) i)) q K (U j).card := by
  let p (j : J) (i : ι) : ℝ := if i ∈ U j then 1 else 0
  have hp (j : J) (hj : j ∈ B) : IsPacking A (B.erase j) (A j) (p j) :=
    packing_of_disjoint (hU j hj) (hd j hj)
  obtain ⟨L, hL, h⟩ := boundary_log_certificate ht hz hp hp
  refine ⟨L, hL, ?_⟩
  intro q hq hq' K
  have he : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
  obtain ⟨heq, hb⟩ := h q (he.trans_le hq')
  rw [← (radial_real_pos ht hz hq hq').2, ← heq, Complex.norm_exp, Real.log_exp,
    ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((hb K).trans_eq (sum_congr rfl ?_))
  intro j hj
  have hf : (A j).filter (fun i => i ∈ U j) = U j := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hU j hj)]
  unfold p
  rw [columnBudget_indicator U (hU j hj), Complex.norm_real, Real.norm_eq_abs, sum_boole,
    hf, Nat.ceil_natCast, he]

end FourierInference
