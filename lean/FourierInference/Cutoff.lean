module

public import FourierInference.Core

/-!
# An integrable random computation with a cutoff of infinite mean

Draw K = i+1 with mass 1/((i+1)(i+2)). The chance of reaching degree n > 0
is exactly 1/n. Even though K has infinite mean, a second bound independent
of K gives polynomial expected work, by splitting at a power of two.
-/

open Filter Finset Real
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference

/-- Weight of cutoff i+1. -/
def cutoffWeight (i : ℕ) : ℝ := 1 / (((i : ℝ)+1) * (i+2))

theorem cutoff_nonneg (i : ℕ) : 0 ≤ cutoffWeight i := by
  unfold cutoffWeight
  positivity

theorem cutoff_sum (k N : ℕ) :
    (∑ i ∈ range N, cutoffWeight (k+i)) =
      1 / ((k : ℝ)+1) - 1 / ((k : ℝ) + N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, cutoffWeight]
    push_cast
    rw [show (k : ℝ) + (n+1) + 1 = k+n+2 by ring]
    field_simp
    ring

theorem cutoff_survival (k : ℕ) :
    HasSum (fun i => cutoffWeight (k+i)) (1 / ((k : ℝ)+1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => cutoff_nonneg _) _]
  simp_rw [cutoff_sum]
  have h : Tendsto (fun n : ℕ => 1 / ((k : ℝ) + n + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · intro n
      positivity
    · intro n
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
  simpa only [sub_zero] using h.const_sub (1 / ((k : ℝ)+1))

theorem cutoff_normalized : HasSum cutoffWeight 1 := by
  simpa using cutoff_survival 0

theorem harmonic_dyadic (k : ℕ) :
    ∑ i ∈ range (2^k), 1 / ((i : ℝ)+1) ≤ k+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add]
    have h : (∑ i ∈ range (2^k), 1 / (((2^k + i : ℕ) : ℝ) + 1)) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ range (2^k), 1 / (2^k : ℝ) := by
          refine sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) ?_
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) i]
        _ = _ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          field_simp
    push_cast at *
    linarith

/-- No consistency between trees at different cutoffs is required. -/
theorem cutoff_work {m : ℕ} {T : ℕ → Lottery}
    (hs : ∀ i, (T i).Safe (i+1) m 0)
    (hw : ∀ i, (T i).work ≤ workCap m) :
    Summable (fun i => cutoffWeight i * (T i).work) ∧
      ∑' i, cutoffWeight i * (T i).work ≤ (m : ℝ) * (m+2) + 1 := by
  let a (i : ℕ) := cutoffWeight i * (T i).work
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (cutoff_nonneg _) (Lottery.work_nonneg _)
  suffices hh : ∀ N, (∑ i ∈ range N, a i) ≤ (m : ℝ)*(m+2)+1 from
    ⟨summable_of_sum_range_le ha hh, Real.tsum_le_of_sum_range_le ha hh⟩
  intro N
  let k := 2^(m+1)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left N k))
    (fun i _ _ => ha i)).trans ?_
  rw [sum_range_add]
  apply add_le_add
  · have hh := harmonic_dyadic (m+1)
    push_cast at hh
    rw [show (m : ℝ)+1+1 = m+2 by ring] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hb := (hs i).work_le
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] at hb
    rw [show (i : ℝ)+1+1 = i+2 by ring] at hb
    refine (mul_le_mul_of_nonneg_left hb (cutoff_nonneg _)).trans_eq ?_
    unfold cutoffWeight
    field_simp
  · have hb (i : ℕ) : (T (k+i)).work ≤ (k : ℝ) := by
      refine (hw _).trans ?_
      unfold k workCap
      push_cast
      linarith
    calc
      _ ≤ ∑ i ∈ range N, cutoffWeight (k+i) * k :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (cutoff_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul, cutoff_sum]
        refine le_trans (mul_le_mul_of_nonneg_right
          (sub_le_self _ (by positivity)) (Nat.cast_nonneg k)) ?_
        field_simp
        linarith


/-- Partial summation for the randomized integral. -/
theorem cutoff_partial (x : ℕ → ℂ) (hx : x 0 = 0) (N : ℕ) :
    (∑ i ∈ range N, (cutoffWeight i : ℂ) *
      ∑ n ∈ range (i+2), (n : ℂ) * x n) =
    (∑ n ∈ range (N+1), x n) -
      (1 / ((N : ℂ)+1)) * ∑ n ∈ range (N+1), (n : ℂ) * x n := by
  induction N with
  | zero => simp [hx]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := x) (N+1),
      sum_range_succ (f := fun n => (n : ℂ) * x n) (N+1)]
    unfold cutoffWeight
    push_cast
    rw [show (N : ℂ)+1+1 = N+2 by ring]
    have h₁ : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (show N+1 ≠ 0 by omega)
    have h₂ : (N : ℂ) + 2 ≠ 0 := by exact_mod_cast (show N+2 ≠ 0 by omega)
    field_simp
    ring

/-- A random cutoff of the derivative series has exactly the desired
integrated mean. The sum below runs over cutoffs, not Taylor degrees. -/
theorem cutoff_integral {x : ℕ → ℂ} {b : ℂ} (hx : x 0 = 0)
    (hs : HasSum x b) (hd : Summable (fun n : ℕ => (n : ℂ) * x n)) :
    HasSum (fun i : ℕ => (cutoffWeight i : ℂ) *
      ∑ n ∈ range (i+2), (n : ℂ) * x n) b := by
  let D (n : ℕ) := (n : ℂ) * x n
  have hw : Summable (fun i : ℕ => (cutoffWeight i : ℂ) * ∑ n ∈ range (i+2), D n) := by
    refine Summable.of_norm_bounded
      (cutoff_normalized.summable.mul_right (∑' n, ‖D n‖)) ?_
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg i)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (cutoff_nonneg _)
    exact hd.norm.sum_le_tsum _ (fun n _ => norm_nonneg _)
  rw [hw.hasSum_iff_tendsto_nat]
  simp_rw [D, cutoff_partial x hx]
  have hshift : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_succ n)) tendsto_id
  have h₁ := hs.tendsto_sum_nat.comp hshift
  have h₂ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).mul
    (hd.hasSum.tendsto_sum_nat.comp hshift)
  simpa only [zero_mul, sub_zero, Function.comp_def] using h₁.sub h₂


variable {ι J : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
variable {A : J → Finset ι} {z : J → ℂ} {B : Finset J}

/-- Choose a column with probability c_j / ∑ c_j, choose cutoff i+1
independently, and return the phase of a hit times ∑ c_j. For q inside
the disk multiply by q to the returned degree. Zero total cost is trivial.
The expected number of decisions per chosen column is at most (m+2)².
The expectation is the full logarithm even at the boundary. -/
theorem unbiased_core (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    (hc : ∀ j ∈ B, ∃ i ∈ A j, 3 ≤ (B.filter (fun k => i ∈ A k)).card) :
    ∃ (L : ℂ → ℂ) (c : J → ℝ) (T : J → ℕ → Lottery),
      IsLogBranch (radial A z B) L ∧ (∑ j ∈ B, c j) ≤ (B.card : ℝ) / √2 ∧
      (∀ j ∈ B, 0 ≤ c j ∧ (∀ i, (T j i).Safe (i+1) (B.card+1) 0) ∧
        Summable (fun i => cutoffWeight i * (T j i).work) ∧
        ∑' i, cutoffWeight i * (T j i).work ≤ ((B.card : ℝ)+2)^2) ∧
      ∀ q : ℂ, ‖q‖ ≤ 1 → Complex.exp (L q) = radial A z B q ∧
        HasSum (fun i : ℕ => (cutoffWeight i : ℂ) *
          ∑ j ∈ B, (c j : ℂ) * Lottery.mean (fun n => q^n) (T j i)) (L q) := by
  obtain ⟨p, hp, hd, hsum⟩ := core_budget ht hc
  obtain ⟨L, hL, hq⟩ := exists_closed_logBranch (differentiable_radial A z B) (by simp)
    (fun _ ht' => ht.radial_ne_zero hz (by simpa [Metric.mem_closedBall] using ht'))
  let c := drawBudget A z B p
  have hex (j : J) (i : ℕ) : ∃ t : Lottery, j ∈ B →
      t.Generates (i+1) (B.card+1) (c j) (contribution A z B j) ∧
      t.work ≤ workCap (B.card+1) := by
    by_cases hj : j ∈ B
    · obtain ⟨t, h, hw⟩ :=
        drawable_contribution ht hz (y := z) (fun _ => le_rfl) hj (hp j hj) (i+1)
      refine ⟨t, fun _ => ⟨h, hw.trans ?_⟩⟩
      have hh : columnBudget A z B p j ≤ 1/2 := by
        nlinarith [hd j hj, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [div_le_iff₀ (by linarith : 0 < 1 - columnBudget A z B p j), mul_comm (workCap _)]
      exact workCap_step hh _
    · exact ⟨.zero, fun hj' => False.elim (hj hj')⟩
  choose T hT using hex
  refine ⟨L, c, T, hL, hsum, ?_, ?_⟩
  · intro j hj
    have hh := columnBudget_bounds ht hj (hp j hj)
    have hsafe (i : ℕ) := (hT j i hj).1.safe
    obtain ⟨hs, hw⟩ := cutoff_work hsafe (fun i => (hT j i hj).2)
    refine ⟨div_nonneg hh.1 (sub_nonneg.mpr (hh.2.trans (hz j hj).le)), hsafe, hs,
      hw.trans_eq ?_⟩
    push_cast
    ring
  · intro q hq'
    obtain ⟨he, h⟩ := hq q hq'
    refine ⟨he, ?_⟩
    have hs : Summable (fun n : ℕ => (n : ℂ) * (coeff L n * q ^ n)) := by
      refine Summable.of_norm_bounded (hL.weighted_summable ht hz hp).1 ?_
      intro i
      rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq')) (Nat.cast_nonneg _)
    apply (cutoff_integral (by simp [coeff, hL.zero]) h hs).congr_fun
    intro i
    congr 1
    calc
      _ = ∑ j ∈ B, ∑ n ∈ range (i+2), coeff (contribution A z B j) n * q^n :=
        sum_congr rfl fun j hj => (hT j i hj).1.eval q
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun n _ => ?_
        rw [← sum_mul, ← mul_assoc]
        by_cases hn : 0 < n
        · rw [hL.weighted_coeff ht hz n hn]
        · simp [Nat.eq_zero_of_not_pos hn, coeff, contribution]

end FourierInference
