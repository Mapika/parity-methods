module

public import FourierInference.Coefficient
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# From a logarithmic derivative to a certified logarithm

Use the analytic logarithm with value zero at the origin. No global branch of
the principal logarithm is assumed.
-/

open Filter Finset Metric
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference

/-- The Taylor polynomial through order K, evaluated at q. -/
def truncation (L : ℂ → ℂ) (K : ℕ) (q : ℂ) : ℂ :=
  ∑ n ∈ range (K + 1), coeff L n * q ^ n

/-- The geometric majorant with a general coefficient budget C. -/
def tailBound (C q : ℝ) (K : ℕ) : ℝ :=
  C * q ^ (K + 1) / (((K : ℝ) + 1) * (1 - q))

/-- The branch is specified by its exponential and its derivative. -/
structure IsLogBranch (W L : ℂ → ℂ) : Prop where
  zero : L 0 = 0
  exp_eq : ∀ t ∈ ball (0 : ℂ) 1, Complex.exp (L t) = W t
  deriv_eq : ∀ t ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv W t / W t) t

variable {W L : ℂ → ℂ}

theorem exists_logBranch_on {R : ℝ} (hR : 1 ≤ R) (hW : Differentiable ℂ W) (h0 : W 0 = 1)
    (hne : ∀ t ∈ ball (0 : ℂ) R, W t ≠ 0) :
    ∃ L, IsLogBranch W L ∧ (∀ t ∈ ball (0 : ℂ) R, Complex.exp (L t) = W t) ∧
      DifferentiableOn ℂ L (ball 0 R) := by
  have hr := zero_lt_one.trans_le hR
  have hd : DifferentiableOn ℂ (fun t => deriv W t / W t) (ball (0 : ℂ) R) :=
    hW.deriv.differentiableOn.div hW.differentiableOn hne
  obtain ⟨L, hL, hL'⟩ := hd.isExactOn_ball.with_val_at 0 0
  let f (z : ℂ) := Complex.exp (L z) / W z
  have hf (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : HasDerivAt f 0 z := by
    have hh := (hL' z hz).cexp.div (hW z).hasDerivAt (hne z hz)
    convert hh using 1
    have := hne z hz
    field_simp
    ring
  suffices he : ∀ t ∈ ball (0 : ℂ) R, Complex.exp (L t) = W t by
    have hb := ball_subset_ball (x := (0 : ℂ)) hR
    exact ⟨L, ⟨hL, fun t ht => he t (hb ht), fun t ht => hL' t (hb ht)⟩, he,
      fun t ht => (hL' t ht).differentiableAt.differentiableWithinAt⟩
  intro t ht
  have hc : f t = f 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected
    (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hf z hz).deriv) ht (mem_ball_self hr)
  unfold f at hc
  rw [hL, h0, Complex.exp_zero, div_one] at hc
  exact (div_eq_one_iff_eq (hne t ht)).mp hc

theorem exists_logBranch (hW : Differentiable ℂ W) (h0 : W 0 = 1)
    (hne : ∀ t ∈ ball (0 : ℂ) 1, W t ≠ 0) : ∃ L, IsLogBranch W L := by
  obtain ⟨L, hL, _⟩ := exists_logBranch_on le_rfl hW h0 hne
  exact ⟨L, hL⟩

/-- A logarithm whose Taylor series can also be evaluated on the circle. -/
theorem exists_closed_logBranch (hW : Differentiable ℂ W) (h0 : W 0 = 1)
    (hne : ∀ t ∈ closedBall (0 : ℂ) 1, W t ≠ 0) :
    ∃ L, IsLogBranch W L ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
      Complex.exp (L t) = W t ∧ HasSum (fun n => coeff L n * t ^ n) (L t) := by
  obtain ⟨R, hR, h⟩ : ∃ R : ℝ, 1 < R ∧ ∀ t ∈ ball (0 : ℂ) R, W t ≠ 0 := by
    let Z := {t | W t = 0}
    by_cases hz : Z.Nonempty
    · have hcl : IsClosed Z := isClosed_eq hW.continuous continuous_const
      obtain ⟨x, hx, hm⟩ := hcl.exists_infDist_eq_dist hz 0
      refine ⟨infDist 0 Z, ?_, ?_⟩
      · rw [hm, dist_comm]
        exact lt_of_not_ge fun h => hne x (mem_closedBall.mpr h) hx
      · intro t ht he
        exact (not_le_of_gt (mem_ball.mp ht)) ((infDist_le_dist_of_mem
          (s := Z) (y := t) he).trans_eq (dist_comm _ _))
    exact ⟨2, by norm_num, fun t _ ht => hz ⟨t, ht⟩⟩
  obtain ⟨L, hL, he, hd⟩ := exists_logBranch_on hR.le hW h0 h
  refine ⟨L, hL, ?_⟩
  intro t ht
  have ht' : t ∈ ball (0 : ℂ) R := by simpa [mem_ball] using ht.trans_lt hR
  refine ⟨he _ ht', (Complex.hasSum_taylorSeries_on_ball hd ht').congr_fun ?_⟩
  intro n
  simp only [sub_zero, smul_eq_mul, coeff, div_eq_mul_inv]
  ring

theorem IsLogBranch.differentiableOn (hL : IsLogBranch W L) :
    DifferentiableOn ℂ L (ball (0 : ℂ) 1) :=
  fun t ht => (hL.deriv_eq t ht).differentiableAt.differentiableWithinAt

/-- Multiplication of the derivative by the variable multiplies the n-th
Taylor coefficient by n. -/
theorem coeff_mul_deriv (hL : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    {n : ℕ} (hn : 0 < n) :
    coeff (fun z => z * deriv L z) n = n * coeff L n := by
  have ha := hL.analyticOnNhd isOpen_ball 0 (mem_ball_self one_pos)
  have hc : ContDiffAt ℂ n (deriv L) 0 := ha.deriv.contDiffAt
  unfold coeff
  rw [iteratedDeriv_fun_mul (f := fun z : ℂ => z) (by fun_prop) hc, sum_eq_single 1]
  · have e : iteratedDeriv (n - 1) (deriv L) = iteratedDeriv n L := by
      rw [← iteratedDeriv_succ', Nat.sub_add_cancel hn]
    rw [e, iteratedDeriv_fun_id_zero, ite_eq_left rfl, Nat.choose_one_right, mul_one, mul_div_assoc]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · simp [hn]

theorem taylor_sum (hL : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => coeff L n * q ^ n) (L q) := by
  have hq' : q ∈ ball (0 : ℂ) 1 := by simpa [mem_ball] using hq
  refine (Complex.hasSum_taylorSeries_on_ball hL hq').congr_fun ?_
  intro n
  simp only [sub_zero, smul_eq_mul, coeff, div_eq_mul_inv]
  ring

/-- A coefficient budget for the logarithmic derivative is enough for the
geometric tail, irrespective of how that budget was obtained. -/
theorem truncation_error (hL : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    {C : ℝ}
    (hc : ∀ n : ℕ, 0 < n → ‖coeff (fun z => z * deriv L z) n‖ ≤ C)
    {q : ℂ} (hq : ‖q‖ < 1) (K : ℕ) :
    ‖L q - truncation L K q‖ ≤ tailBound C ‖q‖ K := by
  have hs := (hasSum_nat_add_iff' (K + 1)).mpr (taylor_sum hL hq)
  have hg := (hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_right
    (C / ((K : ℝ) + 1) * ‖q‖ ^ (K + 1))
  have he : tailBound C ‖q‖ K =
      (1 - ‖q‖)⁻¹ * (C / ((K : ℝ) + 1) * ‖q‖ ^ (K + 1)) := by
    unfold tailBound
    rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
    ring
  rw [he]
  refine hs.norm_le_of_bounded hg ?_
  intro i
  have hh := hc (i + (K + 1)) (by omega)
  rw [coeff_mul_deriv hL (by omega), norm_mul, Complex.norm_natCast, Nat.cast_add,
    Nat.cast_add, Nat.cast_one] at hh
  have hb : ‖coeff L (i + (K + 1))‖ ≤ C / ((K : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg i))
      (norm_nonneg _)).trans hh
  rw [norm_mul, norm_pow, pow_add, mul_left_comm (‖q‖ ^ i), ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) _)) (pow_nonneg (norm_nonneg _) _)

/-- Decompose every coefficient of the logarithmic derivative by its columns. -/
theorem IsLogBranch.coeff_sum {J : Type*} {B : Finset J} {f : J → ℂ → ℂ}
    (hL : IsLogBranch W L)
    (hs : ∀ t ∈ ball (0 : ℂ) 1, t * (deriv W t / W t) = ∑ j ∈ B, f j t)
    (hf : ∀ j ∈ B, DifferentiableOn ℂ (f j) (closedBall 0 1)) (n : ℕ) :
    coeff (fun t => t * deriv L t) n = ∑ j ∈ B, coeff (f j) n := by
  have he : (fun t => t * deriv L t) =ᶠ[𝓝 0] (fun t => ∑ j ∈ B, f j t) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht
    rw [(hL.deriv_eq t ht).deriv, hs t ht]
  have hc (j : J) (hj : j ∈ B) : ContDiffAt ℂ n (f j) 0 :=
    (((hf j hj).mono ball_subset_closedBall).analyticOnNhd isOpen_ball 0
      (mem_ball_self one_pos)).contDiffAt
  unfold coeff
  rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_sum hc, Finset.sum_div]

/-- Add the individual column budgets. The functions only need to sum to
the logarithmic derivative on the open unit disk. -/
theorem IsLogBranch.column_budget {J : Type*} {B : Finset J} {d : J → ℝ}
    {f : J → ℂ → ℂ} (hL : IsLogBranch W L)
    (hs : ∀ t ∈ ball (0 : ℂ) 1, t * (deriv W t / W t) = ∑ j ∈ B, f j t)
    (hf : ∀ j ∈ B, DifferentiableOn ℂ (f j) (closedBall 0 1))
    (hf₀ : ∀ j ∈ B, f j 0 = 0)
    (hd : ∀ j ∈ B, 0 ≤ d j ∧ d j ≤ 1)
    (h : ∀ j ∈ B, ∀ t ∈ sphere (0 : ℂ) 1, ‖f j t‖ ≤ d j * ‖1 - f j t‖)
    {n : ℕ} (hn : 0 < n) :
    ‖coeff (fun t => t * deriv L t) n‖ ≤ ∑ j ∈ B, d j := by
  rw [hL.coeff_sum hs hf n]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j hj =>
    norm_coeff_le (hf j hj) (hf₀ j hj) (hd j hj).1 (hd j hj).2 (h j hj) hn)

end FourierInference
