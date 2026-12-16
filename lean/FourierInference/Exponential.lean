module

public import FourierInference.Cover
public import FourierInference.Packing
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The degree-independent exponential disk

Approximate each exponential by N linear factors with identical supports.
The finite-cube limit is taken *after* obtaining a common lower bound.
-/

open Filter Finset Real
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι]

/-- The coefficient norm at one site, before scaling by the spectral parameter. -/
def load (A : J → Finset ι) (w : J → ℂ) (B : Finset J) (i : ι) : ℝ :=
  ∑ j ∈ B, if i ∈ A j then ‖w j‖ else 0

/-- A Fourier polynomial, with a separate constant coefficient. -/
def fourier (A : J → Finset ι) (w : J → ℂ) (B : Finset J) (a₀ : ℂ) (σ : ι → Bool) : ℂ :=
  a₀ + ∑ j ∈ B, w j * chi (A j) σ

theorem load_nonneg (A : J → Finset ι) (w : J → ℂ) (B : Finset J) (i : ι) :
    0 ≤ load A w B i := by
  apply sum_nonneg
  intro j _
  split <;> simp

variable [Fintype ι]

/-- Exponential partition function at a complex parameter. -/
def expMean (A : J → Finset ι) (w : J → ℂ) (B : Finset J) (a₀ t : ℂ) : ℂ :=
  mean fun σ => Complex.exp (t * fourier A w B a₀ σ)

/-- Unnormalised exponential moment at a query S. -/
def expMoment (A : J → Finset ι) (w : J → ℂ) (B : Finset J) (a₀ t : ℂ) (S : Finset ι) : ℂ :=
  mean fun σ => chi S σ * Complex.exp (t * fourier A w B a₀ σ)

theorem expMoment_constant (A : J → Finset ι) (w : J → ℂ) (B : Finset J)
    (a₀ t : ℂ) (S : Finset ι) :
    expMoment A w B a₀ t S = Complex.exp (t * a₀) * expMoment A w B 0 t S := by
  simp only [expMoment, fourier, zero_add, mul_add, Complex.exp_add, ← mean_smul]
  congr 1
  funext σ
  ring

theorem expMean_constant (A : J → Finset ι) (w : J → ℂ) (B : Finset J) (a₀ t : ℂ) :
    expMean A w B a₀ t = Complex.exp (t * a₀) * expMean A w B 0 t := by
  simp only [expMean, fourier, zero_add, mul_add, Complex.exp_add, mean_smul]

section Approximation

variable (A : J → Finset ι) (w : J → ℂ) (B : Finset J) (t : ℂ)

omit [Fintype ι] in
theorem repeated_angle_le {N : ℕ} (hN : 0 < N) (i : ι) :
    angle (fun p : J × ℕ => A p.1) (fun p => t * w p.1 / N) (B ×ˢ range N) i ≤
      ‖t‖ * load A w B i := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [angle, sum_product, load, mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hi : i ∈ A j
  · simp only [hi, ↓reduceIte, sum_const, card_range, nsmul_eq_mul, norm_div, norm_mul,
      Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (arctan_le_self (by positivity)) hn.le).trans_eq
      (mul_div_cancel₀ _ hn.ne')
  · simp [hi]

/-- Convergence holds pointwise on the finite cube, then under its average. -/
theorem tendsto_repeated_moment (S : Finset ι) :
    Tendsto (fun N : ℕ => moment (fun p : J × ℕ => A p.1) (fun p => t * w p.1 / N)
      (B ×ˢ range N) S) atTop (𝓝 (expMoment A w B 0 t S)) := by
  simp_rw [moment, expMoment, mean, fourier, zero_add, mul_sum,
    Complex.exp_sum, prod_product, prod_const, card_range, div_mul_eq_mul_div, mul_assoc]
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro σ _
  apply Tendsto.const_mul
  apply tendsto_finsetProd
  intro j _
  exact Complex.tendsto_one_add_div_pow_exp _

theorem tendsto_repeated :
    Tendsto (fun N : ℕ => moment (fun p : J × ℕ => A p.1) (fun p => t * w p.1 / N)
      (B ×ˢ range N) ∅) atTop (𝓝 (expMean A w B 0 t)) := by
  simpa only [expMoment, chi_empty, one_mul, expMean] using tendsto_repeated_moment A w B t ∅

end Approximation

variable {A : J → Finset ι} {w : J → ℂ} {B : Finset J} {t : ℂ}

/-- Fractional cover version of the sharp exponential disk. -/
theorem expMean_lower_cover {p : ι → ℝ} (hp : IsCover A B p)
    (h : ∀ i, ‖t‖ * load A w B i ≤ π / 4) (a₀ : ℂ) :
    0 < Real.exp (t * a₀).re * ∏ i, cos (‖t‖ * load A w B i) ^ p i ∧
    Real.exp (t * a₀).re * ∏ i, cos (‖t‖ * load A w B i) ^ p i ≤ ‖expMean A w B a₀ t‖ := by
  have hc (i : ι) := cos_budget_pos
    (mul_nonneg (norm_nonneg _) (load_nonneg _ _ _ _)) (h i)
  refine ⟨mul_pos (exp_pos _) (prod_pos fun i _ => rpow_pos_of_pos (hc i) _), ?_⟩
  rw [expMean_constant, norm_mul, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply ge_of_tendsto (tendsto_repeated A w B t).norm
  filter_upwards [eventually_gt_atTop 0] with N hN
  have ha := repeated_angle_le A w B t hN
  classical
  have hp' : IsCover (fun q : J × ℕ => A q.1) (B ×ˢ range N) p :=
    ⟨hp.1, fun q hq => hp.2 q.1 (mem_product.mp hq).1⟩
  refine le_trans ?_ (partition_lower_cover hp' (fun i => (ha i).trans (h i)))
  exact prod_le_prod₀ (fun i _ => (rpow_pos_of_pos (hc i) _).le) fun i _ =>
    rpow_le_rpow (hc i).le (cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _ _ _)
      (by linarith [h i, pi_pos]) (ha i)) (hp.1 i)

/-- The sharp quantitative disk. Sitewise hypotheses also handle the empty cube. -/
theorem expMean_lower (hne : ∀ j ∈ B, (A j).Nonempty)
    (h : ∀ i, ‖t‖ * load A w B i ≤ π / 4) (a₀ : ℂ) :
    0 < Real.exp (t * a₀).re * ∏ i, cos (‖t‖ * load A w B i) ∧
    Real.exp (t * a₀).re * ∏ i, cos (‖t‖ * load A w B i) ≤ ‖expMean A w B a₀ t‖ := by
  simpa only [Real.rpow_one] using expMean_lower_cover (cover_one hne) h a₀

/-- If every monomial contains at least d sites, a d-th root suffices. -/
theorem expMean_lower_root {d : ℕ} (hd : 0 < d) (hs : ∀ j ∈ B, d ≤ (A j).card)
    (h : ∀ i, ‖t‖ * load A w B i ≤ π / 4) (a₀ : ℂ) :
    Real.exp (t * a₀).re * (∏ i, cos (‖t‖ * load A w B i)) ^ (d : ℝ)⁻¹ ≤
      ‖expMean A w B a₀ t‖ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : IsCover A B (fun _ => (d : ℝ)⁻¹) := by
    refine ⟨fun _ => (inv_pos.mpr hd').le, ?_⟩
    intro j hj
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, le_div_iff₀ hd', one_mul]
    exact Nat.cast_le.mpr (hs j hj)
  have hc (i : ι) := cos_budget_pos
    (mul_nonneg (norm_nonneg _) (load_nonneg _ _ _ _)) (h i)
  rw [← Real.finsetProd_rpow _ _ (fun i _ => (hc i).le)]
  exact (expMean_lower_cover hp h a₀).2

theorem expMean_ne_zero (hne : ∀ j ∈ B, (A j).Nonempty)
    (h : ∀ i, ‖t‖ * load A w B i ≤ π / 4) (a₀ : ℂ) : expMean A w B a₀ t ≠ 0 := by
  obtain ⟨hp, hl⟩ := expMean_lower hne h a₀
  exact norm_pos_iff.mp (hp.trans_le hl)

/-- Fractional packing bound on an exponential moment. -/
theorem expMoment_packing {S T : Finset ι} {p : ι → ℝ} (hT : T ⊆ S)
    (hp : IsPacking A B T p) (h : ∀ i, ‖t‖ * load A w B i ≤ π / 4) (a₀ : ℂ) :
    ‖expMoment A w B a₀ t S‖ ≤
      (∏ i ∈ T, tan (‖t‖ * load A w B i) ^ p i) * ‖expMean A w B a₀ t‖ := by
  rw [expMoment_constant, expMean_constant, norm_mul, norm_mul, mul_left_comm _ ‖_‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_of_tendsto_of_tendsto (tendsto_repeated_moment A w B t S).norm
    ((tendsto_repeated A w B t).norm.const_mul _)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have ha := repeated_angle_le A w B t hN
  classical
  have hp' : IsPacking (fun q : J × ℕ => A q.1) (B ×ˢ range N) T p :=
    ⟨hp.1, fun q hq => hp.2 q.1 (mem_product.mp hq).1⟩
  have h' (i : ι) := (ha i).trans (h i)
  refine ((trimmed_of_angle h').packing (fun i _ => h' i) hT hp').trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hn (i : ι) := tan_budget_nonneg (angle_nonneg _ _ _ _) (h' i)
  apply prod_le_prod₀ (fun i _ => rpow_nonneg (hn i) _)
  intro i _
  exact rpow_le_rpow (hn i) (strictMonoOn_tan.monotoneOn
    (mem_tan_interval (angle_nonneg _ _ _ _) (h' i))
    (mem_tan_interval ((angle_nonneg _ _ _ _).trans (ha i)) (h i)) (ha i)) (hp.1 i)

end FourierInference
