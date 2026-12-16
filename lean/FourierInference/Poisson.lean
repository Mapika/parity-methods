module

public import FourierInference.Wiener

/-!
# From log moments to a relative second moment

Conditionally on a Poisson length k, independent copies of X give the
product of k factors 1 + X/r. This file checks the scalar moment identities
and the infinite sums over k. Independence is a hypothesis of the probabilistic
interpretation, not a property asserted about any random number generator.
-/

open Real

@[expose] public section

noncomputable section
namespace FourierInference

/-- Weight at length k for a Poisson rate r. -/
def poissonWeight (r : ℝ) (k : ℕ) := exp (-r) * r ^ k / k.factorial

theorem poisson_sum (r : ℝ) (t : ℂ) :
    HasSum (fun k : ℕ => (poissonWeight r k : ℂ) * t ^ k)
      (Complex.exp ((r : ℂ) * (t - 1))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * t)
  rw [← Complex.exp_eq_exp_ℂ] at h
  rw [show (r : ℂ) * (t-1) = -↑r + r*t by ring, Complex.exp_add]
  apply (h.mul_left (Complex.exp (-r))).congr_fun
  intro k
  simp only [poissonWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
  ring

theorem poisson_sum_real (r t : ℝ) :
    HasSum (fun k : ℕ => poissonWeight r k * t ^ k) (exp (r * (t - 1))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (r * t)
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [show r * (t-1) = -r + r*t by ring, Real.exp_add]
  apply (h.mul_left (exp (-r))).congr_fun
  intro k
  rw [poissonWeight, mul_pow]
  ring

theorem poisson_normalized (r : ℝ) : HasSum (poissonWeight r) 1 := by
  simpa using poisson_sum_real r 1

/-- First moment of the product when X has mean μ. -/
theorem poisson_product_mean {r : ℝ} (hr : 0 < r) (μ : ℂ) :
    HasSum (fun k : ℕ => (poissonWeight r k : ℂ) * (1 + μ / r) ^ k) (Complex.exp μ) := by
  have h := poisson_sum r (1 + μ / r)
  rwa [add_sub_cancel_left, mul_div_cancel₀ _ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)] at h

theorem factor_norm_sq {r : ℝ} (hr : 0 < r) (x : ℂ) :
    ‖1 + x / r‖ ^ 2 = 1 + 2 * x.re / r + ‖x‖ ^ 2 / r ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    Complex.normSq_one, one_mul, Complex.conj_re, Complex.div_ofReal_re, map_div₀,
    Complex.normSq_ofReal]
  field_simp
  ring

/-- v denotes the second moment E|X|². -/
theorem poisson_product_second {r : ℝ} (hr : 0 < r) (μ : ℂ) (v : ℝ) :
    HasSum (fun k : ℕ => poissonWeight r k * (1 + 2 * μ.re / r + v / r ^ 2) ^ k)
      (‖Complex.exp μ‖ ^ 2 * exp (v / r)) := by
  rw [Complex.norm_exp, sq (exp μ.re), ← exp_add, ← exp_add,
    show μ.re + μ.re + v / r = r * (1 + 2 * μ.re / r + v / r ^ 2 - 1) by
      field_simp; ring]
  exact poisson_sum_real _ _

/-- A rational design rule for a target relative variance e. -/
theorem poisson_relative_variance {r e v : ℝ} (hr : 0 < r) (he : 0 < e)
    (hv : 0 ≤ v) (h : v * (1 + 1 / e) ≤ r) : exp (v / r) - 1 ≤ e := by
  have h' : v * (e+1) ≤ r * e := by
    have := (mul_le_mul_of_nonneg_right h he.le)
    rwa [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ he.ne'] at this
  have hlt : v / r < 1 := by
    rw [div_lt_one hr]
    by_contra! hvr
    nlinarith
  rw [sub_le_iff_le_add]
  refine (exp_bound_div_one_sub_of_interval (div_nonneg hv hr.le) hlt).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hlt)]
  field_simp
  linarith

end FourierInference
