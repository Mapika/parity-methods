module

public import Mathlib.Analysis.Complex.MeanValue

/-!
# An individual coefficient bound for a logarithmic derivative

For an analytic f on the unit disk with f(0) = 0 and |f| ≤ d |1 - f| on the
circle, every positive-order Taylor coefficient has modulus at most d (d ≤ 1).
The proof is a two-coefficient argument on the circle. It needs no estimate
that blows up as d tends to one.
-/

open Complex Metric Real
open scoped ComplexConjugate

@[expose] public section

noncomputable section
namespace FourierInference

/-- Taylor coefficient at zero. -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

theorem coeff_eq_circleAverage {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (n : ℕ) : coeff f n = circleAverage (fun z => f z / z ^ n) 0 1 := by
  rw [circleAverage_eq_circleIntegral one_ne_zero]
  have he : (fun z : ℂ => (z - 0)⁻¹ • (f z / z ^ n)) =
      (fun z => (1 / (z - 0) ^ (n + 1)) • f z) := by
    funext z
    simp only [smul_eq_mul, sub_zero, div_eq_mul_inv, one_mul, pow_succ, mul_inv_rev]
    ring
  rw [he, DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul one_pos n hf,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ two_pi_I_ne_zero]
  rw [coeff, one_div, div_eq_inv_mul]

/-- Linearise the disk inequality at the proposed n-th coefficient p on the circle. -/
private theorem disk_linear {g p : ℂ} {d : ℝ} (hd : d ≤ 1) (hd₀ : 0 ≤ d)
    (h : ‖g‖ ≤ d * ‖1 - (g - p)‖) :
    2 * (conj p * g + (d : ℂ) ^ 2 * (g - p)).re ≤ ‖p‖ ^ 2 + d ^ 2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hpos := mul_nonneg (show 0 ≤ 1 - d ^ 2 by nlinarith) (sq_nonneg ‖g - p‖)
  rw [mul_pow] at hh
  simp only [Complex.sq_norm, normSq_apply] at hh hpos ⊢
  simp only [add_re, mul_re, sub_re, one_re, pow_two,
    conj_re, conj_im, ofReal_re, ofReal_im, sub_im, one_im, mul_im] at hh hpos ⊢
  linarith only [hh, hpos]

/-- The nonconstant analytic part of the linearised expression. -/
private def remainder (a : ℂ) (d : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (‖a‖ : ℂ) ^ 2 * f z + (d : ℂ) ^ 2 * ((1 + a * z ^ n) * f z - a * z ^ n)

private theorem circle_linear {d : ℝ} (hd : d ≤ 1) (hd₀ : 0 ≤ d)
    {f : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1) (h : ‖f z‖ ≤ d * ‖1 - f z‖) (n : ℕ) (a : ℂ) :
    (conj a * (f z / z ^ n) + remainder a d n f z).re ≤ (‖a‖ ^ 2 + d ^ 2) / 2 := by
  let p := a * z ^ n
  let g := (1 + p) * f z
  have hzn : ‖z ^ n‖ = 1 := by simp [norm_pow, hz]
  have hpn : ‖p‖ = ‖a‖ := by unfold p; rw [norm_mul, hzn, mul_one]
  have hg : ‖g‖ ≤ d * ‖1 - (g - p)‖ := by
    have e : 1 - (g - p) = (1 + p) * (1 - f z) := by unfold g; ring
    unfold g at *
    rw [e, norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have he : conj p * g = conj a * (f z / z ^ n) + (‖a‖ : ℂ) ^ 2 * f z := by
    have e : conj (z ^ n) = (z ^ n)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [conj_mul', hzn, ofReal_one, one_pow]
    unfold g
    rw [← mul_assoc, mul_add, mul_one, conj_mul', hpn, add_mul]
    unfold p
    rw [map_mul, e, div_eq_mul_inv]
    ring
  have hl := disk_linear hd hd₀ hg
  rw [he, hpn, add_assoc] at hl
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact hl

/-- A sharp form of the coefficient estimate for f = u / (1 + u).
Only the boundary inequality |f| ≤ d |1 - f| is required. -/
theorem norm_coeff_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hf₀ : f 0 = 0) {d : ℝ} (hd₀ : 0 ≤ d) (hd : d ≤ 1)
    (h : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ d * ‖1 - f z‖)
    {n : ℕ} (hn : 0 < n) : ‖coeff f n‖ ≤ d := by
  let a := coeff f n
  let r := remainder a d n f
  let b (z : ℂ) := conj a * (f z / z ^ n)
  have hr : DifferentiableOn ℂ r (closedBall 0 1) := by
    unfold r remainder
    fun_prop
  have hr₀ : circleAverage r 0 1 = 0 := by
    have hc : DiffContOnCl ℂ r (ball 0 |(1 : ℝ)|) := by
      rw [abs_one]
      exact (hr.mono closure_ball_subset_closedBall).diffContOnCl
    rw [hc.circleAverage]
    simp [r, remainder, hf₀, zero_pow hn.ne']
  have hb₀ : circleAverage b 0 1 = (‖a‖ : ℂ) ^ 2 := by
    change circleAverage (fun z => conj a • (f z / z ^ n)) 0 1 = _
    rw [circleAverage_fun_smul, ← coeff_eq_circleAverage hf, smul_eq_mul]
    exact conj_mul' a
  have hrc := hr.continuousOn.mono sphere_subset_closedBall
  have hbc : ContinuousOn b (sphere 0 1) := by
    apply continuousOn_const.mul
    apply (hf.continuousOn.mono sphere_subset_closedBall).div (continuousOn_id.pow _)
    intro z hz
    have hnz : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    exact pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [id_eq, hnz]; exact one_ne_zero))
  have hs : ContinuousOn (fun z => b z + r z) (sphere 0 1) := hbc.add hrc
  have hi := (reCLM.continuous.comp_continuousOn hs).circleIntegrable zero_le_one
  have hle : circleAverage (reCLM ∘ (fun z => b z + r z)) 0 1 ≤ (‖a‖ ^ 2 + d ^ 2) / 2 := by
    apply circleAverage_mono_on_of_le_circle hi
    intro z hz
    rw [abs_one] at hz
    have hnz : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    exact circle_linear hd hd₀ hnz (h z hz) n a
  rw [reCLM.circleAverage_comp_comm (hs.circleIntegrable zero_le_one),
    circleAverage_fun_add (hbc.circleIntegrable zero_le_one) (hrc.circleIntegrable zero_le_one),
    hb₀, hr₀, add_zero, ← ofReal_pow, reCLM_apply, ofReal_re] at hle
  change ‖a‖ ≤ d
  nlinarith [norm_nonneg a]

end FourierInference
