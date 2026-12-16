module

public import FourierInference.Threshold
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The threshold uniform in the radial discount

The critical point comes from a second and higher power of one
monomial. Terms starting with a third or higher power obey the simpler
bound throughout a slightly larger region.
-/

open Finset Real Set

@[expose] public section

noncomputable section
namespace FourierInference

variable {δ x y : ℝ}

theorem scalarTail_deriv (n : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun t => scalarTail t n) (x^n/(1-x)) x := by
  have hh : 0 < 1-x := by linarith
  induction n with
  | zero =>
    simp only [scalarTail_zero]
    convert (((hasDerivAt_id' x).const_sub 1).log hh.ne').neg using 1
    simp [neg_div, one_div]
  | succ n ih =>
    simp only [scalarTail_succ]
    convert ih.sub (((hasDerivAt_id' x).fun_pow (n+1)).div_const ((n : ℝ)+1)) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

/-- The gap to the logarithm when the first retained multiple is n+1. -/
def discountGap (δ : ℝ) (n : ℕ) (x : ℝ) :=
  -log (1-δ*x^(n+1)) - ((n : ℝ)+1)*scalarTail (δ*x) n

@[simp] theorem discountGap_zero (δ : ℝ) (n : ℕ) : discountGap δ n 0 = 0 := by
  have h (r : ℕ) : scalarTail 0 r = 0 := by simp [scalarTail]
  simp [discountGap,h]

theorem discountGap_deriv (hd : 0 ≤ δ) (hd' : δ < 1) (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (discountGap δ n)
      ((((n : ℝ)+1)*δ*x^n) / ((1-δ*x^(n+1))*(1-δ*x)) *
        (1 - δ*x + (δ*x)^(n+1) - δ^n)) x := by
  have hu : 0 < 1-δ*x^(n+1) :=
    sub_pos.mpr ((mul_le_of_le_one_right hd (pow_le_one₀ hx.1 hx.2)).trans_lt hd')
  have hv := (mul_le_of_le_one_right hd hx.2).trans_lt hd'
  have hg : 0 < 1-δ*x := sub_pos.mpr hv
  have hh := ((((hasDerivAt_id' x).fun_pow (n+1)).const_mul δ).const_sub 1).log hu.ne'
  have hs := (scalarTail_deriv n hv).comp x ((hasDerivAt_id' x).const_mul δ)
  convert hh.neg.sub (hs.const_mul ((n : ℝ)+1)) using 1
  · rfl
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,mul_one]
  rw [pow_succ (δ*x),mul_pow]
  field_simp
  ring

theorem discount_high_powers (hd : 0 ≤ δ) (hd' : δ ≤ 7/9) {y : ℝ} (hy : 0 ≤ y)
    (n : ℕ) (hn : 2 ≤ n) : δ^n ≤ 1 - y + y^(n+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : 0 ≤ (y-29/50)^2 * (y+2*(29/50)) := by positivity
    norm_num
    nlinarith
  | succ k hk ih =>
    have hu : δ^k ≤ δ^2 := pow_le_pow_of_le_one hd (by linarith) hk
    have hu' : 0 ≤ 1-δ-δ^k/4 := by nlinarith
    rw [pow_succ δ k, pow_succ y (k+1)]
    nlinarith [sq_nonneg (1-y-δ^k/2), mul_le_mul_of_nonneg_right ih hy,
      mul_nonneg (pow_nonneg hd k) hu']

theorem discountGap_high (hd : 0 ≤ δ) (hd' : δ ≤ 7/9) {n : ℕ} (hn : 2 ≤ n)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ discountGap δ n x := by
  have hd₁ : δ < 1 := by linarith
  have hm : MonotoneOn (discountGap δ n) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx => (discountGap_deriv hd hd₁ n hx).continuousAt.continuousWithinAt)
      (fun x hx => (discountGap_deriv hd hd₁ n (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hu := interior_subset hz
    rw [(discountGap_deriv hd hd₁ n hu).deriv]
    have hx := hu.1
    have hp : 0 < 1-δ*z^(n+1) :=
      sub_pos.mpr ((mul_le_of_le_one_right hd (pow_le_one₀ hu.1 hu.2)).trans_lt hd₁)
    have hq : 0 < 1-δ*z := sub_pos.mpr ((mul_le_of_le_one_right hd hu.2).trans_lt hd₁)
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (discount_high_powers hd hd' (mul_nonneg hd hx) n hn))
  simpa only [discountGap_zero] using hm (left_mem_Icc.mpr zero_le_one) hx hx.1

end FourierInference
