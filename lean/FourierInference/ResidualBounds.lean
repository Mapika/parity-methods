module

public import FourierInference.ResidualExample

/-!
# Finite inequalities in the testing argument

These theorems check the numerical part of the proof after the geometric
and operator estimates have been supplied.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Residual

/-- From the two slot errors and the Cauchy bound to a bound on the test. -/
theorem transfer {h w P Q Z : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w) (hq : 0 ≤ Q)
    (hp : P ≤ h ^ 2 + w * h) (hz : h ^ 2 - w * h ≤ Z)
    (hcs : Z ^ 2 ≤ P * Q ^ 2) : h ≤ Q + 2 * w := by
  by_contra! hbig
  have hn : 0 ≤ (h + w) * Q := by positivity
  have h₀ : (h + w) * Q < h ^ 2 - w * h := by
    nlinarith only [mul_pos (show 0 < h by linarith) (sub_pos.mpr hbig),
      mul_nonneg hw (show 0 ≤ h - Q by linarith)]
  have he := pow_lt_pow_left₀ (h₀.trans_le hz) hn (show (2 : ℕ) ≠ 0 by decide)
  rw [mul_pow] at he
  have hp' : P ≤ (h + w) ^ 2 := by
    nlinarith only [hp, sq_nonneg w, mul_nonneg hw hh]
  exact (not_lt_of_ge (hcs.trans (mul_le_mul_of_nonneg_right hp' (sq_nonneg _)))) he

/-- The gap capping the menu fluctuation in the penalized proof. -/
theorem deficit {H Δ C r : ℝ} (hh : 1 / 4 ≤ H) (hd : 0 ≤ Δ) (hr : 0 < r)
    {z : ℝ} (hz : z ^ 2 ≤ Δ / r) :
    -(1 / 2) * Δ * H + C * z ≤ 2 * C ^ 2 / r := by
  rw [le_div_iff₀ hr]
  rw [le_div_iff₀ hr] at hz
  have hc := mul_le_mul_of_nonneg_right hh (mul_nonneg hd hr.le)
  nlinarith only [sq_nonneg (z * r - 4 * C), hc, mul_le_mul_of_nonneg_right hz hr.le]

/-- Unroll a length-dependent recurrence. The additive cost is split between
a fixed sampling error and a geometric reference error. -/
theorem accumulate (F : ℕ → ℝ) (b c q : ℝ) (n : ℕ) (hb : 1 ≤ b) (hc : 0 ≤ c)
    (step : ∀ j < n, F j ≤ b * F (j + 1) + c + q * (1 / (2 * b)) ^ j) :
    F 0 ≤ b ^ n * F n + n * b ^ n * c + 2 * q * (1 - (1 / 2) ^ n) := by
  have hpos : 0 < b := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun j hj => step j (by omega))
    have hnew := mul_le_mul_of_nonneg_left (step n (by omega)) (pow_nonneg hpos.le n)
    have hcancel : b ^ n * (1 / (2 * b)) ^ n = (1 / 2) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hc' : (n : ℝ) * b ^ n * c + b ^ n * c ≤ ((n : ℝ) + 1) * b ^ (n + 1) * c := by
      rw [show (n : ℝ) * b ^ n * c + b ^ n * c = ((n : ℝ) + 1) * b ^ n * c by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb (Nat.le_succ n)) (by positivity)) hc
    rw [Nat.cast_succ, pow_succ (1 / 2 : ℝ), pow_succ b]
    rw [pow_succ b] at hc'
    linarith only [h, hnew, hc', congrArg (fun x : ℝ => q * x) hcancel]

theorem final_cost (F : ℕ → ℝ) (b c q : ℝ) (n : ℕ) (hb : 1 ≤ b)
    (hc : 0 ≤ c) (hq : 0 ≤ q)
    (step : ∀ j < n, F j ≤ b * F (j + 1) + c + q * (1 / (2 * b)) ^ j)
    (first : b ^ n * F n ≤ 1 / 64) (second : n * b ^ n * c ≤ 1 / 64)
    (third : q ≤ 1 / 128) :
    F 0 ≤ 3 / 64 := by
  have h := accumulate F b c q n hb hc step
  linarith only [h, first, second, third,
    mul_nonneg hq (pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n)]

end FourierInference.Residual
