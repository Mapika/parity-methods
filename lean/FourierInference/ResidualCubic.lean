module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Subtraction of a trilinear prediction error

A row can have repeated triples and signed coefficients. The estimates use the
absolute mass before combining them. No symmetry assumption is required.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Residual

variable {I E : Type*}

/-- An ordered list of weighted cubic terms. -/
structure Row (I E : Type*) where
  coeff : E → ℝ
  first : E → I
  second : E → I
  third : E → I

variable [Fintype E]

namespace Row

def mass (A : Row I E) := ∑ e, |A.coeff e|

def form (A : Row I E) (x y z : I → ℝ) :=
  ∑ e, A.coeff e * x (A.first e) * y (A.second e) * z (A.third e)

theorem mass_nonneg (A : Row I E) : 0 ≤ A.mass :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem estimate (A : Row I E) (x y z : I → ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ b) (hz : ∀ i, |z i| ≤ c) :
    |A.form x y z| ≤ A.mass * a * b * c := by
  unfold form mass
  simp only [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  simp only [abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hx (A.first e)) (abs_nonneg (A.coeff e))
  have h₂ := mul_le_mul h₁ (hy (A.second e)) (abs_nonneg _) (by positivity)
  exact mul_le_mul h₂ (hz (A.third e)) (abs_nonneg _) (by positivity)

theorem diagonal (A : Row I E) (x : I → ℝ) {a : ℝ} (ha : 0 ≤ a) (hx : ∀ i, |x i| ≤ a) :
    |A.form x x x| ≤ A.mass * a ^ 3 := by
  convert A.estimate x x x ha ha ha hx hx hx using 1
  ring

/-- Only one factor of each term needs to be expanded recursively. -/
theorem telescope (A : Row I E) (z v : I → ℝ) :
    A.form z z z - A.form (z - v) (z - v) (z - v) =
      A.form v z z + A.form (z - v) v z + A.form (z - v) (z - v) v := by
  simp only [form, Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem three_cost (A : Row I E) (z v : I → ℝ) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : ∀ i, |z i| ≤ 1) (hv : ∀ i, |v i| ≤ c)
    (he : ∀ i, |(z - v) i| ≤ a) :
    |A.form v z z| + |A.form (z - v) v z| + |A.form (z - v) (z - v) v| ≤
      A.mass * (1 + a + a ^ 2) * c := by
  have h := add_le_add (add_le_add
    (A.estimate v z z hc zero_le_one zero_le_one hv hz hz)
    (A.estimate (z - v) v z ha hc zero_le_one he hv hz))
    (A.estimate (z - v) (z - v) v ha ha hc he he hv)
  exact h.trans (le_of_eq (by ring))

end Row

def scale (a : ℝ) := 1 - a + a ^ 2

theorem scale_pos (a : ℝ) : 0 < scale a := by
  unfold scale
  nlinarith only [sq_nonneg (2 * a - 1)]

theorem threshold (a : ℝ) : a * (1 - a) ≤ 1 / 4 := by
  nlinarith only [sq_nonneg (2 * a - 1)]

theorem threshold_eq {a : ℝ} : a * (1 - a) = 1 / 4 ↔ a = 1 / 2 := by
  constructor
  · intro h
    have hz : (2 * a - 1) ^ 2 = 0 := by linarith
    have he := sq_eq_zero_iff.mp hz
    linarith
  · rintro rfl
    norm_num

end FourierInference.Residual
