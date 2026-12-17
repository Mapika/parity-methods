module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Means on a finite alphabet

Elementary moment identities, including the conditional mean bound in a form
that also works when the conditioning event has probability zero.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I : Type*} [Fintype G] [Fintype I]

def moment (p f : G → ℝ) : ℝ := ∑ s, p s * f s

def energy (p f : G → ℝ) : ℝ := moment p fun s => f s ^ 2

theorem moment_nonneg {p f : G → ℝ} (hp : ∀ s, 0 ≤ p s) (hf : ∀ s, 0 ≤ f s) :
    0 ≤ moment p f :=
  sum_nonneg fun s _ => mul_nonneg (hp s) (hf s)

theorem energy_nonneg {p : G → ℝ} (hp : ∀ s, 0 ≤ p s) (f : G → ℝ) :
    0 ≤ energy p f := moment_nonneg hp (fun _ => sq_nonneg _)

theorem moment_mono {p f g : G → ℝ} (hp : ∀ s, 0 ≤ p s) (h : ∀ s, f s ≤ g s) :
    moment p f ≤ moment p g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hp s)

theorem moment_add (p f g : G → ℝ) :
    moment p (fun s => f s + g s) = moment p f + moment p g := by
  simp only [moment, mul_add, sum_add_distrib]

theorem moment_sub (p f g : G → ℝ) :
    moment p (fun s => f s - g s) = moment p f - moment p g := by
  simp only [moment, mul_sub, sum_sub_distrib]

theorem moment_scale (p f : G → ℝ) (a : ℝ) :
    moment p (fun s => a * f s) = a * moment p f := by
  simp only [moment, mul_sum, mul_left_comm (p _) a]

theorem moment_const {p : G → ℝ} (h : ∑ s, p s = 1) (a : ℝ) :
    moment p (fun _ => a) = a := by
  rw [moment, ← sum_mul, h, one_mul]

theorem moment_avg (p : G → ℝ) (f : I → G → ℝ) :
    moment p (fun s => 𝔼 i, f i s) = 𝔼 i, moment p (f i) := by
  simp only [moment, mul_expect, expect_sum_comm]

theorem moment_sum (p : G → ℝ) (f : I → G → ℝ) :
    moment p (fun s => ∑ i, f i s) = ∑ i, moment p (f i) := by
  simp only [moment, mul_sum]
  exact sum_comm

theorem avg_comp (e : I ≃ I) (f : I → ℝ) :
    (𝔼 i, f (e i)) = 𝔼 i, f i :=
  Fintype.expect_equiv e _ _ fun _ => rfl

theorem avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i) ≤ 𝔼 i, g i := expect_le_expect fun i _ => h i

theorem avg_ext {f g : I → ℝ} (h : ∀ i, f i = g i) :
    (𝔼 i, f i) = 𝔼 i, g i := expect_congr rfl fun i _ => h i

theorem avg_square (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ℝ)
    (hx : (𝔼 i, w i) * x = 𝔼 i, w i * f i) :
    (𝔼 i, w i) * x ^ 2 ≤ 𝔼 i, w i * f i ^ 2 := by
  calc
    _ = 2 * x * (𝔼 i, w i * f i) - (𝔼 i, w i) * x ^ 2 := by rw [← hx]; ring
    _ ≤ _ := by
      rw [mul_expect, expect_mul, ← expect_sub_distrib]
      apply avg_mono
      intro i
      linarith only [mul_nonneg (hw i) (sq_nonneg (f i - x))]

theorem sum_square (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i ≤ 1) :
    (∑ i, w i * f i) ^ 2 ≤ ∑ i, w i * f i ^ 2 := by
  let a := ∑ i, w i * f i
  calc
    _ ≤ 2 * a * (∑ i, w i * f i) - (∑ i, w i) * a ^ 2 := by
      change a ^ 2 ≤ 2 * a * a - _
      linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg a)]
    _ ≤ _ := by
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      linarith only [mul_nonneg (hw i) (sq_nonneg (f i - a))]

theorem center_bound [Nonempty I] (h : I → ℝ) :
    (𝔼 i, (h i - 𝔼 j, h j) ^ 2) ≤ 𝔼 i, h i ^ 2 := by
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
    Fintype.expect_const]
  nlinarith [sq_nonneg (𝔼 i, h i)]

end FourierInference.Column
