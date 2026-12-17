module

public import FourierInference.JointMoment

/-!
# Inserting a tuple with bounded subset probabilities

Scalar variance and the conditional first moment of a new tuple. The
sampling labels are uniform indices and may repeat the same value.
The overlap condition ranges over every subset of slots.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] {h : ℕ} {L : ℝ}

def Subsets (A : E → Fin h → I) (L : ℝ) : Prop :=
  ∀ a : Fin h → I, Moments (fun i e => atom (A e i) (a i)) L

def price (h s : ℕ) (L : ℝ) : ℝ := (1 + (1+L) / (s+1 : ℝ))^h - 1

theorem price_nonneg (h s : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ price h s L :=
  sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

variable [Nonempty I] [Nonempty E]

theorem row_bound {A : E → Fin h → I} (ha : Subsets A L)
    (a : Fin h → I) (s : ℕ) :
    (𝔼 e, |cov s a (A e)|) ≤ price h s L := by
  let X (i : Fin h) (e : E) := atom (A e i) (a i)
  have he (i : Fin h) (e : E) :
      |kernel s (a i) (A e i) - 1| ≤ (1 + X i e) / (s+1 : ℝ) := by
    have hn : 0 ≤ X i e := by unfold X atom; split <;> positivity
    rw [kernel, add_sub_cancel_left, abs_div, abs_of_pos (show (0:ℝ) < s + 1 by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change |X i e - 1| ≤ 1 + X i e
    rw [abs_le]
    constructor <;> linarith
  have H := (((ha a).add_one).divide (s+1 : ℝ) (by positivity)).control
    (Y := fun i e => kernel s (a i) (A e i)) he univ
  simpa only [cov_eq, card_univ, Fintype.card_fin, price] using H

theorem inserted_mean {A : E → Fin h → I} (ha : Subsets A L)
    (a : Fin h → I) (s : ℕ) :
    (𝔼 W : Pools I h s, weight a W * (𝔼 e, weight (A e) W)) ≤ 1 + price h s L := by
  simp only [mul_expect]
  rw [expect_comm]
  have H (e : E) : (𝔼 W : Pools I h s, weight a W * weight (A e) W) =
      1 + cov s a (A e) := by
    rw [weight_pair, cov_eq]
    ring
  simp only [H, expect_add_distrib, Fintype.expect_const]
  linarith only [row_bound ha a s, avg_mono (fun e => le_abs_self (cov s a (A e)))]

theorem subset_variance {A : E → Fin h → I} (ha : Subsets A L)
    (y : E → ℝ) (s : ℕ) :
    (𝔼 W : Pools I h s, diff A y W ^ 2) ≤
      price h s L * (𝔼 e, y e ^ 2) := by
  let V := price h s L
  let L (i j : E) := |cov s (A i) (A j)| * y i ^ 2
  have H (i j : E) : 2 * (cov s (A i) (A j) * (y i * y j)) ≤ L i j + L j i := by
    unfold L
    rw [cov_symm s (A j) (A i)]
    by_cases h : 0 ≤ cov s (A i) (A j)
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg h (sq_nonneg (y i - y j))]
    · rw [abs_of_neg (not_le.mp h)]
      linarith only [mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (sq_nonneg (y i + y j))]
  have J : (𝔼 i, 𝔼 j, L i j) ≤ V * (𝔼 i, y i ^ 2) := by
    rw [mul_expect]
    apply avg_mono
    intro i
    unfold L
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_right (row_bound ha (A i) s) (sq_nonneg _)
  have he : (𝔼 i, 𝔼 j, L j i) = 𝔼 i, 𝔼 j, L i j := by rw [expect_comm]
  have Q := avg_mono (fun i => avg_mono (H i))
  simp only [← mul_expect, expect_add_distrib, he] at Q
  rw [expand_sq]
  unfold V at J
  linarith only [J, Q]
end FourierInference.Joint
