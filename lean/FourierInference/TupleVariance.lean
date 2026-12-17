module

public import FourierInference.TupleKernel

/-!
# A mean square bound for overlapping tuples

Allow arbitrary correlations between entries of one tuple. Only its marginal
probabilities are bounded. The estimate includes signed functions of the
whole edge, which need not be determined by the sampled entries.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] {h : ℕ}

def Spread (A : E → Fin h → I) (B : ℝ) : Prop :=
  ∀ i a, (𝔼 e, atom (A e i) a) ≤ B

theorem inj_spread (A : E → Fin h → I) (ha : ∀ i, Function.Injective fun e => A e i) :
    Spread A (Fintype.card I / (Fintype.card E : ℝ)) := by
  intro i a
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hx : ∃ e, A e i = a
  · obtain ⟨j, rfl⟩ := hx
    have hx (e : E) : A e i = A j i ↔ e = j := (ha i).eq_iff
    rw [sum_eq_single j]
    · simp [atom]
    · exact fun e _ he => ite_eq_right (mt (hx e).mp he)
    · simp
  · have hx' (e : E) : A e i ≠ a := fun hj => hx ⟨e, hj⟩
    simp [atom, hx']

def variance (D h s : ℕ) (B : ℝ) :=
  h * ((B + 1) / (s + 1 : ℝ)) * (1 + (D : ℝ) / (s + 1))^(h - 1)

theorem variance_nonneg {B : ℝ} (hb : 0 ≤ B) (D h s : ℕ) :
    0 ≤ variance D h s B := by unfold variance; positivity

variable [Nonempty I] [Nonempty E] {s : ℕ} {B : ℝ}

theorem cov_row {A : E → Fin h → I} (hb : 0 ≤ B) (ha : Spread A B)
    (a : Fin h → I) (s : ℕ) :
    (𝔼 e, |cov s a (A e)|) ≤ variance (Fintype.card I) h s B := by
  simp only [cov_eq]
  have H (i : Fin h) :
      (𝔼 e, |kernel s (a i) (A e i) - 1|) ≤ (B+1) / (s+1 : ℝ) := by
    have H₀ (e : E) : |kernel s (a i) (A e i) - 1| ≤
        (atom (A e i) (a i) + 1) / (s+1 : ℝ) := by
      have hn : 0 ≤ atom (A e i) (a i) := by unfold atom; split <;> positivity
      rw [kernel, add_sub_cancel_left, abs_div, abs_of_pos (show (0:ℝ) < s + 1 by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [abs_le]
      constructor <;> linarith
    apply (avg_mono H₀).trans
    rw [← expect_div, expect_add_distrib, Fintype.expect_const]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add_left (ha i (a i)) _
  simpa only [variance, card_univ, Fintype.card_fin] using
    product_error univ (fun i e => kernel s (a i) (A e i))
      (show 1 ≤ 1 + (Fintype.card I : ℝ) / (s+1) by
        exact le_add_of_nonneg_right (by positivity)) (by positivity)
      (fun i e => kernel_abs _ _ _) H

def diff (A : E → Fin h → I) (y : E → ℝ) (W : Pools I h s) :=
  𝔼 e, (weight (A e) W - 1) * y e

omit [Nonempty I] [Nonempty E] in
theorem expand_sq (A : E → Fin h → I) (y : E → ℝ) (s : ℕ) :
    (𝔼 W : Pools I h s, diff A y W ^ 2) =
      𝔼 i, 𝔼 j, cov s (A i) (A j) * (y i * y j) := by
  simp only [diff, sq, Fintype.expect_mul_expect]
  rw [expect_comm]
  apply avg_ext
  intro i
  rw [expect_comm]
  apply avg_ext
  intro j
  rw [cov, expect_mul]
  exact avg_ext fun _ => by ring

/-- Scalar form of the pool estimate. Apply it in each orthogonal coordinate
and sum to get the vector version. -/
theorem estimate {A : E → Fin h → I} (hb : 0 ≤ B) (ha : Spread A B)
    (y : E → ℝ) (s : ℕ) :
    (𝔼 W : Pools I h s, diff A y W ^ 2) ≤
      variance (Fintype.card I) h s B * (𝔼 e, y e ^ 2) := by
  let V := variance (Fintype.card I) h s B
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
    exact mul_le_mul_of_nonneg_right (cov_row hb ha (A i) s) (sq_nonneg _)
  have he : (𝔼 i, 𝔼 j, L j i) = 𝔼 i, 𝔼 j, L i j := by rw [expect_comm]
  have Q := avg_mono (fun i => avg_mono (H i))
  simp only [← mul_expect, expect_add_distrib, he] at Q
  rw [expand_sq]
  unfold V at J
  linarith only [J, Q]

end FourierInference.Tuple
