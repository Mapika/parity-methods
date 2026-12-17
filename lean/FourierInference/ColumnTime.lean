module

public import FourierInference.ColumnContraction

/-!
# Time to small divergence

An integer criterion avoids rounding logarithms in the upper bound. The
halving estimate uses only Bernoulli's inequality.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

theorem power_half {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {b : ℕ} (hb : 4 ≤ a * b) :
    (1 - a / 4) ^ b ≤ 1 / 2 := by
  have hn : 0 ≤ 1 - a / 4 := by linarith
  have h₁ : 2 ≤ (1 + a / 4) ^ b :=
    le_trans (by linarith only [hb]) (one_add_mul_le_pow (a := a / 4) (by linarith) b)
  have h₂ : (1 - a / 4) ^ b * (1 + a / 4) ^ b ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith only [sq_nonneg a])
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (pow_nonneg hn b)]

theorem warmup {a n : ℝ} (ha : 0 < a) (hn : 0 ≤ n) {b : ℕ} (hb : 4 ≤ a * b) :
    n / ((↑(b * 32) : ℝ) + 1) ≤ a * n / 128 := by
  rw [div_le_iff₀ (by positivity), Nat.cast_mul, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hb hn, mul_nonneg ha.le hn]

theorem late_cost {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 4 ≤ a * b) (j : ℕ) :
    7 / ((↑(b * 32 + j) : ℝ) + 1) ≤ a / 4 * (7 / 32) := by
  rw [div_le_iff₀ (by positivity), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hb, ha, mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) j)]

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype I] [Nonempty I]
variable {v : I → G} (R : Reflection v) (A : ∀ x, Triples v x)

include R in
theorem after_warmup {a : ℝ} (ha : 0 < a) (hA : ∀ i, a ≤ (A i).density)
    {b : ℕ} (hb : 4 ≤ a * b) (j : ℕ) (x : I) :
    divergence v (b * 32 + j) x ≤
      7 / 32 + (1 - a / 4) ^ j * (a * Fintype.card I / 128) := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero, one_mul, Nat.add_zero]
    exact (divergence_bound v _ _).trans ((warmup ha (Nat.cast_nonneg _) hb).trans
      (le_add_of_nonneg_left (by norm_num)))
  | succ j ih =>
    apply ((A x).contraction R ha (hA x) (b * 32 + j) ih).trans
    rw [pow_succ]
    linarith only [late_cost ha hb j]

include R in
theorem small_divergence {a : ℝ} (ha : 0 < a) (hA : ∀ i, a ≤ (A i).density)
    {b h : ℕ} (hb : 4 ≤ a * b) (hh : a * Fintype.card I ≤ (2 : ℝ) ^ h) (x : I) :
    divergence v (b * (32 + h)) x ≤ 1 / 4 := by
  have ha' := (hA x).trans (A x).density_le
  have hn : 0 ≤ 1 - a / 4 := by linarith
  rw [Nat.mul_add]
  apply (after_warmup R A ha hA hb (b * h) x).trans
  rw [pow_mul]
  have H := pow_le_pow_left₀ (pow_nonneg hn b) (power_half ha ha' hb) h
  have B : (1 / 2 : ℝ) ^ h * (a * Fintype.card I) ≤ 1 := by
    rw [div_pow, one_pow, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hh
  linarith only [B, mul_le_mul_of_nonneg_right H
    (show 0 ≤ a * (Fintype.card I : ℝ) by positivity)]

end FourierInference.Column
