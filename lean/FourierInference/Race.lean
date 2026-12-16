module

public import FourierInference.Poisson

/-!
# A two-choice exponential race

One proposal is accepted by an alternating-series coin. Repeating until
acceptance gives step odds exp(Δ/m). This file checks the resulting
absorption probability and the quadratic bound for the mean number of
accepted steps from their first-step recurrences, including zero drift.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference

/-- The probability of at least k continuations is x^k/k!.
Return true for an even number of continuations. -/
theorem alternating_exp (x : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ)^k * (x^k / k.factorial)) (exp (-x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-x)).congr_fun fun k => by
    rw [neg_pow x, mul_div_assoc]

/-- Probability of moving down divided by probability of moving up. -/
theorem race_ratio (t : ℝ) :
    exp (-((1+t)/2)) / exp (-((1-t)/2)) = exp (-t) := by
  rw [← exp_sub]
  congr 1
  ring

variable {m : ℕ} {w : ℝ} {f : ℕ → ℝ}

/-- The walk runs between 0 and 2m. The ratio of step probabilities is
w = P(down)/P(up). -/
def WalkHarmonic (m : ℕ) (w : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ i, i+2 ≤ 2*m → f (i+2) - f (i+1) = w * (f (i+1) - f i)

theorem WalkHarmonic.midpoint (h : WalkHarmonic m w f) :
    (1+w^m) * f m = f (2*m) + w^m * f 0 := by
  have shift (i k : ℕ) (hi : i+k+1 ≤ 2*m) :
      f (i+k+1) - f (i+k) = w^k * (f (i+1) - f i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.add_assoc (i+k), h (i+k) (by omega), ih (by omega), pow_succ]
      ring
  have hh : f (m+m) - f m = w^m * (f m - f 0) := by
    calc
      _ = ∑ i ∈ range m, (f (m+(i+1)) - f (m+i)) := by
        simpa using (sum_range_sub (fun k => f (m+k)) m).symm
      _ = w^m * ∑ i ∈ range m, (f (i+1) - f i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [← Nat.add_assoc, Nat.add_comm m i]
        exact shift i m (by omega)
      _ = _ := by rw [sum_range_sub]
  rw [two_mul]
  linarith

/-- A log-odds signal Δ at scale m yields the precise logistic law at exit. -/
theorem race_probability (hm : 0 < m) (Δ : ℝ)
    (h : WalkHarmonic m (exp (-(Δ / m))) f) (h₀ : f 0 = 0) (h₂ : f (2*m) = 1) :
    f m = exp Δ / (1 + exp Δ) := by
  have hh := h.midpoint
  rw [h₀, h₂, mul_zero, add_zero, ← exp_nat_mul, mul_neg,
    mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0), exp_neg] at hh
  have hp := exp_pos Δ
  field_simp at hh ⊢
  linarith

theorem walk_polynomial (hw : 0 ≤ w) (m : ℕ) :
    (1-w^2)*(1-w^m) ≤ (m : ℝ)*(1-w)^2*(1+w^m) := by
  have aux (n : ℕ) : 0 ≤ 1 - w^n + (n : ℝ)*(w-1)*w^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have h : 0 ≤ ((n : ℝ)+1)*(w-1)^2*w^n := by positivity
      linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ w m, Nat.cast_succ]
    linarith [mul_nonneg (sq_nonneg (1-w)) (aux m)]

/-- Bound the solution of the expected-duration recurrence. -/
theorem race_duration (hw : 0 ≤ w) (h₀ : f 0 = 0) (h₂ : f (2*m) = 0)
    (h : ∀ i, i+2 ≤ 2*m → (1+w)*f (i+1) = 1+w + f (i+2) + w*f i) :
    f m ≤ (m : ℝ)^2 := by
  by_cases hh : w = 1
  · subst w
    have hu : WalkHarmonic m 1 (fun i => f i + (i : ℝ)^2) := by
      intro i hi
      push_cast
      linarith [h i hi]
    have hm := hu.midpoint
    rw [h₀, h₂, one_pow] at hm
    push_cast at hm
    linarith
  have hu : WalkHarmonic m w (fun i => (1-w)*f i + (1+w)*i) := by
    intro i hi
    push_cast
    linear_combination -(1-w) * h i hi
  have hm := hu.midpoint
  rw [h₀, h₂] at hm
  push_cast at hm
  have hp : 0 < (1-w)^2*(1+w^m) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hh))) (by positivity)
  apply le_of_mul_le_mul_left _ hp
  have hh' := mul_le_mul_of_nonneg_left (walk_polynomial hw m) (Nat.cast_nonneg (α := ℝ) m)
  linarith [congrArg (fun x => (1-w)*x) hm]

end FourierInference
