module

public import FourierInference.JointFailure

/-!
# Linearizing an arbitrary homogeneous polynomial on the cube

Use the derivative divided by the degree to distinguish one child from
the other factors. The weights can be signed. Repeated addresses are allowed.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

structure Tensor (I E : Type*) (r : ℕ) [Fintype E] where
  address : I → E → Fin r → I
  coef : I → E → ℝ
  loss : I → ℝ
  nonneg : ∀ i, 0 ≤ loss i
  mass : ∀ i, ∑ e, |coef i e| ≤ 1 - loss i

namespace Tensor

variable {I E : Type*} [Fintype E] {r : ℕ} [NeZero r]
variable (T : Tensor I E r)

def top (u : I → ℝ) (i : I) := ∑ e, T.coef i e * product u (T.address i e)

def step (u v : I → ℝ) (i : I) := ∑ e, T.coef i e * derivative u v (T.address i e)

omit [NeZero r] in
theorem top_bound {u : I → ℝ} (hu : ∀ i, |u i| ≤ 1) (i : I) :
    |T.top u i| ≤ 1 - T.loss i := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum ?_) (T.mass i)
  intro e _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (product_bound hu _)

theorem step_self (u : I → ℝ) : T.step u u = T.top u := by
  ext i
  simp only [step, top, derivative_self]

omit [NeZero r] in
theorem step_sub (u v w : I → ℝ) : T.step u (v-w) = T.step u v - T.step u w := by
  ext i
  simp only [step, derivative_sub, mul_sub, Pi.sub_apply, sum_sub_distrib]

theorem step_bound {u v : I → ℝ} (hu : ∀ i, |u i| ≤ 1)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hv : ∀ i, |v i| ≤ A * (1 - |u i|) + c) (i : I) :
    (r : ℝ) * |T.step u v i| ≤ A * (1 - T.loss i - |T.top u i|) + r * c := by
  let f (e : E) := T.address i e
  have H (e : E) :
      r * |T.coef i e * derivative u v (f e)| ≤
        (A + r*c) * |T.coef i e| - A * |T.coef i e * product u (f e)| := by
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul_of_nonneg_left (derivative_bound hu hA hc hv (f e))
      (abs_nonneg (T.coef i e))]
  have hh := sum_le_sum (s := univ) (fun e _ => H e)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum] at hh
  have hw := T.mass i
  have h₀ : (∑ e, |T.coef i e|) ≤ 1 := by linarith only [hw, T.nonneg i]
  have h₁ := mul_le_mul_of_nonneg_left hw hA
  have h₂ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (r:ℝ) * c by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs (fun e => T.coef i e * product u (f e)) univ) hA
  have h₄ := mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs (fun e => T.coef i e * derivative u v (f e)) univ)
      (Nat.cast_nonneg (α := ℝ) r)
  unfold top step
  unfold f at h₃ h₄ hh
  linarith only [hh, h₁, h₂, h₃, h₄]

theorem iter_unit {u : I → ℝ} (hu : ∀ i, |u i| ≤ 1) (s : ℕ) (i : I) :
    |(T.step u)^[s] u i| ≤ 1 := by
  induction s generalizing i with
  | zero => exact hu i
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    have hv (j : I) : |(T.step u)^[s] u j| ≤ 0 * (1 - |u j|) + 1 := by simpa using ih j
    have H := T.step_bound hu (le_refl 0) zero_le_one hv i
    have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
    apply le_of_mul_le_mul_left _ hr
    simpa using H

end Tensor
end FourierInference.Joint
