module

public import FourierInference.JointLinearization

/-!
# A boundary estimate for the corrected fixed point

If a vector nearly solves the critical equation in the cube, the
linearization moves boundary coordinates slowly. The estimate is quadratic
in the power, independent of the number of coordinates.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

theorem direction {r u p w h : ℝ} (hr : 1 ≤ r) (hh : 0 ≤ h) (hu : |u| ≤ 1)
    (hw : 0 ≤ w) (hp : |p| ≤ 1-w)
    (he : |r*u-p| ≤ r-1+r*h+w/2) :
    1-w-|p| ≤ r*(1-|u|+h) ∧ |p-u| ≤ 2*r*(1-|u|+h) := by
  have H := abs_sub_abs_le_abs_sub (r*u) p
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)] at H
  have h₀ : 1-|p| ≤ r*(1-|u|+h)+w/2 := by linarith
  have h₁ : w/2 ≤ r*(1-|u|+h) := by linarith
  have h₂ : 1-|u| ≤ r*(1-|u|+h) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu),
      mul_nonneg (show 0 ≤ r by linarith) hh]
  constructor
  · linarith
  rw [abs_sub_le_iff]
  obtain ⟨hl,hu'⟩ := abs_le.mp he
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  rcases le_total 0 u with hpos|hneg
  · rw [abs_of_nonneg hpos] at *
    constructor <;> linarith
  · rw [abs_of_nonpos hneg] at *
    constructor <;> linarith

namespace Tensor

variable {I E : Type*} [Fintype E] {r : ℕ} [NeZero r]
variable (T : Tensor I E r)

theorem power_bound {u : I → ℝ} (hu : ∀ i, |u i| ≤ 1) {h : ℝ} (hh : 0 ≤ h)
    (he : ∀ i, |r * u i - T.top u i| ≤ r-1+r*h+T.loss i/2)
    (s : ℕ) (i : I) :
    |(T.step u)^[s] u i - u i| ≤
       2*r*s*(1-|u i|) + r*s*((s : ℝ)+1)*h := by
  have hr : 1 ≤ (r : ℝ) := by exact_mod_cast NeZero.one_le (n := r)
  have hp := lt_of_lt_of_le zero_lt_one hr
  have hd (j : I) := direction hr hh (hu j) (T.nonneg j) (T.top_bound hu j) (he j)
  induction s generalizing i with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    let A : ℝ := 2*r*s
    let c : ℝ := r*s*((s:ℝ)+1)*h
    have hA : 0 ≤ A := by unfold A; positivity
    have hc : 0 ≤ c := by unfold c; positivity
    have hv (j : I) : |((T.step u)^[s] u-u) j| ≤ A*(1-|u j|)+c := ih j
    have H := T.step_bound hu hA hc hv i
    rw [T.step_sub, T.step_self, Pi.sub_apply] at H
    have H' : |T.step u ((T.step u)^[s] u) i - T.top u i| ≤ A*(1-|u i|+h)+c := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [H, mul_le_mul_of_nonneg_left (hd i).1 hA]
    apply (abs_sub_le _ (T.top u i) _).trans
    apply (add_le_add H' (hd i).2).trans
    unfold A c
    push_cast
    exact le_of_eq (by ring)

end Tensor
end FourierInference.Joint
