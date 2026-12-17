module

public import FourierInference.TupleSimplex

/-!
# Stability at a tangent fixed point

At the endpoint the linearized multiplier may be one. A quadratic
remainder suffices when pruning costs an inverse square of the depth.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

variable {a t d e b η : ℝ} {r j R : ℕ}

theorem lip_power (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : a+t ≤ 1) (r : ℕ) :
    (a+t)^r ≤ a^r + r*t := by
  induction r with
  | zero => simp
  | succ r ih =>
    have H := mul_le_mul_of_nonneg_right ih ha
    have H' := mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith : 0 ≤ a+t) hu
      (n := r)) ht
    have L := mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith)
      (by positivity : 0 ≤ (r:ℝ)*t)
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith only [H, H', L]

theorem quadratic_power (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : a+t ≤ 1) (r : ℕ) :
    (a+t)^(r+1) ≤ a^(r+1) + (r+1:ℝ)*a^r*t + (r+1:ℝ)^2*t^2 := by
  induction r with
  | zero => simp; nlinarith
  | succ r ih =>
    have H := mul_le_mul_of_nonneg_right ih ha
    have H' := mul_le_mul_of_nonneg_right (lip_power ha ht hu (r+1)) ht
    have L := mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith)
      (by positivity : 0 ≤ ((r:ℝ)+1)^2*t^2)
    rw [Nat.cast_succ] at H' ⊢
    rw [pow_succ _ (r+1), pow_succ _ (r+1)]
    rw [pow_succ a r] at H H' ⊢
    linarith only [H, H', L, sq_nonneg t, show 0 ≤ (r:ℝ)*t^2 by positivity]

def tick (b : ℝ) (R : ℕ) := b / ((R:ℝ)+1)^2

structure Stable (a b e η : ℝ) (r R : ℕ) : Prop where
  nn : 0 ≤ a
  gap : a + b < 1
  width : 0 ≤ b
  scale : 0 < 1-e
  fixed : e + a^(r+1) ≤ (1-e)*a
  slope : (r+1:ℝ)*a^r ≤ 1-e
  narrow : 2*(r+1:ℝ)^2*b ≤ 1-e
  pruning : 0 ≤ η
  small : 4*η ≤ (1-e)*tick b R

namespace Stable

variable (H : Stable a b e η r R)
include H

theorem tick_nn : 0 ≤ tick b R := by
  have := H.width
  unfold tick
  positivity

theorem up (hj : j ≤ R) : (j:ℝ)*tick b R ≤ b := by
  have hj' : (j:ℝ) ≤ R := by exact_mod_cast hj
  have H' : (j:ℝ) ≤ (R+1:ℝ)^2 := by nlinarith
  unfold tick
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm b]
  exact mul_le_mul_of_nonneg_right H' H.width

theorem quadratic (hj : j ≤ R) :
    2*(r+1:ℝ)^2*((j:ℝ)*tick b R)^2 ≤ (1-e)*tick b R := by
  have K : (j:ℝ)^2*tick b R ≤ b := by
    have hj' : (j:ℝ) ≤ (R:ℝ)+1 := by exact_mod_cast (show j ≤ R+1 by omega)
    unfold tick
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm b]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj' 2) H.width
  rw [mul_pow, pow_two (tick _ _), ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ H.tick_nn
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left K (by positivity)).trans H.narrow

theorem advance (hj : j ≤ R) :
    e + 2*η + (a+(j:ℝ)*tick b R)^(r+1) ≤
      (1-e)*(a+((j:ℝ)+1)*tick b R) := by
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) H.tick_nn
  have hu : a+(j:ℝ)*tick b R ≤ 1 := by linarith only [H.up hj, H.gap]
  have K := quadratic_power H.nn ht hu r
  linarith only [K, H.small, H.fixed, H.quadratic hj, mul_le_mul_of_nonneg_right H.slope ht]

end Stable

end FourierInference.Tuple
