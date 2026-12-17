module

public import FourierInference.SpreadLog

/-!
# The deficient cut away from the first ranks

The two bounds on crossing weight give a multiplicative bound on one
side of an explicit threshold and an additive bound on the other side.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open Real

theorem ratioTwo {q : ℝ} (h : 2 ≤ q) : log (q+1) ≤ 8/5 * log q := by
  have H := pow_le_pow_left₀ (by linarith : 0 ≤ q+1)
    (by linarith : q+1 ≤ 3/2*q) 5
  rw [mul_pow] at H
  have K : (q+1)^5 ≤ q^8 := by
    rw [show (8:ℕ) = 3+5 by rfl, pow_add]
    apply H.trans
    have := pow_le_pow_left₀ (by norm_num) h 3
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
  have := logCompare _ _ (by linarith) K
  norm_num at this
  linarith

theorem ratioThree {q : ℝ} (h : 3 ≤ q) : log (q+1) ≤ 9/7 * log q := by
  have H := pow_le_pow_left₀ (by linarith : 0 ≤ q+1)
    (by linarith : q+1 ≤ 4/3*q) 7
  rw [mul_pow] at H
  have K : (q+1)^7 ≤ q^9 := by
    rw [show (9:ℕ) = 2+7 by rfl, pow_add]
    apply H.trans
    have := pow_le_pow_left₀ (by norm_num) h 2
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
  have := logCompare _ _ (by linarith) K
  norm_num at this
  linarith

theorem ratioFive {q : ℝ} (h : 5 ≤ q) : log (q+1) ≤ 9/8 * log q := by
  have H := pow_le_pow_left₀ (by linarith : 0 ≤ q+1)
    (by linarith : q+1 ≤ 6/5*q) 8
  rw [mul_pow] at H
  have K : (q+1)^8 ≤ q^9 := by
    rw [show (9:ℕ) = 1+8 by rfl, pow_add, pow_one]
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _))
  have := logCompare _ _ (by linarith) K
  norm_num at this
  linarith

theorem largeStep {q u v : ℝ} {s m : ℕ} (a : ℝ) (hq : 2 ≤ q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (ha : 4 ≤ (q+1)*q^m)
    (hadd : v - u ≤ (q+1)*q^(m+1)) (hscale : v ≤ u*(q+1))
    (hlog : log (q+1) ≤ a*log q) (hgap : 2 * m * a + 3*a^2 ≤ 4*((m:ℝ)+1))
    (hs : Budget q s u) : Budget q (s+(m+1)) v := by
  apply gainScale hu hv ha (by linarith : 1 ≤ q+1) _ hscale _ hs
  · rw [pow_succ] at hadd
    linarith
  · have L := log_nonneg (show 1 ≤ q by linarith)
    have R := log_nonneg (show 1 ≤ q+1 by linarith)
    have P := mul_le_mul_of_nonneg_left hlog
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) L)
    have Q := pow_le_pow_left₀ R hlog 2
    have T := mul_le_mul_of_nonneg_right hgap (sq_nonneg (log q))
    have q0 : 0 < q := by linarith
    rw [log_mul (by positivity) (by linarith), log_mul (by linarith) (by positivity),
      log_pow]
    push_cast
    linarith
theorem largeCases {q u v : ℝ} {s m : ℕ} (hq : 2 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (cases : 5 ≤ m ∨ (3 ≤ q ∧ 1 ≤ m) ∨ 5 ≤ q)
    (hadd : v - u ≤ (q+1)*q^(m+1)) (hscale : v ≤ u*(q+1))
    (hs : Budget q s u) : Budget q (s+(m+1)) v := by
  have H : 1 ≤ q := by linarith
  have R : 1 ≤ q^m := one_le_pow₀ H
  have A (h : 1 ≤ m) : 4 ≤ (q+1) * q^m := by
    have C := pow_le_pow_right₀ H h
    rw [pow_one] at C
    nlinarith
  rcases cases with h | ⟨h,m0⟩ | h
  · have t : (5:ℝ) ≤ m := by exact_mod_cast h
    exact largeStep _ hq hu hv (A (by omega)) hadd hscale (ratioTwo hq) (by linarith) hs
  · have t : (1:ℝ) ≤ m := by exact_mod_cast m0
    exact largeStep _ hq hu hv (A m0) hadd hscale (ratioThree h) (by linarith) hs
  · exact largeStep _ hq hu hv (by nlinarith) hadd hscale (ratioFive h) (by linarith) hs

end FourierInference.Spread
