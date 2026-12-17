module

public import FourierInference.TupleTime

/-!
# An explicit integral pool size

The free integer d may be any positive lower bound on the h-th root of m,
the number of disjoint repairs. Taking the floor gives the stated scale.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

theorem power_small {x : ℝ} {h : ℕ} (hx : 0 ≤ x) (h1 : x ≤ 1)
    (hs : x * (h:ℝ) ≤ 1/2) : (1 + x) ^ h ≤ 2 := by
  have H : 1/2 ≤ (1 + -x) ^ h :=
    le_trans (by linarith) (one_add_mul_le_pow (a := -x) (by linarith) h)
  have K : (1 + x) ^ h * (1 + -x) ^ h ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])
  linarith only [mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (1+x)^h), K]

theorem scale {N h s d m j : ℕ} (hh : 1 ≤ h) (hd : 1 ≤ d) (hm : d^h ≤ m)
    (hn : m ≤ N) (hs : 2048*h*N ≤ d*(s+1)) (hj : 8*d ≤ 2^j) :
    Ready N h s j (N / (m : ℝ)) := by
  have H : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have D : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have M : (d:ℝ)^h ≤ m := by exact_mod_cast hm
  have L : (m:ℝ) ≤ N := by exact_mod_cast hn
  have A : 2048*h*(N:ℝ) ≤ d*(s+1 : ℝ) := by exact_mod_cast hs
  have R : 8*(d:ℝ) ≤ 2^j := by exact_mod_cast hj
  have mh : (d:ℝ) ≤ m := (le_self_pow₀ D (show h ≠ 0 by omega)).trans M
  have hm0 : (0:ℝ) < m := by linarith
  have hh0 : (0:ℝ) < h := by linarith
  have hd0 : (0:ℝ) < d := by linarith
  have U : (N:ℝ)/(s+1) ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [A, H, Nat.cast_nonneg (α := ℝ) N]
  refine ⟨by positivity, ?_, ?_, by linarith only [R, U]⟩
  · rw [div_le_iff₀ (by positivity), div_le_iff₀ hm0]
    nlinarith only [A, H, mh, Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) s]
  · have H0 : 1 + (N:ℝ)/(s+1) ≤ (1 + 1/(2*h)) * d := by
      have K : (N:ℝ)/(s+1) ≤ 1/(2*h) * d := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        linarith only [A, mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Nat.cast_nonneg (α := ℝ) N)]
      linarith only [K, D]
    have K : (1 + (N:ℝ)/(s+1)) ^ (h-1) ≤ 2 * (d:ℝ)^(h-1) := by
      apply (pow_le_pow_left₀ (by positivity) H0 (h-1)).trans
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply power_small (by positivity)
      · rw [div_le_iff₀ (by positivity)]; linarith
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hh' : ((h-1:ℕ):ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
        linarith
    have B : (N:ℝ)/m + 1 ≤ 2 * ((N:ℝ)/m) := by
      linarith only [(one_le_div hm0).mpr L]
    unfold variance
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right B (by positivity)) (by positivity)) K
      (by positivity) (by positivity)).trans
    field_simp
    have C := mul_le_mul_of_nonneg_right A (show 0 ≤ (d:ℝ)^(h-1) by positivity)
    rw [mul_right_comm _ (s+1 : ℝ), ← pow_succ', Nat.sub_add_cancel hh] at C
    linarith only [C, mul_le_mul_of_nonneg_right M (show 0 ≤ (s+1:ℝ) by positivity)]

end FourierInference.Tuple
