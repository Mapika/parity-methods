module

public import FourierInference.Parity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fin.VecNotation

/-!
# An independent certificate for small rational inputs

This path evaluates the defining sum exactly and bounds the real logarithm by
an atanh series. The kernel can check a concrete interval without trusting the
program which proposed the interval or the Taylor coefficients.
-/

open Finset

@[expose] public section

namespace FourierInference

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Direct enumeration with rational arithmetic. -/
def exactValue (A : J → Finset ι) (y : J → ℚ) : ℚ :=
  ∑ T ∈ (univ : Finset J).powerset,
    if ∀ i, Even (rowWeight A T i) then ∏ j ∈ T, y j else 0

theorem cast_exactValue (A : J → Finset ι) (y : J → ℚ) :
    (exactValue A y : ℂ) = weightEnumerator A (fun j => (y j : ℂ)) univ := by
  unfold exactValue weightEnumerator
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro T _
  split <;> simp [Rat.cast_prod]

def logApprox (x : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1 : ℚ)

def logError (x : ℚ) (n : ℕ) : ℚ := 2 * |x| ^ (2 * n + 1) / (1 - x ^ 2)

/-- A rational enclosure for the logarithm of a positive rational. -/
theorem log_enclosure {v : ℚ} (hv : 0 < v) (n : ℕ) :
    let x := (v - 1) / (v + 1)
    |Real.log (v : ℝ) - (logApprox x n : ℝ)| ≤ (logError x n : ℝ) := by
  intro x
  have hp : (0 : ℝ) < v := by exact_mod_cast hv
  have hx : (x : ℝ) = ((v : ℝ) - 1) / (v + 1) := by unfold x; push_cast; rfl
  have hb : |(x : ℝ)| < 1 := by
    rw [hx, abs_div, abs_of_pos (by linarith : 0 < (v : ℝ) + 1), div_lt_one (by linarith)]
    rw [abs_lt]
    constructor <;> linarith
  have he : (1 + (x : ℝ)) / (1 - (x : ℝ)) = v := by
    rw [div_eq_iff (by linarith [(abs_lt.mp hb).2] : 1 - (x : ℝ) ≠ 0), hx]
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le hb n
  rw [he, abs_le] at h
  unfold logApprox logError
  push_cast
  rw [mul_div_assoc, abs_le]
  constructor <;> linarith

/-- Check the exact value and both interval endpoints by rational reduction. -/
theorem check_interval (A : J → Finset ι) (y : J → ℚ) (v lo hi : ℚ) (n : ℕ)
    (hval : exactValue A y = v) (hv : 0 < v)
    (hl : lo ≤ logApprox ((v - 1) / (v + 1)) n - logError ((v - 1) / (v + 1)) n)
    (hu : logApprox ((v - 1) / (v + 1)) n + logError ((v - 1) / (v + 1)) n ≤ hi) :
    let W := weightEnumerator A (fun j => (y j : ℂ)) univ
    W = (v : ℂ) ∧ 0 < W.re ∧ (lo : ℝ) ≤ Real.log W.re ∧ Real.log W.re ≤ (hi : ℝ) := by
  dsimp only
  rw [← cast_exactValue, hval, ← Complex.ofReal_ratCast, Complex.ofReal_re]
  have h := abs_le.mp (log_enclosure hv n)
  have hl' : (lo : ℝ) ≤ (logApprox ((v - 1) / (v + 1)) n : ℝ) -
      (logError ((v - 1) / (v + 1)) n : ℝ) := by exact_mod_cast hl
  have hu' : (logApprox ((v - 1) / (v + 1)) n : ℝ) +
      (logError ((v - 1) / (v + 1)) n : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hu
  exact ⟨rfl, by exact_mod_cast hv, by linarith, by linarith⟩

/-- Check the displayed interval, the absolute error of the reported centre,
and the requested tolerance. All premises are decidable rational comparisons. -/
theorem check_certificate (A : J → Finset ι) (y : J → ℚ) (v center err tol lo hi : ℚ) (n : ℕ)
    (hval : exactValue A y = v) (hv : 0 < v)
    (hl : center - err ≤ logApprox ((v - 1) / (v + 1)) n - logError ((v - 1) / (v + 1)) n)
    (hu : logApprox ((v - 1) / (v + 1)) n + logError ((v - 1) / (v + 1)) n ≤ center + err)
    (hlo : lo ≤ center - err) (hhi : center + err ≤ hi) (htol : err ≤ tol) :
    let W := weightEnumerator A (fun j => (y j : ℂ)) univ
    W = (v : ℂ) ∧ 0 < W.re ∧
      |Real.log W.re - (center : ℝ)| ≤ (err : ℝ) ∧ (err : ℝ) ≤ (tol : ℝ) ∧
      (lo : ℝ) ≤ Real.log W.re ∧ Real.log W.re ≤ (hi : ℝ) := by
  obtain ⟨h, hp, h₁, h₂⟩ := check_interval A y v _ _ n hval hv hl hu
  refine ⟨h, hp, ?_, by exact_mod_cast htol, le_trans ?_ h₁, le_trans h₂ ?_⟩
  · rw [Rat.cast_sub] at h₁
    rw [Rat.cast_add] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact_mod_cast hlo
  · exact_mod_cast hhi

end FourierInference
