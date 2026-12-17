module

public import FourierInference.JointDirection

/-!
# The normalization of the fixed point is inactive

Assume the fixed point of the normalized map and a vector approximating
the prescribed matrix power. Neither the fixed point's existence nor the
matrix interpolation theorem is assumed as an axiom in this file.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

theorem scalar_step {r u p b w y k t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hw : 0 ≤ w) (hp : |p| ≤ 1 - w)
    (hb : |b| ≤ 1-1/r+t/4+w/(2*r)) (hy : |y| ≤ 17/16)
    (he : k*u = b+p/r-t*y) :
    |b+p/r| ≤ 1+t/4 ∧ |k*u| ≤ 1+t/4+t*(17/16) := by
  have H : |b+p/r| ≤ 1+t/4 := by
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_of_pos hr]
    apply (add_le_add hb (div_le_div_of_nonneg_right hp hr.le)).trans
    field_simp
    linarith
  refine ⟨H, ?_⟩
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos ht]
  exact add_le_add H (mul_le_mul_of_nonneg_left hy ht.le)

theorem scalar_residual {r u p b w y k t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hu : |u| ≤ 1) (hk : 1 ≤ k) (hk' : k ≤ 1+t/4+t*(17/16))
    (hb : |b| ≤ 1-1/r+t/4+w/(2*r)) (hy : |y| ≤ 17/16)
    (he : k*u = b+p/r-t*y) :
    |r*u-p| ≤ r-1+r*(3*t+t/4)+w/2 := by
  have H : |u - (b+p/r)| ≤ 3*t := by
    rw [show u - (b+p/r) = -(k-1)*u-t*y by linarith only [he]]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hk), abs_mul, abs_of_pos ht]
    linarith only [hk', ht, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hk),
      mul_le_mul_of_nonneg_left hy ht.le]
  rw [show r*u-p = r*((u-(b+p/r))+b) by field_simp; ring,
    abs_mul, abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add H hb)) hr.le).trans
  exact le_of_eq (by field_simp; ring)

theorem inward {u y p b r k t : ℝ} (hu : |u| = 1) (ht : 0 < t)
    (hky : k*u = b+p/r-t*y) (hG : |b+p/r| ≤ 1+t/4)
    (hy : |y-u| ≤ 1/2) : k < 1 := by
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hu with h|h
  · rw [h] at hky hy
    linarith only [hky, (abs_le.mp hG).2, ht,
      mul_le_mul_of_nonneg_left (abs_le.mp hy).1 ht.le]
  · rw [h] at hky hy
    linarith only [hky, (abs_le.mp hG).1, ht,
      mul_le_mul_of_nonneg_left (abs_le.mp hy).2 ht.le]

namespace Tensor

variable {I E : Type*} [Fintype E] {r : ℕ} [NeZero r]
variable (T : Tensor I E r)

/-- At a projected solution, a 1/16 approximation of the sth power
forces the scalar normalization to equal one. -/
theorem inactive {u y b : I → ℝ} (hu : ∀ i, |u i| ≤ 1) {s : ℕ} {t k : ℝ}
    (ht : 0 < t) (hsmall : r*s*((s : ℝ)+1)*(3*t+t/4) ≤ 1/4)
    (hb : ∀ i, |b i| ≤ 1-1/r+t/4+T.loss i/(2*r))
    (hy : ∀ i, |y i - (T.step u)^[s] u i| ≤ 1/16)
    (he : ∀ i, k*u i = b i + T.top u i/r - t*y i)
    (hk : 1 ≤ k) (hnorm : 1 < k → ∃ j, |u j| = 1) :
    k = 1 := by
  by_contra hn
  have hgt := lt_of_le_of_ne hk (Ne.symm hn)
  obtain ⟨j,hj⟩ := hnorm hgt
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  have h₀ (i : I) : |y i| ≤ 17/16 := by
    linarith only [abs_sub_abs_le_abs_sub (y i) ((T.step u)^[s] u i), hy i,
      T.iter_unit hu s i]
  have H := scalar_step hr ht (T.nonneg j) (T.top_bound hu j) (hb j) (h₀ j) (he j)
  have hk' := H.2
  rw [abs_mul, abs_of_pos (lt_trans zero_lt_one hgt), hj, mul_one] at hk'
  have hr' (i : I) := scalar_residual hr ht (hu i) hk hk' (hb i) (h₀ i) (he i)
  have hi := T.power_bound hu (show 0 ≤ 3*t+t/4 by positivity) hr' s j
  rw [hj, sub_self, mul_zero, zero_add] at hi
  have h₁ : |y j-u j| ≤ 1/2 := by
    apply (abs_sub_le _ ((T.step u)^[s] u j) _).trans
    linarith only [hy j, hi, hsmall]
  exact (not_lt_of_ge hk) (inward hj ht (he j) H.1 h₁)

def strength (r s : ℕ) : ℝ := 1/(1000 * r * (s:ℝ)^2)

theorem power_small {s : ℕ} (hs : 1 ≤ s) :
    r*s*((s : ℝ)+1)*(3*strength r s+strength r s/4) ≤ 1/4 := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  have h₀ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have h₁ : 0 < (s : ℝ) := lt_of_lt_of_le zero_lt_one h₀
  unfold strength
  field_simp
  linarith

theorem corrected {u y b : I → ℝ} (hu : ∀ i, |u i| ≤ 1) {s : ℕ} (hs : 1 ≤ s)
    (hb : ∀ i, |b i| ≤ 1-1/r+strength r s/4+T.loss i/(2*r))
    (hy : ∀ i, |y i - (T.step u)^[s] u i| ≤ 1/16)
    (normalized : ∃ k : ℝ, 1 ≤ k ∧ (1 < k → ∃ j, |u j| = 1) ∧
        ∀ i, k*u i = b i + T.top u i/r - strength r s*y i) :
    ∀ i, u i = b i + T.top u i/r - strength r s*y i := by
  obtain ⟨k,hk,hw,he⟩ := normalized
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  have h₁ : 0 < (s : ℝ) := by exact_mod_cast hs
  have ht : 0 < strength r s := by unfold strength; positivity
  have h := T.inactive hu ht (power_small hs) hb hy he hk hw
  simpa only [h, one_mul] using he

end Tensor
end FourierInference.Joint
