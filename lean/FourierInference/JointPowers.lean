module

public import FourierInference.JointVariance

/-!
# The exponents for joining even repairs

The extension count and every side estimate are controlled by a few
scalar inequalities. The parameter m is half the query count.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

namespace Exponents

def rate (m : ℝ) : ℝ := (2*m+1)/(2*m^2+m-1)
def light (m : ℝ) : ℝ := 2*m/(2*m^2-1)
def bundle (m p l : ℝ) : ℝ := 2-(m-l+1)*p

structure Fit (m p g : ℝ) : Prop where
  positive : 0 < p
  single : (m-1)*p < 1
  need : 1 < m*p
  joint : (2*m-1)*p < 2
  extension : (2*m-1)*p*m-(m-1)*(2-p)+g-2=0

theorem ordinary {m : ℝ} (hm : 2 ≤ m) :
    Fit m (rate m) (m*rate m-1) := by
  have hd : 0 < 2*m^2+m-1 := by nlinarith
  unfold rate
  generalize he : 2*m^2+m-1 = d at *
  constructor <;> field_simp <;> nlinarith [congrArg (fun x => m*x) he]

theorem bounded_multiplicity {m : ℝ} (hm : 2 ≤ m) :
    Fit m (light m) 0 := by
  have hd : 0 < 2*m^2-1 := by nlinarith
  unfold light
  generalize he : 2*m^2-1 = d at *
  constructor <;> field_simp <;> nlinarith [congrArg (fun x => m*x) he]

theorem difference {m : ℝ} (hm : 2 ≤ m) :
    rate m - 1/m = 1/(m*(2*m^2+m-1)) ∧ rate m < light m := by
  have hd : 0 < 2*m^2+m-1 := by nlinarith
  have he : 0 < 2*m^2-1 := by nlinarith
  have hp : 0 < m := by linarith
  unfold rate light
  generalize hx : 2*m^2+m-1 = x at *
  generalize hy : 2*m^2-1 = y at *
  constructor <;> field_simp <;> nlinarith [congrArg (fun z => m*z) hx, congrArg (fun z => m*z) hy]

theorem group_cost (m p l : ℝ) :
    bundle m p l - (1-p) + (m-l)*p = 1 ∧
    bundle m p l - (1-p) = l*p-(m*p-1) := by
  unfold bundle
  constructor <;> ring

theorem partner {m p g : ℝ} (hm : 2 ≤ m) (h : Fit m p g) (l : ℝ) :
    l*p ≤ bundle m p l ∧ (m-1+l)*p ≤ bundle m p (l+1) := by
  have h₀ := mul_nonneg (sub_nonneg.mpr hm) h.positive.le
  unfold bundle
  constructor <;> linarith only [h.joint,h₀]

theorem three_groups {m : ℝ} (hm : 2 ≤ m) :
    (3*m-1)*rate m ≤ 3 ∧ 2*m*rate m ≤ 1+bundle m (rate m) m := by
  have hd : 0 < 2*m^2+m-1 := by nlinarith
  unfold bundle rate
  generalize hx : 2*m^2+m-1 = d at *
  constructor <;> field_simp <;> nlinarith [mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ m)]

end Exponents
end FourierInference.Joint
