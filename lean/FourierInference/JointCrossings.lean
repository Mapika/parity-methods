module

public import FourierInference.JointPowers

/-!
# Two-thirds success and the explicit threshold comparisons

These are exact real inequalities at all twelve decimal endpoints in
the table. They concern the displayed sufficient criteria. No converse
for local correction is implied by failure of one comparison.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

namespace Cutoff

def attenuation (r : ℕ) (d : ℝ) := (1-2*d)^r

def adaptive (r : ℕ) (d : ℝ) : Prop :=
  (r-1:ℝ)^(r-1)*(1+1/3:ℝ)^r ≥
    (r:ℝ)^r*(1+attenuation r d)*(1-(1/3)/attenuation r d)^(r-1)

def signed (r : ℕ) (d : ℝ) : Prop :=
  let b := attenuation r d
  let x := r*(b-1/3)/((r-1)*(b+1/3))
  x^(r-1)*(r+(r-1)*x) ≤ 1

def even (r : ℕ) (d : ℝ) : Prop :=
  1/3 ≥ attenuation r d - (2*d)^r

theorem adaptive_3 :
    ¬ adaptive 3 (729169561/10000000000) ∧ adaptive 3 (729169562/10000000000) := by
  norm_num [adaptive, attenuation]

theorem signed_3 :
    ¬ signed 3 (632097676/10000000000) ∧ signed 3 (632097677/10000000000) := by
  norm_num [signed, attenuation]

theorem even_4 :
    ¬ even 4 (1191661227/10000000000) ∧ even 4 (1191661228/10000000000) := by
  norm_num [even, attenuation]

theorem adaptive_5 :
    ¬ adaptive 5 (52112868/10000000000) ∧ adaptive 5 (52112869/10000000000) := by
  norm_num [adaptive, attenuation]

theorem signed_5 :
    ¬ signed 5 (40325015/10000000000) ∧ signed 5 (40325016/10000000000) := by
  norm_num [signed, attenuation]

theorem even_6 :
    ¬ even 6 (836538455/10000000000) ∧ even 6 (836538456/10000000000) := by
  norm_num [even, attenuation]

end Cutoff
end FourierInference.Joint
