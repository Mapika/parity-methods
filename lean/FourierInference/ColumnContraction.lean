module

public import FourierInference.ColumnGain

/-!
# Uniform contraction for signed triples

The error statistic from the transfer identity costs at most 9 / (2 (r+1)).
The bound is simultaneous for every shift, even when each shift has its own triples.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I : Type*}

theorem square_split {z : ℝ} (hz : 0 < z) (x y : ℝ) :
    x ^ 2 ≤ (1 + z / 8) * (x - y) ^ 2 + (1 + 8 / z) * y ^ 2 := by
  field_simp
  nlinarith only [sq_nonneg (z * (x - y) - 8 * y)]

theorem energy_split [Fintype G] {p : G → ℝ} (hp : ∀ s, 0 ≤ p s)
    {z : ℝ} (hz : 0 < z) (f g : G → ℝ) :
    energy p f ≤ (1 + z / 8) * energy p (fun s => f s - g s) + (1 + 8 / z) * energy p g := by
  have H := moment_mono hp fun s => square_split hz (f s) (g s)
  rw [moment_add, moment_scale, moment_scale] at H
  exact H

theorem contract_scalar {z u a t : ℝ} (hz : 0 < z) (hu : 0 ≤ u) (ha : a ≤ z)
    (hz' : z ≤ 1) (ht : 0 < t) :
    (1 + z / 8) * ((1 - 3 * z / 8) * u + 2 / t) + (1 + 8 / z) * (z / (2 * t)) ≤
      (1 - a / 4) * u + 7 / t := by
  have h₁ : (1 + z / 8) * (1 - 3 * z / 8) ≤ 1 - a / 4 := by
    linarith only [sq_nonneg z, ha]
  have h₂ : (1 + z / 8) * (2 / t) + (1 + 8 / z) * (z / (2 * t)) ≤ 7 / t := by
    field_simp
    linarith only [hz']
  linarith only [mul_le_mul_of_nonneg_right h₁ hu, h₂]

variable [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype I] [Nonempty I]
variable {v : I → G} {x : I} (A : Triples v x) (R : Reflection v)

include R in
theorem Triples.contraction {a : ℝ} (ha : 0 < a) (hA : a ≤ A.density) (r : ℕ) {u : ℝ}
    (hu : ∀ i, divergence v r i ≤ u) :
    divergence v (r + 1) x ≤ (1 - a / 4) * u + 7 / (r + 1 : ℝ) := by
  have hz := ha.trans_le hA
  have hm := (A.signed_energy R r).trans (A.transfer_energy R hz r hu)
  have he := A.drift_energy R r
  exact (energy_split (walk_nonneg v (r + 2)) hz (score v (r + 1) x)
    (statistic v (r + 1) (A.drift R))).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_left he (by positivity))).trans
      (contract_scalar hz ((divergence_nonneg v r x).trans (hu x)) hA A.density_le
        (by positivity)))

end FourierInference.Column
