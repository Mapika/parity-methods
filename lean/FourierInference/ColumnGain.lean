module

public import FourierInference.ColumnFlow

/-!
# Second moment of the new summand

Averaging the mixed term before estimating it makes it a linear statistic
of the posterior. This is the step that saves a factor of the density.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

theorem young_eighth {z : ℝ} (hz : 0 < z) (x y : ℝ) :
    x * y ≤ z / 8 * x ^ 2 + 2 / z * y ^ 2 := by
  apply le_of_mul_le_mul_left _ hz
  field_simp
  nlinarith only [sq_nonneg (z * x - 4 * y)]

theorem sq_le_self {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : a ^ 2 ≤ a := by
  rw [sq]
  exact mul_le_of_le_one_left ha ha'

namespace Triples

variable {G I : Type*} [AddCommGroup G] [Fintype I] {v : I → G} {x : I}
variable (A : Triples v x) (R : Reflection v)

def mixed (c : I) := ∑ b, A.stay R b * A.edge b c

theorem stay_nn (b : I) : 0 ≤ A.stay R b := by
  unfold stay
  linarith only [A.load_le (R.perm b)]

theorem mixed_nn (c : I) : 0 ≤ A.mixed R c :=
  sum_nonneg fun b _ => mul_nonneg (A.stay_nn R b) (A.edge_nn b c)

theorem mixed_le (c : I) : A.mixed R c ≤ A.load c := by
  rw [← A.incoming c]
  exact sum_le_sum fun b _ => mul_le_of_le_one_left (A.edge_nn b c)
    (sub_le_self _ (div_nonneg (A.load_nn (R.perm b)) (by norm_num)))

theorem mixed_cost : (𝔼 c, A.mixed R c ^ 2) ≤ A.density := by
  apply avg_mono
  intro c
  exact (sq_le_self (A.mixed_nn R c) ((A.mixed_le R c).trans (A.load_le c))).trans
    (A.mixed_le R c)

theorem drift_cost : (𝔼 c, A.drift R c ^ 2) ≤ A.density / 2 := by
  calc
    _ ≤ 𝔼 c, (A.load c + A.load (R.perm c)) / 4 := by
      apply avg_mono
      intro c
      unfold drift
      linarith only [sq_le_self (A.load_nn c) (A.load_le c),
        sq_le_self (A.load_nn (R.perm c)) (A.load_le (R.perm c)),
        mul_nonneg (A.load_nn c) (A.load_nn (R.perm c))]
    _ = _ := by
      rw [← expect_div, expect_add_distrib, avg_comp, density]
      ring

theorem stay_cost [Nonempty I] :
    (𝔼 b, A.stay R b ^ 2) ≤ 1 - 3 * A.density / 4 := by
  calc
    _ ≤ 𝔼 b, (1 - 3 * A.load (R.perm b) / 4) := by
      apply avg_mono
      intro b
      unfold stay
      linarith only [sq_le_self (A.load_nn (R.perm b)) (A.load_le (R.perm b))]
    _ = _ := by
      rw [expect_sub_distrib, Fintype.expect_const, ← expect_div, ← mul_expect, avg_comp, density]

theorem regroup (h f : I → ℝ) :
    (𝔼 b, h b * A.mix b f) = 𝔼 c, (∑ b, h b * A.edge b c) * f c := by
  simp only [Fintype.expect_eq_sum_div_card, mix, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem mix_cost (f : I → ℝ) :
    (𝔼 b, A.mix b f ^ 2) ≤ 𝔼 c, A.load c * f c ^ 2 := by
  calc
    _ ≤ 𝔼 b, 1 * A.mix b (fun c => f c ^ 2) := by
      apply avg_mono
      intro b
      rw [one_mul]
      exact sum_square (A.edge b) f (A.edge_nn b) (A.load_le b)
    _ = _ := by
      rw [A.regroup]
      simp only [one_mul, incoming]

theorem transfer_square [Nonempty I] (ha : 0 < A.density) (f : I → ℝ) :
    (𝔼 b, (A.transfer R b f) ^ 2) ≤
      (1 - 5 * A.density / 8) * (f x) ^ 2 +
      2 / A.density * (𝔼 c, A.mixed R c * f c) ^ 2 +
      (1 / 4) * (𝔼 c, A.load c * f c ^ 2) := by
  calc
    _ = 𝔼 b, ((A.stay R b) ^ 2 * f x ^ 2 + f x * (A.stay R b * A.mix b f) +
        (1 / 4) * A.mix b f ^ 2) := by
      apply avg_ext
      intro b
      unfold transfer
      ring
    _ ≤ _ := by
      rw [expect_add_distrib, expect_add_distrib, ← expect_mul, ← mul_expect,
        ← mul_expect, A.regroup]
      apply add_le_add _ (mul_le_mul_of_nonneg_left (A.mix_cost f) (by norm_num))
      have h := young_eighth ha (f x) (𝔼 c, A.mixed R c * f c)
      unfold mixed at h ⊢
      linarith only [h, mul_le_mul_of_nonneg_right (A.stay_cost R) (sq_nonneg (f x))]

variable [DecidableEq G] [Fintype G] [Nonempty I]

theorem transfer_energy (ha : 0 < A.density) (r : ℕ) {U : ℝ}
    (hu : ∀ i, divergence v r i ≤ U) :
    (𝔼 b, energy (walk v (r + 1)) (A.step R r b)) ≤
      (1 - 3 * A.density / 8) * U + 2 / (r + 1 : ℝ) := by
  let p := walk v (r + 1)
  let F (i : I) := score v r i
  have H := moment_mono (walk_nonneg v (r + 1))
    (fun s => A.transfer_square R ha (fun i => F i s))
  rw [moment_avg _ (fun b s => (A.transfer R b (fun i => F i s)) ^ 2), moment_add, moment_add,
    moment_scale, moment_scale, moment_scale,
    moment_avg _ (fun i s => A.load i * (F i s) ^ 2)] at H
  have hr : 0 ≤ (r + 1 : ℝ) := by positivity
  have Hx : (1 - 5 * A.density / 8) * divergence v r x ≤ (1 - 5 * A.density / 8) * U :=
    mul_le_mul_of_nonneg_left (hu x) (by linarith only [A.density_le])
  have Hm : 2 / A.density * energy p (statistic v r (A.mixed R)) ≤ 2 / (r + 1 : ℝ) := by
    calc
      _ ≤ 2 / A.density * (A.density / (r + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left ((posterior_bound v r (A.mixed R)).trans
          (div_le_div_of_nonneg_right (A.mixed_cost R) hr)) (by positivity)
      _ = _ := by field_simp
  have Hl : (𝔼 i, moment p (fun s => A.load i * F i s ^ 2)) ≤ A.density * U := by
    rw [density, expect_mul]
    apply avg_mono
    intro i
    rw [moment_scale]
    exact mul_le_mul_of_nonneg_left (hu i) (A.load_nn i)
  apply le_trans H
  change (1 - 5 * A.density / 8) * divergence v r x +
    2 / A.density * energy p (statistic v r (A.mixed R)) +
    1 / 4 * (𝔼 i, moment p (fun s => A.load i * F i s ^ 2)) ≤ _
  linarith only [Hx, Hm, Hl]

theorem drift_energy (r : ℕ) :
    energy (walk v (r + 2)) (statistic v (r + 1) (A.drift R)) ≤
      A.density / (2 * (r + 1 : ℝ)) := by
  apply (posterior_bound v (r + 1) _).trans
  calc
    _ ≤ (A.density / 2) / ((r + 1 : ℕ) + 1 : ℝ) :=
      div_le_div_of_nonneg_right (A.drift_cost R) (by positivity)
    _ ≤ _ := by
      have h : 0 ≤ A.density := expect_nonneg fun c _ => A.load_nn c
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      linarith

end Triples

end FourierInference.Column
