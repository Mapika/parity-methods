module

public import FourierInference.TupleInsertion
public import FourierInference.ColumnPosterior

/-!
# A hidden summand after a batch of repairs

A distribution on ordered repairs is specified by a uniformly chosen seed.
The two inserted sums have the same law exactly, including at points of zero mass.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

structure Batch {I G : Type*} [AddCommGroup G] (v : I → G) (x : I)
    (h : ℕ) (E : Type*) where
  left : E → Fin h → I
  right : E → Fin h → I
  last : E → I
  repair : ∀ e, v x + total v (left e) = v (last e) + total v (right e)

variable {G I E : Type*} [AddCommGroup G] [Fintype I] [DecidableEq G] [Nonempty I]
  [DecidableEq I] [Fintype E] {h s : ℕ} {v : I → G} {x : I}

def ratio (v : I → G) (t : ℕ) (y : I) (z : G) : ℝ := 1 + score v t y z

theorem inserted (v : I → G) (t s : ℕ) (a : Fin h → I) (x : I) (z : G) :
    (𝔼 W : Pools I h s, walk v (t + 1) (z - mass v W) *
      (weight a W * ratio v t x (z - mass v W))) =
      walk v (t + h*s) (z - (v x + total v a)) := by
  have H (g : G) : walk v (t+1) g * ratio v t x g = walk v t (g - v x) := by
    rw [ratio, mul_add, mul_one, walk_score]
    ring
  simp only [mul_left_comm (walk v _ _) (weight _ _), H, sub_right_comm z _ (v x)]
  rw [add_tuple, sub_sub]

namespace Batch
variable (T : Batch v x h E)

def center (t : ℕ) (z : G) := 𝔼 e, score v t (T.last e) z

def residual (t : ℕ) (W : Pools I h s) (z : G) :=
  T.center t z + diff T.right (fun e => ratio v t (T.last e) z) W -
    diff T.left (fun _ => ratio v t x z) W

variable [Nonempty E]

omit [Nonempty I] in
theorem formula (t : ℕ) (W : Pools I h s) (z : G) :
    T.residual t W z = score v t x z +
      (𝔼 e, weight (T.right e) W * ratio v t (T.last e) z) -
      (𝔼 e, weight (T.left e) W * ratio v t x z) := by
  simp only [residual, center, diff, sub_mul, one_mul, expect_sub_distrib,
    ratio, expect_add_distrib, Fintype.expect_const]
  ring

theorem shifted (t s : ℕ) (z : G) :
    walk v (t + h*(s+1) + 1) z * score v (t + h*(s+1)) x z =
    𝔼 W : Pools I h s, walk v (t+1) (z - mass v W) * T.residual t W (z - mass v W) := by
  simp only [formula, mul_sub, mul_add, walk_score, mul_expect, expect_sub_distrib,
    expect_add_distrib, sub_right_comm z _ (v x)]
  have he (A : E → Fin h → I) (y : E → I) :
      (𝔼 W : Pools I h s, 𝔼 e, walk v (t + 1) (z - mass v W) *
        (weight (A e) W * ratio v t (y e) (z - mass v W))) =
      𝔼 e, walk v (t+h*s) (z - (v (y e) + total v (A e))) := by
    rw [expect_comm]
    exact avg_ext fun _ => inserted _ _ _ _ _ _
  rw [he T.right T.last, he T.left (fun _ => x)]
  simp only [T.repair, add_sub_cancel_right, add_pools, add_right_comm t 1]
  rw [Nat.mul_add]
variable [Fintype G]

theorem blend (t s : ℕ) :
    divergence v (t + h*(s+1)) x ≤
      𝔼 W : Pools I h s, energy (walk v (t+1)) (T.residual t W) := by
  calc
    _ ≤ ∑ z, 𝔼 W : Pools I h s, walk v (t+1) (z - mass v W) *
        T.residual t W (z - mass v W) ^ 2 := by
      apply sum_le_sum
      intro z _
      have H := T.shifted t s z
      rw [← add_right_comm t 1, ← add_pools] at H
      have Q := avg_square (fun W => walk v (t+1) (z - mass v W))
        (fun W => T.residual t W (z - mass v W)) (fun _ => walk_nonneg v _ _)
        (score v (t+h*(s+1)) x z) H
      rw [add_pools, add_right_comm t 1] at Q
      exact Q
    _ = _ := by
      rw [← expect_sum_comm]
      exact avg_ext fun W => sum_shift (fun z => walk v (t+1) z * T.residual t W z ^ 2) (mass v W)

end Batch

end FourierInference.Tuple
