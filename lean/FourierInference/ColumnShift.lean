module

public import FourierInference.ColumnTime

/-!
# Mean-square bounds give indistinguishable shifts

The variation estimates are stated in terms of the full sum of absolute
differences. Two adjacent laws are compared through the same intermediate walk.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype I] [Nonempty I]
variable {v : I → G}

theorem shift_close {r : ℕ} {x : I} (hx : divergence v r x ≤ 1 / 4) :
    (∑ s, |walk v r (s - v x) - walk v (r + 1) s|) ≤ 1 / 2 := by
  calc
    _ ≤ moment (walk v (r + 1)) (fun s => score v r x s ^ 2 + 1 / 4) := by
      apply sum_le_sum
      intro s _
      rw [← walk_score, abs_mul, abs_of_nonneg (walk_nonneg v _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (walk_nonneg v _ _)
      linarith only [sq_nonneg (|score v r x s| - 1 / 2), sq_abs (score v r x s)]
    _ ≤ _ := by
      rw [moment_add, moment_const (walk_mass v _)]
      change divergence v r x + 1 / 4 ≤ _
      linarith

theorem pair_close {r : ℕ} (h : ∀ i, divergence v r i ≤ 1 / 4) (x y : I) (z : G) :
    (∑ s, |walk v r (s - (z + v x)) - walk v r (s - (z + v y))|) ≤ 1 := by
  have H (a : I) :
      ∑ s, |walk v r (s - (z + v a)) - walk v (r + 1) (s - z)| ≤ 1 / 2 := by
    simp only [← sub_sub]
    rw [sum_shift (fun g => |walk v r (g - v a) - walk v (r + 1) g|) z]
    exact shift_close (h a)
  calc
    _ ≤ ∑ s, (|walk v r (s - (z + v x)) - walk v (r + 1) (s - z)| +
        |walk v r (s - (z + v y)) - walk v (r + 1) (s - z)|) := by
      apply sum_le_sum
      intro s _
      rw [abs_sub_comm (walk v r (s - (z + v y))) (walk v (r + 1) (s - z))]
      exact abs_sub_le _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [H x, H y]

theorem shifted_zero {r : ℕ} (h : ∀ i, divergence v r i ≤ 1 / 4) {o : I}
    (ho : v o = 0) (x : I) (z : G) :
    (∑ s, |walk v r (s - z) - walk v r (s - (z + v x))|) ≤ 1 := by
  simpa only [ho, add_zero] using pair_close h o x z

end FourierInference.Column
