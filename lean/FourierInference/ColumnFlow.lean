module

public import FourierInference.ColumnPosterior

/-!
# Fractional triples and a change of summands

Only cyclic invariance of the triple weights is needed. A second label for
the additive inverse enters the retained part of the transfer rule.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I : Type*} [AddCommGroup G] [Fintype I]

structure Reflection (v : I → G) where
  perm : I ≃ I
  neg : ∀ i, v (perm i) = -v i

structure Triples (v : I → G) (x : I) where
  T : I → I → I → ℝ
  nonneg : ∀ a b c, 0 ≤ T a b c
  cyclic : ∀ a b c, T a b c = T b c a
  supports : ∀ a b c, T a b c ≠ 0 → v x = v a + v b + v c
  bound : ∀ a, ∑ b, ∑ c, T a b c ≤ 1

namespace Triples

variable {v : I → G} {x : I} (A : Triples v x) (R : Reflection v)

def edge (b c : I) := ∑ d, A.T b c d

def load (b : I) := ∑ c, A.edge b c

def density := 𝔼 b, A.load b

theorem edge_nn (b c : I) : 0 ≤ A.edge b c := sum_nonneg fun d _ => A.nonneg b c d

theorem load_nn (b : I) : 0 ≤ A.load b := sum_nonneg fun c _ => A.edge_nn b c

theorem load_le (b : I) : A.load b ≤ 1 := A.bound b

theorem density_le [Nonempty I] : A.density ≤ 1 :=
  expect_le univ_nonempty (fun b _ => A.load_le b)

theorem incoming (c : I) : ∑ b, A.edge b c = A.load c := by
  unfold load edge
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun b _ => A.cyclic b c d

theorem conserve (f : G → ℝ) :
    (𝔼 b, ∑ c, A.edge b c * f (v b + v c)) = 𝔼 a, A.load a * f (v x - v a) := by
  simp only [Fintype.expect_eq_sum_div_card, load, edge, sum_mul]
  congr 1
  calc
    _ = ∑ b, ∑ c, ∑ a, A.T a b c * f (v x - v a) := by
      refine sum_congr rfl ?_
      intro b _
      refine sum_congr rfl ?_
      intro c _
      refine sum_congr rfl ?_
      intro a _
      rw [← A.cyclic a b c]
      by_cases h : A.T a b c = 0
      · simp [h]
      · rw [A.supports a b c h, add_assoc, add_sub_cancel_left]
    _ = _ := by
      conv_lhs => enter [2, b]; rw [sum_comm]
      rw [sum_comm]

def stay (b : I) := 1 - A.load (R.perm b) / 2

def drift (b : I) := (A.load b - A.load (R.perm b)) / 2

def mix (b : I) (f : I → ℝ) := ∑ c, A.edge b c * f c

def transfer (b : I) (f : I → ℝ) := A.stay R b * f x + A.mix b f / 2

theorem shifted (f : G → ℝ) :
    (𝔼 b, A.transfer R b (fun c => f (v b + v c))) = 𝔼 b, f (v b + v x) := by
  have swap : (𝔼 b, A.load (R.perm b) * f (v b + v x)) =
      𝔼 a, A.load a * f (v x - v a) := by
    refine Fintype.expect_equiv R.perm _ _ ?_
    intro b
    rw [R.neg, sub_neg_eq_add, add_comm]
  have keep : (𝔼 b, A.stay R b * f (v b + v x)) =
      (𝔼 b, f (v b + v x)) - (𝔼 a, A.load a * f (v x - v a)) / 2 := by
    rw [← swap, expect_div, ← expect_sub_distrib]
    apply avg_ext
    intro b
    unfold stay
    ring
  unfold transfer mix
  rw [expect_add_distrib, ← expect_div, keep, A.conserve, sub_add_cancel]

theorem drift_mean : (𝔼 i, A.drift R i) = 0 := by
  unfold drift
  rw [← expect_div, expect_sub_distrib, avg_comp, sub_self, zero_div]

theorem constant_transfer (b : I) (a : ℝ) :
    A.transfer R b (fun _ => a) = (1 + A.drift R b) * a := by
  unfold transfer mix stay drift load
  rw [← sum_mul]
  ring

theorem transfer_diff (b : I) (f : I → ℝ) (a : ℝ) :
    A.transfer R b (fun c => f c - a) =
      A.transfer R b f - (1 + A.drift R b) * a := by
  rw [← A.constant_transfer R b a]
  simp only [transfer, mix, mul_sub, sum_sub_distrib]
  ring

theorem transfer_scale (b : I) (f : I → ℝ) (a : ℝ) :
    a * A.transfer R b f = A.transfer R b (fun c => a * f c) := by
  simp only [transfer, mix, mul_add, mul_div_assoc', mul_sum,
    mul_left_comm a (A.edge _ _), mul_left_comm a (A.stay _ _)]

variable [DecidableEq G]

def step (r : ℕ) (b : I) (s : G) := A.transfer R b (fun c => score v r c s)

theorem split_step (r : ℕ) (b : I) (s : G) :
    walk v (r + 1) (s - v b) * A.step R r b (s - v b) =
      A.transfer R b (fun c => walk v r (s - (v b + v c))) -
        (1 + A.drift R b) * walk v (r + 1) (s - v b) := by
  rw [step, A.transfer_scale]
  simp only [walk_score, sub_sub, A.transfer_diff]

/-- The extra statistic is the correction for unequal input and output signs. -/
theorem signed_identity (r : ℕ) (s : G) :
    walk v (r + 2) s * (score v (r + 1) x s - statistic v (r + 1) (A.drift R) s) =
      𝔼 b, walk v (r + 1) (s - v b) * A.step R r b (s - v b) := by
  rw [mul_sub, walk_score, walk_statistic, A.drift_mean, zero_mul, sub_zero]
  simp only [A.split_step, expect_sub_distrib, add_mul, one_mul, expect_add_distrib]
  rw [A.shifted R (fun y => walk v r (s - y))]
  have e : (𝔼 b, walk v r (s - (v b + v x))) = walk v (r + 1) (s - v x) := by
    rw [walk_step]
    apply avg_ext
    intro b
    rw [add_comm, sub_sub]
  rw [e, ← walk_step]
  ring

theorem signed_energy [Fintype G] (r : ℕ) :
    energy (walk v (r + 2)) (fun s => score v (r + 1) x s -
      statistic v (r + 1) (A.drift R) s) ≤
        𝔼 b, energy (walk v (r + 1)) (A.step R r b) :=
  blend v (r + 1) _ (A.step R r) (A.signed_identity R r)

end Triples

end FourierInference.Column
