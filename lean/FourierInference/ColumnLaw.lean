module

public import FourierInference.ColumnMean

/-!
# A random sum and the last summand

The density ratio is used only through its product with the law of the sum.
No division by a positive lower bound on atom masses is required.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] (v : I → G)

/-- Law of a sum of independent, uniformly sampled labels. -/
def walk : ℕ → G → ℝ
  | 0, s => if s = 0 then 1 else 0
  | r + 1, s => 𝔼 b, walk r (s - v b)

theorem walk_step (r : ℕ) (s : G) : walk v (r + 1) s = 𝔼 b, walk v r (s - v b) := rfl

theorem walk_nonneg (r : ℕ) (s : G) : 0 ≤ walk v r s := by
  induction r generalizing s with
  | zero => simp [walk]; split <;> simp
  | succ r ih => exact expect_nonneg fun b _ => ih (s - v b)

theorem walk_zero {r : ℕ} {s : G} (h : walk v (r + 1) s = 0) (b : I) :
    walk v r (s - v b) = 0 :=
  (expect_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (univ : Finset I)) => walk_nonneg v r (s - v i))).mp h b (mem_univ b)

/-- Centered density of a forced label relative to a random one. -/
def score (r : ℕ) (x : I) (s : G) : ℝ :=
  (walk v r (s - v x) - walk v (r + 1) s) / walk v (r + 1) s

theorem walk_score (r : ℕ) (x : I) (s : G) :
    walk v (r + 1) s * score v r x s = walk v r (s - v x) - walk v (r + 1) s := by
  unfold score
  by_cases h : walk v (r + 1) s = 0
  · rw [walk_zero v h x, h]
    simp
  · exact mul_div_cancel₀ _ h

/-- Linear statistic of the posterior distribution, minus its prior mean. -/
def statistic (r : ℕ) (h : I → ℝ) (s : G) : ℝ :=
  𝔼 x, h x * score v r x s

theorem walk_statistic (r : ℕ) (h : I → ℝ) (s : G) :
    walk v (r + 1) s * statistic v r h s =
      (𝔼 x, h x * walk v r (s - v x)) - (𝔼 x, h x) * walk v (r + 1) s := by
  rw [statistic, mul_expect, expect_mul, ← expect_sub_distrib]
  apply avg_ext
  intro i
  rw [mul_left_comm, walk_score, mul_sub]

variable [Fintype G]

omit [DecidableEq G] in
theorem sum_shift (p : G → ℝ) (g : G) : ∑ s, p (s - g) = ∑ s, p s :=
  (Equiv.subRight g).sum_comp p

theorem blend (r : ℕ) (q : G → ℝ) (H : I → G → ℝ)
    (hq : ∀ s, walk v (r + 1) s * q s =
      𝔼 b, walk v r (s - v b) * H b (s - v b)) :
    energy (walk v (r + 1)) q ≤ 𝔼 b, energy (walk v r) (H b) := by
  calc
    _ ≤ ∑ s, 𝔼 b, walk v r (s - v b) * H b (s - v b) ^ 2 := by
      apply sum_le_sum
      intro s _
      exact avg_square (fun b => walk v r (s - v b)) (fun b => H b (s - v b))
        (fun _ => walk_nonneg v _ _) (q s) (hq s)
    _ = _ := by
      rw [← expect_sum_comm]
      exact avg_ext fun b => sum_shift (fun s => walk v r s * H b s ^ 2) (v b)

variable [Nonempty I]

theorem walk_mass (r : ℕ) : ∑ s, walk v r s = 1 := by
  induction r with
  | zero => simp [walk]
  | succ r ih =>
    simp only [walk_step, ← expect_sum_comm, sum_shift, ih, Fintype.expect_const]

theorem score_mean (r : ℕ) (x : I) : moment (walk v (r + 1)) (score v r x) = 0 := by
  simp only [moment, walk_score, sum_sub_distrib, sum_shift, walk_mass, sub_self]

theorem statistic_mean (r : ℕ) (h : I → ℝ) :
    moment (walk v (r + 1)) (statistic v r h) = 0 := by
  unfold statistic
  rw [moment_avg _ (fun x s => h x * score v r x s)]
  simp only [moment_scale, score_mean, mul_zero, expect_const_zero]

omit [AddCommGroup G] [DecidableEq G] in
theorem energy_plus {p f : G → ℝ} (hp : ∑ s, p s = 1) (hf : moment p f = 0)
    (a b : ℝ) : energy p (fun s => a + b * f s) = a ^ 2 + b ^ 2 * energy p f := by
  simp only [energy, add_sq, ← mul_assoc, mul_pow, moment_add, moment_scale, moment_const hp,
    hf, mul_zero, add_zero]

end FourierInference.Column
