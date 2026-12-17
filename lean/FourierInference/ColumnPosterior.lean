module

public import FourierInference.ColumnLaw

/-!
# Exchangeability of the summands

The first and last summands have the same conditional mean. Iterated conditioning
bounds the variance by induction, without a space of tuples.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] (v : I → G)

theorem fresh (r : ℕ) (h : I → ℝ) (s : G) :
    (𝔼 b, walk v r (s - v b) * (h b - 𝔼 i, h i)) =
      walk v (r + 1) s * statistic v r h s := by
  rw [walk_statistic, walk_step, mul_expect, ← expect_sub_distrib]
  exact avg_ext fun _ => by ring

theorem retained (r : ℕ) (h : I → ℝ) (s : G) :
    (𝔼 b, walk v (r + 1) (s - v b) * statistic v r h (s - v b)) =
      walk v (r + 2) s * statistic v (r + 1) h s := by
  simp only [walk_statistic, expect_sub_distrib]
  rw [← mul_expect, ← walk_step]
  congr 1
  rw [expect_comm]
  apply avg_ext
  intro i
  rw [walk_step, mul_expect]
  apply avg_ext
  intro b
  rw [sub_right_comm]

theorem split_statistic (r : ℕ) (h : I → ℝ) (a b : ℝ) (hab : a + b = 1) (s : G) :
    walk v (r + 2) s * statistic v (r + 1) h s =
      𝔼 i, walk v (r + 1) (s - v i) *
        (a * (h i - 𝔼 j, h j) + b * statistic v r h (s - v i)) := by
  simp only [mul_add, mul_left_comm (walk v _ _) a, mul_left_comm (walk v _ _) b,
    expect_add_distrib, ← mul_expect, fresh, retained]
  rw [← add_mul, hab, one_mul]

variable [Fintype G] [Nonempty I]

theorem posterior_variance (r : ℕ) (h : I → ℝ) :
    energy (walk v (r + 1)) (statistic v r h) ≤
      (𝔼 i, (h i - 𝔼 j, h j) ^ 2) / (r + 1 : ℝ) := by
  induction r with
  | zero =>
    have H := blend v 0 (statistic v 0 h) (fun b _ => h b - 𝔼 j, h j)
      (fun s => (fresh v 0 h s).symm)
    simpa only [energy, moment_const (walk_mass v 0), Nat.cast_zero, zero_add, div_one] using H
  | succ r ih =>
    let a : ℝ := 1 / ((r : ℝ) + 2)
    let b : ℝ := (r + 1 : ℝ) / (r + 2 : ℝ)
    have hab : a + b = 1 := by unfold a b; field_simp; ring
    let V := 𝔼 i, (h i - 𝔼 j, h j) ^ 2
    have H := blend v (r + 1) (statistic v (r + 1) h)
      (fun i s => a * (h i - 𝔼 j, h j) + b * statistic v r h s)
      (split_statistic v r h a b hab)
    simp only [energy_plus (walk_mass v (r + 1)) (statistic_mean v r h), mul_pow,
      expect_add_distrib, ← mul_expect, Fintype.expect_const] at H
    calc
      _ ≤ a ^ 2 * V + b ^ 2 * energy (walk v (r + 1)) (statistic v r h) := H
      _ ≤ a ^ 2 * V + b ^ 2 * (V / (r + 1 : ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) _
      _ = V / ((r + 1 : ℕ) + 1 : ℝ) := by
        unfold a b
        rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        field_simp
        ring

theorem posterior_bound (r : ℕ) (h : I → ℝ) :
    energy (walk v (r + 1)) (statistic v r h) ≤ (𝔼 i, h i ^ 2) / (r + 1 : ℝ) :=
  (posterior_variance v r h).trans (div_le_div_of_nonneg_right (center_bound h) (by positivity))

def divergence (r : ℕ) (x : I) := energy (walk v (r + 1)) (score v r x)

omit [Nonempty I] in
theorem divergence_nonneg (r : ℕ) (x : I) : 0 ≤ divergence v r x :=
  energy_nonneg (walk_nonneg v _) _

theorem divergence_bound (r : ℕ) (x : I) :
    divergence v r x ≤ Fintype.card I / (r + 1 : ℝ) := by
  classical
  let h (i : I) : ℝ := if x = i then Fintype.card I else 0
  have H : statistic v r h = score v r x := by
    funext s
    exact expect_boole_mul (fun i => score v r i s) x
  have hs : (𝔼 i, h i ^ 2) = Fintype.card I := by
    simp only [sq]
    exact (expect_boole_mul h x).trans (ite_eq_left rfl)
  unfold divergence
  rw [← H, ← hs]
  exact posterior_bound v r h

end FourierInference.Column
