module

public import FourierInference.ColumnCost

/-!
# From triples to a bound on shortest expressions

A shortest expression gives an encoding of independent bits by subset
sums. Compare the lower and upper bounds on errors of a fixed decoder.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I J : Type*} [AddCommGroup G] [Fintype J] [DecidableEq J]

theorem flip_sum (u : J → G) (b : J → Bool) (j : J) :
    subsetSum u (flip j b) - subsetSum u b = part (u j) (!(b j)) - part (u j) (b j) := by
  rw [subsetSum, subsetSum, ← sum_sub_distrib, sum_eq_single j]
  · rw [flip_at]
  · intro i _ h
    simp [flip, h]
  · simp

variable [DecidableEq G] [Fintype G] [Fintype I] [Nonempty I]
variable {v : I → G} {d : ℕ} (C : Cost v d)

theorem subset_edge {t : ℕ} (ht : ∀ i, divergence v t i ≤ 1 / 4) {o : I}
    (ho : v o = 0) (u : J → I) (b : J → Bool) (j : J) :
    (∑ s, |walk v t (s - subsetSum (v ∘ u) b) -
      walk v t (s - subsetSum (v ∘ u) (flip j b))|) ≤ 1 := by
  have H := flip_sum (v ∘ u) b j
  cases h : b j with
  | false =>
    simp only [h, Bool.not_false, part, ↓reduceIte, Bool.false_eq_true, sub_zero, Function.comp_apply] at H
    rw [sub_eq_iff_eq_add.mp H, add_comm (v (u j))]
    exact shifted_zero ht ho (u j) _
  | true =>
    simp only [h, Bool.not_true, part, ↓reduceIte, Bool.false_eq_true, zero_sub, Function.comp_apply] at H
    have H' := congrArg Neg.neg H
    rw [neg_sub, neg_neg, sub_eq_iff_eq_add, add_comm (v (u j))] at H'
    rw [H']
    simp_rw [abs_sub_comm (walk v t (_ - (_ + v (u j))))]
    exact shifted_zero ht ho (u j) _

/-- At the stopping time, the mean number of bit errors is bounded from
both sides. The discount is one in general and two in characteristic two. -/
theorem short_at {t : ℕ} (ht : ∀ i, divergence v t i ≤ 1 / 4) {o : I}
    (ho : v o = 0) (u : J → I) (hu : C.w (∑ i, v (u i)) = Fintype.card J) :
    d * Fintype.card J ≤ 16 * t := by
  let P (b : J → Bool) (s : G) := walk v t (s - subsetSum (v ∘ u) b)
  have mass (b : J → Bool) : ∑ s, P b s = 1 :=
    (sum_shift (walk v t) _).trans (walk_mass v t)
  obtain ⟨guess, report⟩ := C.decode u hu t
  have hl := cube_test P mass (subset_edge ht ho u) guess
  let E (b : J → Bool) := moment (P b) fun s => (errors b (guess s) : ℝ)
  have h (b : J → Bool) : (d : ℝ) * E b ≤ 4 * (t : ℝ) := by
    calc
      _ = moment (P b) (fun s => (d : ℝ) * errors b (guess s)) :=
        (moment_scale _ _ _).symm
      _ ≤ moment (P b) (fun _ => 4 * (t : ℝ)) := by
        apply sum_le_sum
        intro s _
        by_cases h0 : P b s = 0
        · simp [h0]
        · apply mul_le_mul_of_nonneg_left _ (walk_nonneg v t _)
          change (d : ℝ) * errors b (guess s) ≤ 4 * (t : ℝ)
          exact_mod_cast report b s (C.walk_cost t h0)
      _ = _ := moment_const (mass b) _
  have hh : (d : ℝ) * (𝔼 b, E b) ≤ 4 * (t : ℝ) := by
    rw [mul_expect]
    exact expect_le univ_nonempty fun b _ => h b
  have H : (d : ℝ) * Fintype.card J ≤ 16 * (t : ℝ) := by
    change (Fintype.card J : ℝ) / 4 ≤ 𝔼 b, E b at hl
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) d), hh]
  exact_mod_cast H

omit [DecidableEq J] in
/-- With density at least a and an available zero label, every shortest
sum has length at most 16 b (32 + h) divided by the discount. -/
theorem short_expression (R : Reflection v) (A : ∀ x, Triples v x)
    {a : ℝ} (ha : 0 < a) (hA : ∀ i, a ≤ (A i).density)
    {b h : ℕ} (hb : 4 ≤ a * b) (hh : a * Fintype.card I ≤ (2 : ℝ) ^ h)
    {o : I} (ho : v o = 0) (u : J → I) (hu : C.w (∑ i, v (u i)) = Fintype.card J) :
    d * Fintype.card J ≤ 16 * (b * (32 + h)) :=
  by
    classical
    exact short_at C (small_divergence R A ha hA hb hh) ho u hu

end FourierInference.Column
