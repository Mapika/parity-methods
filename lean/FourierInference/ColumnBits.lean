module

public import FourierInference.ColumnShift

/-!
# A finite binary testing bound

Any rule predicting a hidden subset makes at least one error per four
bits on average when the two laws across each cube edge have variation at most one half.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G J : Type*}

def miss (a b : Bool) : ℕ := if a = b then 0 else 1

theorem bit_test (a b : ℝ) (u v w : Bool) (h : u ≠ v) :
    a + b - |a - b| ≤ 2 * (a * miss u w + b * miss v w) := by
  cases u <;> cases v <;> cases w <;> simp [miss] at h ⊢ <;>
    linarith only [le_abs_self (a - b), neg_le_abs (a - b)]

def loss [Fintype G] (p : G → ℝ) (actual : Bool) (guess : G → Bool) : ℝ :=
  moment p fun s => miss actual (guess s)

theorem loss_pair [Fintype G] {p q : G → ℝ} (hp : ∑ s, p s = 1) (hq : ∑ s, q s = 1)
    (ht : ∑ s, |p s - q s| ≤ 1) {u v : Bool} (h : u ≠ v) (guess : G → Bool) :
    1 / 2 ≤ loss p u guess + loss q v guess := by
  have H := sum_le_sum (s := univ) (fun s _ => bit_test (p s) (q s) u v (guess s) h)
  simp only [sum_sub_distrib, sum_add_distrib, hp, hq, ← mul_sum] at H
  unfold loss moment
  linarith only [ht, H]

variable [DecidableEq J] [Fintype J]

def flip (j : J) : (J → Bool) ≃ (J → Bool) where
  toFun b k := if k = j then !(b k) else b k
  invFun b k := if k = j then !(b k) else b k
  left_inv b := by funext k; by_cases h : k = j <;> simp [h]
  right_inv b := by funext k; by_cases h : k = j <;> simp [h]

omit [Fintype J] in
theorem flip_at (b : J → Bool) (j : J) : flip j b j = !(b j) := by simp [flip]

def errors (b c : J → Bool) : ℕ := ∑ j, miss (b j) (c j)

variable [Fintype G] (P : (J → Bool) → G → ℝ)
  (mass : ∀ b, ∑ s, P b s = 1)
  (edge : ∀ b j, ∑ s, |P b s - P (flip j b) s| ≤ 1)

include mass edge in
theorem single_bit (j : J) (guess : G → Bool) :
    1 / 4 ≤ 𝔼 b, loss (P b) (b j) guess := by
  have H : (𝔼 _b : J → Bool, (1 / 2 : ℝ)) ≤
      𝔼 b, (loss (P b) (b j) guess + loss (P (flip j b)) (flip j b j) guess) := by
    refine avg_mono fun b => loss_pair (mass b) (mass _) (edge b j) ?_ guess
    rw [flip_at]
    cases b j <;> decide
  rw [Fintype.expect_const, expect_add_distrib,
    avg_comp (flip j) (fun b => loss (P b) (b j) guess)] at H
  linarith only [H]

include mass edge in
theorem cube_test (guess : G → J → Bool) :
    (Fintype.card J : ℝ) / 4 ≤
      𝔼 b, moment (P b) (fun s => (errors b (guess s) : ℝ)) := by
  calc
    _ = ∑ _j : J, (1 / 4 : ℝ) := by simp; ring
    _ ≤ ∑ j, 𝔼 b, loss (P b) (b j) (fun s => guess s j) :=
      sum_le_sum fun j _ => single_bit P mass edge j (fun s => guess s j)
    _ = _ := by
      rw [← expect_sum_comm]
      apply avg_ext
      intro b
      simp only [errors, Nat.cast_sum]
      exact (moment_sum (P b) (fun j s => (miss (b j) (guess s j) : ℝ))).symm

end FourierInference.Column
