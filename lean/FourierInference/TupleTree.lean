module

public import FourierInference.TupleSimplex

/-!
# Adaptive trees on an arbitrary finite alphabet

For the part that uses the full number of queries, the sum of absolute
output weights contracts one factor per query, even with repeated addresses.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

inductive Tree (I S : Type*) : ℕ → Type _
  | done {r : ℕ} (a : S) : Tree I S r
  | ask {r : ℕ} (i : I) (sub : S → Tree I S r) : Tree I S (r+1)

variable {I S L : Type*} [Fintype S] [DecidableEq S] {r : ℕ}

namespace Tree

def answer (z : I → S) : {r : ℕ} → Tree I S r → S
  | _, done a => a
  | _, ask i sub => answer z (sub (z i))

def top (e : I → S → ℝ) : {r : ℕ} → Tree I S r → S → ℝ
  | 0, done a => point a
  | _+1, done _ => fun _ => 0
  | _+1, ask i sub => fun b => ∑ a, e i a * top e (sub a) b

theorem estimate (T : Tree I S r) (e : I → S → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ i, norm₁ (e i) ≤ a) : norm₁ (top e T) ≤ a^r := by
  induction T with
  | @done r x =>
    cases r with
    | zero => simp [top, (point_law x).norm]
    | succ r => simp [top, norm₁, pow_nonneg ha]
  | @ask r i sub ih =>
    rw [top]
    apply (norm_sum (e i) (fun b => top e (sub b))).trans
    apply (sum_le_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left (ih b)
      (abs_nonneg (e i b)))).trans
    rw [← sum_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (he i) (pow_nonneg ha r)

def linearStep (z v : I → S → ℝ) : {r : ℕ} → Tree I S r → S → ℝ
  | _, done _ => fun _ => 0
  | _+1, ask i sub => fun b =>
      ∑ a, (v i a * top z (sub a) b + (z i a - v i a) * linearStep z v (sub a) b)

theorem telescope (T : Tree I S r) (z v : I → S → ℝ) (b : S) :
    top z T b - top (z-v) T b = linearStep z v T b := by
  induction T with
  | @done r x => cases r <;> simp [top, linearStep]
  | @ask r i sub ih =>
    simp only [top, linearStep, ← sum_sub_distrib, Pi.sub_apply]
    apply sum_congr rfl
    intro a _
    rw [← ih]
    ring

end Tree

structure Ensemble (I S L : Type*) [Fintype L] (r : ℕ) where
  tree : L → Tree I S r
  weights : L → ℝ
  prob : Law weights

namespace Ensemble

variable [Fintype L] (P : Ensemble I S L r)

def mean (z : I → S) (b : S) := ∑ l, P.weights l * point ((P.tree l).answer z) b

theorem mean_law (z : I → S) : Law (P.mean z) := by
  constructor
  · intro b
    exact sum_nonneg fun l _ => mul_nonneg (P.prob.nn l) ((point_law _).nn _)
  · unfold mean
    rw [sum_comm]
    simp only [← mul_sum, (point_law _).mass, mul_one, P.prob.mass]

def top (e : I → S → ℝ) (b : S) := ∑ l, P.weights l * ((P.tree l).top e b)

theorem estimate (e : I → S → ℝ) {a : ℝ} (ha : 0 ≤ a) (he : ∀ i, norm₁ (e i) ≤ a) :
    norm₁ (P.top e) ≤ a^r :=
  norm_mean (u := fun l => (P.tree l).top e) P.prob fun l => (P.tree l).estimate e ha he

theorem telescope (z v : I → S → ℝ) (b : S) :
    P.top z b - P.top (z-v) b = ∑ l, P.weights l * ((P.tree l).linearStep z v b) := by
  simp only [top, ← Tree.telescope, mul_sub, sum_sub_distrib]

end Ensemble

end FourierInference.Tuple
