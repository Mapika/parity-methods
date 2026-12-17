module

public import FourierInference.JointBatch

/-!
# Iterating on a core of the sampled columns

A label may participate in a sum without ever being a target of repair.
The size conditions relate pool length, price, and number of rounds.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

structure Size (N h s j : ℕ) (B L : ℝ) : Prop where
  nonneg : 0 ≤ B
  level : 0 ≤ L
  large : B / (s+1 : ℝ) ≤ 1 / 128
  variance : price h s L ≤ 1 / 512
  rounds : (N : ℝ) / (s + 1) ≤ 2 ^ j / 8

variable {G I E X : Type*} [AddCommGroup G] [Fintype I] [DecidableEq G] [Nonempty I]
  [DecidableEq I] [Fintype E] [Fintype G] [Nonempty E]
  {h s : ℕ} {v : I → G} {x : I} {B L : ℝ} {j : ℕ}

/-- Recursive shifts need only be controlled at the indexed targets. -/
structure Closed {ι : X → I} (T : ∀ x, Batch v (ι x) h E) (B L : ℝ) : Prop where
  left : ∀ x, Subsets (T x).left L
  right : ∀ x, Subsets (T x).right L
  last : ∀ x i, (𝔼 e, atom ((T x).last e) i) ≤ B
  child : ∀ x e, ∃ y, ι y = (T x).last e

theorem core_run {ι : X → I} (T : ∀ i, Batch v (ι i) h E)
    (ok : Closed T B L) (ready : Size (Fintype.card I) h s j B L) (k : ℕ) (x : X) :
    divergence v (steps h s k) (ι x) ≤
      (Fintype.card I : ℝ) / (s+1) / 2^k + 1 / 8 := by
  have hp := ready.nonneg
  induction k generalizing x with
  | zero =>
    apply (divergence_bound _ _ _).trans
    have H : (s+1 : ℝ) ≤ (steps h s 0 : ℝ) + 1 := by simp [steps]
    rw [pow_zero, div_one]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) H).trans
      (le_add_of_nonneg_right (by norm_num))
  | succ k ih =>
    rw [steps_succ, pow_succ]
    have hi (e : E) : divergence v (steps h s k) ((T x).last e) ≤
        (Fintype.card I : ℝ) / (s+1) / 2^k + 1 / 8 := by
      obtain ⟨y, hy⟩ := ok.child x e
      rw [← hy]
      exact ih y
    apply (contract (T x) ready.level (ok.left x) (ok.right x) (ok.last x) s (ih x) hi).trans
    have H : (s+1 : ℝ) ≤ (steps h s k : ℝ) + 1 := by
      have h₁ : s+1 ≤ steps h s k := Nat.le_add_right _ _
      have h₂ : (s+1 : ℝ) ≤ steps h s k := by exact_mod_cast h₁
      linarith
    have Q := (div_le_div_of_nonneg_left hp (by positivity) H).trans ready.large
    have R := mul_le_mul_of_nonneg_right ready.variance
      (show 0 ≤ 1 + ((Fintype.card I : ℝ) / (s+1) / 2 ^ k + 1 / 8) by positivity)
    rw [div_mul_eq_div_div]
    linarith only [R, Q, show 0 ≤ (Fintype.card I : ℝ) / (s+1) / 2^k by positivity]

theorem core_tiny {ι : X → I} (T : ∀ i, Batch v (ι i) h E)
    (ok : Closed T B L) (ready : Size (Fintype.card I) h s j B L) (x : X) :
    divergence v (steps h s j) (ι x) ≤ 1/4 := by
  apply (core_run T ok ready j x).trans
  have H := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^j)).mpr
    (show (Fintype.card I : ℝ) / (s + 1) ≤ 1/8 * 2^j by linarith only [ready.rounds])
  linarith only [H]
end FourierInference.Joint
