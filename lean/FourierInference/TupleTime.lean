module

public import FourierInference.TupleContraction
public import FourierInference.ColumnWords

/-!
# From the contraction to a sparse expression

A sufficient condition in terms of two integers, the size of each pool
and the number of rounds. It also works for general finite abelian groups.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

structure Ready (N h s j : ℕ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  large : B / (s+1 : ℝ) ≤ 1 / 128
  variance : Tuple.variance N h s B ≤ 1 / 512
  rounds : (N : ℝ) / (s + 1) ≤ 2 ^ j / 8

def steps (h s j : ℕ) := (s+1) + j * (h*(s+1))
def radius (h s j : ℕ) := 16 * steps h s j

theorem steps_succ (h s j : ℕ) :
    steps h s (j+1) = steps h s j + h*(s+1) := by
  simp only [steps, Nat.succ_mul, Nat.add_assoc]

variable {G I E : Type*} [AddCommGroup G] [Fintype I] [DecidableEq G] [Nonempty I]
  [DecidableEq I] [Fintype E] [Fintype G] [Nonempty E]
  {h s : ℕ} {v : I → G} {x : I} {B : ℝ} {j : ℕ}

theorem run (T : ∀ i, Batch v i h E) (ok : ∀ i, (T i).Balanced B)
    (ready : Ready (Fintype.card I) h s j B) (k : ℕ) (x : I) :
    divergence v (steps h s k) x ≤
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
    apply ((T x).contract hp (ok x) s ih).trans
    have H : (s+1 : ℝ) ≤ (steps h s k : ℝ) + 1 := by
      have h₁ : s+1 ≤ steps h s k := Nat.le_add_right _ _
      have h₂ : (s+1 : ℝ) ≤ steps h s k := by exact_mod_cast h₁
      linarith
    have Q := (div_le_div_of_nonneg_left hp (by positivity) H).trans ready.large
    have R := mul_le_mul_of_nonneg_right ready.variance
      (show 0 ≤ 1 + ((Fintype.card I : ℝ) / (s+1) / 2 ^ k + 1 / 8) by positivity)
    rw [div_mul_eq_div_div]
    linarith only [R, Q, show 0 ≤ (Fintype.card I : ℝ) / (s+1) / 2^k by positivity]

theorem tiny (T : ∀ i, Batch v i h E) (ok : ∀ i, (T i).Balanced B)
    (ready : Ready (Fintype.card I) h s j B) (x : I) :
    divergence v (steps h s j) x ≤ 1/4 := by
  apply (run T ok ready j x).trans
  have H := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^j)).mpr
    (show (Fintype.card I : ℝ) / (s + 1) ≤ 1/8 * 2^j by linarith only [ready.rounds])
  linarith only [H]

theorem short (gen : Generates v) (R : Reflection v) (T : ∀ i, Batch v i h E)
    (ok : ∀ i, (T i).Balanced B) (ready : Ready (Fintype.card I) h s j B)
    {o : I} (ho : v o = 0) (dbl : ∀ i, ∃ l, v l = v i + v i) (g : G) :
    length v g ≤ radius h s j := by
  have H (i : I) : length v (v i + v i) + 1 ≤ 2 := by
    obtain ⟨l, hl⟩ := dbl i
    rw [← hl]
    exact Nat.succ_le_succ (length_one v l)
  obtain ⟨u, hu⟩ := shortest gen g
  let C := wordCost gen R 1 H
  have hC : C.w (∑ i, v (u i)) = Fintype.card (Fin (length v g)) := by
    rw [hu, Fintype.card_fin]; rfl
  simpa only [one_mul, radius, Fintype.card_fin] using short_at C (tiny T ok ready) ho u hC

end FourierInference.Tuple
