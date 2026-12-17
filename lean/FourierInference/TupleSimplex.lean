module

public import FourierInference.TupleTheorem

/-!
# Finite alphabet prediction

One-hot encoding and its exact discrepancy from a scaled correct answer.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

variable {S L : Type*} [Fintype S] [DecidableEq S]

def norm₁ (u : S → ℝ) := ∑ b, |u b|
def point (x b : S) : ℝ := if b = x then 1 else 0

structure Law (p : S → ℝ) : Prop where
  nn : ∀ b, 0 ≤ p b
  mass : ∑ b, p b = 1

theorem point_law (x : S) : Law (point x) := by
  constructor
  · intro b; unfold point; split <;> norm_num
  · simp [point]

omit [DecidableEq S] in
theorem Law.norm {p : S → ℝ} (h : Law p) : norm₁ p = 1 := by
  simp only [norm₁, abs_of_nonneg (h.nn _), h.mass]

omit [DecidableEq S] in
theorem norm_add (u v : S → ℝ) : norm₁ (u+v) ≤ norm₁ u + norm₁ v := by
  simp only [norm₁, Pi.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun b _ => abs_add_le _ _

omit [DecidableEq S] in
theorem norm_div (u : S → ℝ) {d : ℝ} (hd : 0 < d) :
    norm₁ (fun b => u b / d) = norm₁ u / d := by
  simp only [norm₁, abs_div, abs_of_pos hd]
  simp only [div_eq_mul_inv, sum_mul]

omit [DecidableEq S] in
theorem norm_sum [Fintype L] (w : L → ℝ) (u : L → S → ℝ) :
    norm₁ (fun b => ∑ i, w i * u i b) ≤ ∑ i, |w i| * norm₁ (u i) := by
  simp only [norm₁, mul_sum]
  rw [sum_comm (s := (univ : Finset L))]
  refine sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, le_refl]

omit [DecidableEq S] in
theorem norm_mean [Fintype L] {w : L → ℝ} (h : Law w) {u : L → S → ℝ} {a : ℝ}
    (hu : ∀ i, norm₁ (u i) ≤ a) : norm₁ (fun b => ∑ i, w i * u i b) ≤ a := by
  apply (norm_sum w u).trans
  simp only [abs_of_nonneg (h.nn _)]
  simpa only [← sum_mul, h.mass, one_mul] using
    sum_le_sum (s := (univ : Finset L)) (fun i _ => mul_le_mul_of_nonneg_left (hu i) (h.nn i))

theorem discrepancy (x : S) {p : S → ℝ} (h : Law p) (e : ℝ) :
    norm₁ (fun b => (1-e)*point x b - p b) = |(1-p x)-e| + (1-p x) := by
  have H (b : S) : |(1-e)*point x b - p b| =
      p b + (if b = x then |(1-p x)-e| - p x else 0) := by
    by_cases hbx : b = x
    · subst b; simp [point, sub_right_comm (1:ℝ) e (p x)]
    · simp [point, hbx, abs_of_nonneg (h.nn b)]
  simp only [norm₁, H, sum_add_distrib, h.mass, sum_ite_eq', mem_univ, ite_true]
  ring

theorem error_bound (x : S) {p : S → ℝ} (h : Law p) {e η : ℝ} (he : 0 ≤ η)
    (hp : 1 - p x ≤ e + η) :
    norm₁ (fun b => (1-e)*point x b - p b) ≤ e + 2*η := by
  rw [discrepancy x h]
  rcases le_total (1-p x) e with hl|hl
  · rw [abs_of_nonpos (by linarith : 1-p x-e ≤ 0)]; linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-p x-e)]; linarith

end FourierInference.Tuple
