module

public import FourierInference.TwoQueryInfo

/-!
# The diagonal variance estimate for a label graph

Treat the adjacency matrix as a nonnegative symmetric function. The final
bound uses a fixed answer at each address only after averaging the label.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {V A I Ω : Type*} [Fintype V] [Fintype A] [Fintype I] [Fintype Ω]

namespace Law

theorem variance (p : Law Ω) (f : Ω → ℝ) :
    p.mean (fun x => (f x - p.mean f)^2) ≤ p.mean (fun x => (f x)^2) := by
  let a := p.mean f
  have he (x) : p.wt x * (f x - a)^2 = p.wt x * (f x)^2 -
      (p.wt x * f x) * (2*a) + p.wt x * a^2 := by ring
  change (∑ x, p.wt x * (f x - a)^2) ≤ _
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul,p.total,one_mul]
  change p.mean (fun x => (f x)^2) - a * (2*a) + a^2 ≤ _
  linarith [sq_nonneg a]

end Law

def row (G : V → V → ℝ) (u : V → ℝ) (v : V) := ∑ w, G v w * u w

theorem adjacency_bound (G : V → V → ℝ) (u : V → ℝ)
    (pos : ∀ i j, 0 ≤ G i j) (symm : ∀ i j, G i j = G j i)
    {D : ℝ} (deg : ∀ i, ∑ j, G i j ≤ D) :
    ∑ i, row G u i ^ 2 ≤ D * ∑ i, (∑ j, G i j) * (u i)^2 := by
  have he (i) : row G u i ^ 2 ≤ D * ∑ j, G i j * u j ^ 2 := by
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (f := G i) (g := fun j => G i j * (u j)^2) (fun j _ => pos i j)
      (fun j _ => mul_nonneg (pos i j) (sq_nonneg _)) ?_) ?_
    · intro j _
      exact le_of_eq (by ring)
    · exact mul_le_mul_of_nonneg_right (deg i) (sum_nonneg fun j _ =>
        mul_nonneg (pos i j) (sq_nonneg _))
  refine (sum_le_sum (s := univ) (fun i _ => he i)).trans ?_
  rw [← mul_sum, sum_comm]
  exact le_of_eq (congrArg (D * ·) (sum_congr rfl fun j _ => by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [symm i j]))

theorem variance_bound (p : Law Ω) (G : Ω → V → V → ℝ) (u : V → ℝ)
    (pos : ∀ z i j, 0 ≤ G z i j) (symm : ∀ z i j, G z i j = G z j i)
    {D : ℝ} (deg : ∀ z i, ∑ j, G z i j ≤ D) :
    ∑ i, p.mean (fun z => (row (G z) u i - p.mean (fun a => row (G a) u i))^2) ≤
      D * ∑ i, p.mean (fun z => ∑ j, G z i j) * (u i)^2 := by
  refine (sum_le_sum (s := univ) (fun i _ => p.variance (fun z => row (G z) u i))).trans ?_
  simp only [Law.mean]
  rw [sum_comm]
  calc
    _ ≤ ∑ z, p.wt z * (D * ∑ i, (∑ j, G z i j) * (u i)^2) := by
      refine sum_le_sum ?_
      intro z _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (adjacency_bound _ _ (pos z) (symm z) (deg z)) (p.nn z)
    _ = _ := by
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => sum_congr rfl fun j _ => ?_
      ring

/-- Block indicators permit arbitrary answer choices, even from the outcome
    whose matrix sum will be tested. The variance matrix has already been
    averaged before applying this pointwise inequality. -/
theorem indicator_bound [DecidableEq A] (p : Law Ω)
    (G : Ω → (I × A) → (I × A) → ℝ) (answer : I → A)
    (pos : ∀ z i j, 0 ≤ G z i j) (symm : ∀ z i j, G z i j = G z j i)
    {D : ℝ} (hD : 0 ≤ D) (deg : ∀ z i, ∑ j, G z i j ≤ D)
    (c : I → ℝ) (hc : ∀ i a, p.mean (fun z => ∑ j, G z (i,a) j) ≤ c i) :
    let u : I × A → ℝ := fun ia => if answer ia.1 = ia.2 then 1 else 0
    ∑ v, p.mean (fun z => (row (G z) u v - p.mean (fun a => row (G a) u v))^2) ≤
      D * ∑ i, c i := by
  intro u
  refine (variance_bound p G u pos symm deg).trans (mul_le_mul_of_nonneg_left ?_ hD)
  rw [Fintype.sum_prod_type]
  refine sum_le_sum ?_
  intro i _
  simpa [u,ite_pow] using hc i (answer i)

end FourierInference.TwoQuery
