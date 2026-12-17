module

public import FourierInference.TwoQueryWeights

/-!
# Two bounds on a degree under the joint law

The comparison measure need not have total mass one. Relative entropy
in this file uses the natural logarithm.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

open Real

variable {Ω : Type*} [Fintype Ω]

namespace Law

variable (p : Law Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ x, p.wt x * f x

def div (q : Ω → ℝ) : ℝ := p.mean (fun x => log (p.wt x / q x))

theorem log_term {a b c f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b)
    (hc : 0 < c) (hf : 0 < f) :
    a * log f ≤ a * log (a / b) + a * log c + b * f / c - a := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa using div_nonneg (mul_nonneg hb hf.le) hc.le
  have hb' := hab h
  have hm := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < b * f / c / a by positivity)) h.le
  have eq : a * (b * f / c / a - 1) = b * f / c - a := by field_simp
  rw [eq, log_div (by positivity) h.ne', log_div (by positivity) hc.ne',
    log_mul hb'.ne' hf.ne'] at hm
  rw [log_div h.ne' hb'.ne']
  linarith

theorem sum_ratio (f : Ω → ℝ) (c : ℝ) : ∑ x, f x / c = (∑ x, f x) / c := by
  simp only [div_eq_mul_inv, sum_mul]

theorem log_moment {q f : Ω → ℝ} {c : ℝ}
    (hq : ∀ x, 0 ≤ q x) (habs : ∀ x, 0 < p.wt x → 0 < q x)
    (hf : ∀ x, 0 < f x) (hc : 0 < c) (hm : ∑ x, q x * f x ≤ c) :
    p.mean (fun x => log (f x)) ≤ p.div q + log c := by
  have h := sum_le_sum (s := (univ : Finset Ω)) fun x _ =>
    log_term (p.nn x) (hq x) (habs x) hc (hf x)
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_ratio, p.total, one_mul] at h
  unfold div mean
  linarith [(div_le_one hc).mpr hm]

theorem div_nn (q : Law Ω) (habs : ∀ x, 0 < p.wt x → 0 < q.wt x) :
    0 ≤ p.div q.wt := by
  have h := p.log_moment (q := q.wt) (f := fun _ => 1) q.nn habs (fun _ => one_pos)
    one_pos (by simp [q.total])
  simpa [mean] using h

/-- Expected cost of a stay. The joint law is compared with the
    product of the marginals, and c bounds the independent mean degree. -/
theorem stay (q : Law Ω) (habs : ∀ x, 0 < p.wt x → 0 < q.wt x)
    {d : Ω → ℝ} (hd : ∀ x, 0 ≤ d x) {R c : ℝ} (hR : 0 < R) (hc : q.mean d ≤ c) :
    p.mean (fun x => log (1 + d x / R)) ≤ p.div q.wt + log (1+c/R) := by
  have hc' : 0 ≤ c := le_trans (sum_nonneg fun x _ =>
    mul_nonneg (q.nn x) (hd x)) hc
  refine p.log_moment (f := fun x => 1 + d x / R) q.nn habs
    (fun x => by have := hd x; positivity) (by positivity) ?_
  simp only [mul_add,mul_one,sum_add_distrib, q.total, ← mul_div_assoc, sum_ratio]
  exact add_le_add_right (div_le_div_of_nonneg_right hc hR.le) _

/-- Probability of paying for a degree above the trimming threshold. -/
theorem trim (q : Law Ω) (habs : ∀ x, 0 < p.wt x → 0 < q.wt x)
    {d : Ω → ℝ} (hd : ∀ x, 0 ≤ d x) {D c : ℝ} (hD : 0 < D) (hc : q.mean d ≤ c) :
    p.mass (univ.filter fun x => D < d x) ≤ 4*c/D + 2 * p.div q.wt / log 2 := by
  classical
  let E := univ.filter fun x => D < d x
  have mark : q.mass E ≤ c / D := by
    refine (le_div_iff₀ hD).mpr ?_
    unfold mass
    rw [sum_mul]
    refine le_trans (sum_le_sum (g := fun x => q.wt x * d x) ?_) (le_trans ?_ hc)
    · intro x hx
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le (q.nn x)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun x _ _ => mul_nonneg (q.nn x) (hd x)
  let f := fun x => if x ∈ E then (2:ℝ) else 1
  have hf : ∀ x, 0 < f x := by intro x; unfold f; split <;> norm_num
  have moment : ∑ x, q.wt x * f x ≤ 1 + q.mass E := by
    have eq (x) : q.wt x * f x = q.wt x + if x ∈ E then q.wt x else 0 := by
      unfold f; split <;> ring
    simp only [eq, sum_add_distrib, q.total, ← sum_filter]
    simp [mass]
  have h := p.log_moment q.nn habs hf (add_pos_of_pos_of_nonneg one_pos (q.mass_nn E)) moment
  have eq : p.mean (fun x => log (f x)) = p.mass E * log 2 := by
    simp [mean,f,mass,sum_mul, apply_ite log, mul_ite]
  rw [eq] at h
  have bound := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos (q.mass_nn E))
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [log_div (by norm_num) (by norm_num), log_one] at hl
  have hhalf : 1/2 ≤ log 2 := by linarith
  have ht := mul_le_mul_of_nonneg_right hhalf (p.mass_nn E)
  have hk := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hdiv : p.div q.wt ≤ p.div q.wt / log 2 :=
    (le_div_iff₀ (by linarith : 0 < log 2)).mpr
      (mul_le_of_le_one_right (p.div_nn q habs) (by linarith))
  change p.mass E ≤ _
  rw [mul_div_assoc,mul_div_assoc]
  linarith [q.mass_nn E]

end Law
end FourierInference.TwoQuery
