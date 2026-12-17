module

public import FourierInference.TwoQueryInfo
public import Mathlib.InformationTheory.Coding.Kraft

/-!
# Entropy of the segment records

Apply Kraft to the finite alphabet of records after fixing a hidden word
and a starting vertex. No bound on the number of segments is built into
the distribution.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

open InformationTheory Real

namespace Law

variable {Ω Γ : Type*} [Fintype Ω] (p : Law Ω)

def bits := p.mean (fun x => -log (p.wt x)) / log 2

theorem entropy_test {q : Ω → ℝ} (pos : ∀ x, 0 < q x) (h : ∑ x, q x ≤ 1) :
    p.bits ≤ p.mean (fun x => -log (q x)) / log 2 := by
  have hn := p.log_moment (q := q) (f := fun _ => 1) (fun x => (pos x).le)
    (fun x _ => pos x) (fun _ => one_pos) one_pos (by simpa using h)
  have he : p.div q = p.mean (fun x => - log (q x)) - p.mean (fun x => -log (p.wt x)) := by
    unfold div mean
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro x _
    by_cases hz : p.wt x = 0
    · simp [hz]
    simp only [log_div hz (pos x).ne']
    ring
  rw [he, log_one, add_zero] at hn
  have zero : p.mean (fun _ => 0) = 0 := by simp [mean]
  rw [zero] at hn
  exact div_le_div_of_nonneg_right (sub_nonneg.mp hn) (log_pos (by norm_num)).le

variable [Fintype Γ] [Nonempty Γ]

theorem record_bound (code : Ω → List Γ) (readable : ∀ x y, code x <+: code y → x = y) :
    p.bits ≤ p.mean (fun x => (code x).length) * (log (Fintype.card Γ) / log 2) := by
  classical
  let S := univ.image code
  have hp : IsPrefixFree (S : Set (List Γ)) := by
    intro w hw v hv h
    obtain ⟨x, _, rfl⟩ := mem_image.mp hw
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    exact congrArg code (readable x y h)
  have hi : Function.Injective code := fun x y h => readable x y (by rw [h])
  have hc : 0 < (Fintype.card Γ : ℝ) := by exact_mod_cast Fintype.card_pos
  let q := fun x => (1 / (Fintype.card Γ : ℝ)) ^ (code x).length
  have hq : ∑ x, q x ≤ 1 := by
    have := hp.finsetSum_one_div_card_pow_length_le_one
    unfold S at this
    rw [sum_image hi.injOn] at this
    exact this
  refine le_trans (p.entropy_test (q := q) (fun x => by unfold q; positivity) hq) ?_
  have eq (x) : -log (q x) = (code x).length * log (Fintype.card Γ) := by
    simp [q,log_pow,log_inv]
  simp only [eq, mean, ← mul_assoc, ← sum_mul, mul_div_assoc]
  exact le_rfl

theorem charge (code : Ω → List Γ) (readable : ∀ x y, code x <+: code y → x = y)
    (cost : Ω → ℝ) {J S : ℝ} (_hS : 0 < S)
    (hJ : log (Fintype.card Γ) / log 2 ≤ J)
    (segments : ∀ x, ((code x).length : ℝ) ≤ 1 + 4 * cost x / S) :
    p.bits ≤ J * (1 + 4 * p.mean cost / S) := by
  have hnn : 0 ≤ p.mean (fun x => (code x).length) :=
    sum_nonneg fun x _ => mul_nonneg (p.nn x) (Nat.cast_nonneg _)
  have hcard : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos (α := Γ)
  have hj : 0 ≤ J := (div_nonneg (log_nonneg hcard) (log_pos (by norm_num)).le).trans hJ
  have hm : p.mean (fun x => (code x).length) ≤ 1 + 4 * p.mean cost / S := by
    have h := sum_le_sum (s := (univ : Finset Ω)) fun x _ =>
      mul_le_mul_of_nonneg_left (segments x) (p.nn x)
    have eq (x) : p.wt x * (1 + 4 * cost x / S) = p.wt x + 4 * (p.wt x * cost x) / S := by
      ring
    simp only [eq,sum_add_distrib,p.total,sum_ratio,← mul_sum] at h
    exact h
  rw [mul_comm J]
  exact (p.record_bound code readable).trans
    ((mul_le_mul_of_nonneg_left hJ hnn).trans (mul_le_mul_of_nonneg_right hm hj))

end Law
end FourierInference.TwoQuery
