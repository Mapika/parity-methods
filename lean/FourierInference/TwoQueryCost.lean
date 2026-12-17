module

public import FourierInference.TwoQueryDescription

/-!
# Reference cost and likelihood of one path

A row can have parallel edges. Only an upper estimate on each realized
step's charge for its reference likelihood is needed.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

open Real

variable {V : Type*} [Fintype V]

namespace Kernel

def shift (P : Kernel V) (f : ℕ) : Kernel V where
  step := afterStep P.step f
  nn := fun _ _ _ => P.nn _ _ _
  row := fun _ _ => P.row _ _

/-- Sufficient local hypotheses for the strict-prefix condition on Walks. -/
theorem cheap (P : Kernel V) (path : ℕ → V) (cost : ℕ → ℝ) (m : ℕ)
    (steps : ∀ i < m, 0 < P.step i (path i) (path (i+1)) ∧
      -log (P.step i (path i) (path (i+1))) ≤ (cost (i+1) - cost i) * log 2)
    {f t : ℕ} (ht : f+t < m) {S : ℝ} (low : 4 * (cost (f+t) - cost f) < S) :
    1 < (2:ℝ)^(S/4) * (P.shift f).prob (afterStep path f) t := by
  let g := fun i => P.step (f+i) (path (f+i)) (path (f+i+1))
  have hg (i) (hi : i ∈ range t) : 0 < g i := (steps (f+i) (by have := mem_range.mp hi; omega)).1
  have he : (P.shift f).prob (afterStep path f) t = ∏ i ∈ range t, g i := by
    simp only [prob,shift,afterStep,← Nat.add_assoc,g]
  rw [he]
  have hpos := prod_pos hg
  have hl : 0 < log 2 := log_pos (by norm_num)
  apply (log_pos_iff (by positivity)).mp
  rw [log_mul (by positivity) hpos.ne', log_rpow (by norm_num), log_prod (fun i hi => (hg i hi).ne')]
  have hcost : ∑ i ∈ range t, -log (g i) ≤ (cost (f+t) - cost f) * log 2 := by
    calc
      _ ≤ ∑ i ∈ range t, (cost (f+i+1) - cost (f+i)) * log 2 :=
        sum_le_sum fun i hi => (steps (f+i) (by have := mem_range.mp hi; omega)).2
      _ = _ := by
        rw [← sum_mul]
        have h := sum_range_sub (fun i => cost (f+i)) t
        simp only [← Nat.add_assoc,Nat.add_zero] at h
        rw [h]
  rw [sum_neg_distrib] at hcost
  linarith [mul_lt_mul_of_pos_right low hl]

/-- The transition with one unit per edge and R units for staying. -/
def graph (d : ℕ → V → V → ℝ) (hd : ∀ t v w, 0 ≤ d t v w)
    (R : ℝ) (hR : 0 < R) [DecidableEq V] : Kernel V where
  step t v w := (d t v w + if v = w then R else 0) / (R + ∑ u, d t v u)
  nn := by
    intro t v w
    have := hd t v w
    have : 0 ≤ ∑ u, d t v u := sum_nonneg fun u _ => hd t v u
    exact div_nonneg (add_nonneg (hd t v w) (by split <;> positivity)) (by positivity)
  row := by
    intro t v
    rw [Law.sum_ratio, sum_add_distrib]
    have h : 0 ≤ ∑ u, d t v u := sum_nonneg fun u _ => hd t v u
    simp [div_le_one (show 0 < R + ∑ u, d t v u by positivity),add_comm]

theorem reference [DecidableEq V] (d : ℕ → V → V → ℝ) (hd : ∀ t v w, 0 ≤ d t v w)
    {R : ℝ} (hR : 0 < R) (t : ℕ) (v w : V) (ok : v = w ∨ 1 ≤ d t v w) :
    0 < (graph d hd R hR).step t v w ∧
    -log ((graph d hd R hR).step t v w) ≤ log (1 + (∑ u, d t v u)/R) +
      (if v = w then 0 else log R) := by
  let D := ∑ u, d t v u
  have hD : 0 ≤ D := sum_nonneg fun u _ => hd t v u
  have h : 0 < R + D := add_pos_of_pos_of_nonneg hR hD
  have hlog : log (1 + D / R) = log (R+D) - log R := by
    rw [← log_div h.ne' hR.ne']
    congr 1
    field_simp
  change 0 < (d t v w + if v = w then R else 0)/(R+D) ∧
    -log ((d t v w + if v = w then R else 0)/(R+D)) ≤ log (1 + D/R) +
      (if v = w then 0 else log R)
  rw [hlog]
  by_cases hvw : v = w
  · rw [ite_eq_left hvw, ite_eq_left hvw]
    have ge : R ≤ d t v w + R := le_add_of_nonneg_left (hd _ _ _)
    have pos := hR.trans_le ge
    exact ⟨div_pos pos h, by rw [log_div pos.ne' h.ne']; linarith [log_le_log hR ge]⟩
  · simp only [ite_eq_right hvw,add_zero]
    have ge := ok.resolve_left hvw
    have pos := one_pos.trans_le ge
    exact ⟨div_pos pos h, by rw [log_div pos.ne' h.ne']; linarith [log_nonneg ge]⟩

end Kernel
end FourierInference.TwoQuery
