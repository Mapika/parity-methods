module

public import FourierInference.TwoQueryEntropy

/-!
# The fair walk in a realized matching

The transition at an unmatched address is the identity. At a matched
address it is half the identity and half a permutation. Uniformity and
the expected number of traversals hold for each individual hidden word.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

structure Routing (Ω I : Type*) [Fintype Ω] [Fintype I] [DecidableEq I] where
  p : Law Ω
  m : ℕ
  pos : Ω → ℕ → I
  perm : ℕ → I ≃ I
  bit : Ω → ℕ → Bool
  start : ∀ f : I → ℝ, p.mean (fun x => f (pos x 0)) = (∑ i, f i) / Fintype.card I
  step : ∀ x t, t < m → pos x (t+1) = if bit x t then perm t (pos x t) else pos x t
  split : ∀ t, t < m → ∀ i,
    2 * p.mass (univ.filter fun x => pos x t = i ∧ bit x t = true) =
      if perm t i = i then 0 else p.mass (univ.filter fun x => pos x t = i)

namespace Routing

variable (R : Routing Ω I)

def active (t : ℕ) (i : I) := if R.perm t i = i then (0:ℝ) else 1

theorem weighted (t : ℕ) (ht : t < R.m) (f : I → ℝ) :
    2 * R.p.mean (fun x => if R.bit x t then f (R.pos x t) else 0) =
      R.p.mean (fun x => R.active t (R.pos x t) * f (R.pos x t)) := by
  let addr := fun x => R.pos x t
  unfold Law.mean
  rw [← sum_fiberwise univ addr,← sum_fiberwise univ addr
    (fun x => R.p.wt x * (R.active t (R.pos x t) * f (R.pos x t))),mul_sum]
  refine sum_congr rfl ?_
  intro i _
  let B := univ.filter fun x => R.pos x t = i
  have he : B.filter (fun x => R.bit x t = true) =
      univ.filter (fun x => R.pos x t = i ∧ R.bit x t = true) := by ext; simp [B]
  calc
    _ = 2 * ∑ x ∈ B, if R.bit x t then R.p.wt x * f i else 0 := by
      congr 1
      refine sum_congr rfl fun x hx => ?_
      have h : R.pos x t = i := (mem_filter.mp hx).2
      simp only [h, mul_ite, mul_zero]
    _ = (2 * R.p.mass (univ.filter fun x => R.pos x t = i ∧ R.bit x t = true)) * f i := by
      rw [← sum_filter, he,Law.mass, ← sum_mul,mul_assoc]
    _ = ∑ x ∈ B, R.p.wt x * (R.active t i * f i) := by
      rw [R.split t ht, ← sum_mul]
      unfold active
      split <;> simp [Law.mass,B]
    _ = _ := sum_congr rfl fun _ hx => by
      have h := (mem_filter.mp hx).2
      simp only [h]

theorem uniform {t : ℕ} (ht : t ≤ R.m) (f : I → ℝ) :
    R.p.mean (fun x => f (R.pos x t)) = (∑ i, f i) / Fintype.card I := by
  induction t generalizing f with
  | zero => exact R.start _
  | succ t ih =>
    let g := fun i => f (R.perm t i) - f i
    have eq (x) : f (R.pos x (t+1)) = f (R.pos x t) + if R.bit x t then g (R.pos x t) else 0 := by
      rw [R.step x t ht]
      split <;> simp [g]
    have hg : R.p.mean (fun x => R.active t (R.pos x t) * g (R.pos x t)) = 0 := by
      change R.p.mean (fun x => (fun i => R.active t i * g i) (R.pos x t)) = 0
      rw [ih (by omega) (fun i => R.active t i * g i)]
      have eq' (i) : R.active t i * g i = g i := by
        unfold active
        split
        · rename_i h; simp [g,h]
        · exact one_mul _
      simp only [eq', g,sum_sub_distrib,(R.perm t).sum_comp, sub_self, zero_div]
    have split := R.weighted t ht g
    have ha := ih (by omega) f
    unfold Law.mean at *
    simp only [eq,mul_add,sum_add_distrib]
    linarith

def visits (x : Ω) : ℝ := ∑ t ∈ range R.m, R.active t (R.pos x t)

def crosses (x : Ω) : ℝ := ∑ t ∈ range R.m, if R.bit x t then 1 else 0

def matched := ∑ t ∈ range R.m,
  ((univ.filter fun i => R.perm t i ≠ i).card : ℝ) / Fintype.card I

theorem expected_visits : R.p.mean R.visits = R.matched := by
  simp only [Law.mean,visits,matched,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro t ht
  have h := R.uniform (mem_range.mp ht).le (R.active t)
  have he (i) : R.active t i = if R.perm t i ≠ i then 1 else 0 := by
    unfold active
    split <;> simp_all
  simpa only [Law.mean,he,sum_boole] using h

theorem expected_crosses : 2 * R.p.mean R.crosses = R.matched := by
  rw [← R.expected_visits]
  simp only [Law.mean,crosses,visits,mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset Ω)) (t := range R.m)]
  refine sum_congr rfl ?_
  intro t ht
  simpa [Law.mean,mul_sum] using R.weighted t (mem_range.mp ht) (fun _ => 1)

end Routing
/-- For fixed start and word each legal string has probability 2^(-visits).
    There is no entropy contribution from a forced stay. -/
theorem Law.fair_bits (p : Law Ω) (v : Ω → ℕ)
    (h : ∀ x, p.wt x = (1/2:ℝ)^(v x)) : p.bits = p.mean (fun x => v x) := by
  rw [Law.bits,div_eq_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  unfold Law.mean
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp [h x,Real.log_pow,Real.log_inv,mul_assoc]

namespace Routing

variable (R : Routing Ω I)

/-- Average cost of a realized walk, in the chosen logarithmic units.
    The second term is the extra charge per crossing. -/
theorem expected_cost (base : ℕ → I → ℝ) (extra : ℝ) :
    R.p.mean (fun x => (∑ t ∈ range R.m, base t (R.pos x t)) + extra * R.crosses x) =
    (∑ t ∈ range R.m, (∑ i, base t i) / Fintype.card I) + extra * (R.matched / 2) := by
  have hb : R.p.mean (fun x => ∑ t ∈ range R.m, base t (R.pos x t)) =
      ∑ t ∈ range R.m, (∑ i, base t i) / Fintype.card I := by
    simp only [Law.mean,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t ht => R.uniform (mem_range.mp ht).le (base t)
  have hc : R.matched / 2 = R.p.mean R.crosses := by linarith [R.expected_crosses]
  rw [← hb,hc]
  simp only [Law.mean,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end Routing

end FourierInference.TwoQuery
