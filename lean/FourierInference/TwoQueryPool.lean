module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod

/-!
# Short prefixes and the label test

For a time-inhomogeneous walk the mass of one path is bounded by the mass
of its endpoint. The set used below may include extra endpoints. All that
is needed is that it includes every short prefix and has controlled size.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {V A : Type*} [Fintype V] [DecidableEq V]

/-- Dominating transitions for individual paths. Parallel edges may be aggregated. -/
structure Kernel (V : Type*) [Fintype V] where
  step : ℕ → V → V → ℝ
  nn : ∀ i v w, 0 ≤ step i v w
  row : ∀ i v, ∑ w, step i v w ≤ 1

namespace Kernel

variable (P : Kernel V)

def mass (z : V) : ℕ → V → ℝ
  | 0 => fun v => if z = v then 1 else 0
  | i + 1 => fun w => ∑ v, mass z i v * P.step i v w

def prob (x : ℕ → V) (t : ℕ) :=
  ∏ i ∈ range t, P.step i (x i) (x (i + 1))

theorem mass_nn (z : V) (t : ℕ) (v : V) : 0 ≤ P.mass z t v := by
  induction t generalizing v with
  | zero => simp [mass]; split <;> norm_num
  | succ t ih =>
    rw [mass]
    exact sum_nonneg fun u _ => mul_nonneg (ih u) (P.nn _ _ _)

theorem mass_le (z : V) (t : ℕ) : ∑ v, P.mass z t v ≤ 1 := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    simp only [mass]
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) ih
    intro v _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (P.mass_nn z t v) (P.row t v)

theorem prob_le (x : ℕ → V) (t : ℕ) : P.prob x t ≤ P.mass (x 0) t (x t) := by
  induction t with
  | zero => simp [mass, prob]
  | succ t ih =>
    rw [mass]
    unfold prob at *
    rw [prod_range_succ]
    refine (mul_le_mul_of_nonneg_right ih (P.nn _ _ _)).trans ?_
    exact single_le_sum (f := fun u => P.mass (x 0) t u * P.step t u (x (t + 1)))
      (fun v _ => mul_nonneg (P.mass_nn _ _ _) (P.nn _ _ _)) (mem_univ _)

def pool (z : V) (K : ℝ) (t : ℕ) : Finset V :=
  univ.filter (fun v => 1 ≤ K * P.mass z t v)

theorem short_mem {x : ℕ → V} {t : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hx : 1 < K * P.prob x t) : x t ∈ P.pool (x 0) K t := by
  exact mem_filter.mpr ⟨mem_univ _,
    hx.le.trans (mul_le_mul_of_nonneg_left (P.prob_le _ _) hK)⟩

theorem pool_card (z : V) {K : ℝ} (hK : 0 ≤ K) (t : ℕ) : ((P.pool z K t).card : ℝ) ≤ K := by
  calc
    _ = ∑ _v ∈ P.pool z K t, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ P.pool z K t, K * P.mass z t v :=
      sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ v, K * P.mass z t v := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun v _ _ => mul_nonneg hK (P.mass_nn z t v))
    _ ≤ K := by rw [← mul_sum]; exact mul_le_of_le_one_right hK (P.mass_le z t)

end Kernel

variable [DecidableEq A]

/-- The palette of labels possible between any two endpoints, formed before
    the current observation. -/
def candidates (S : Finset V) (labels : V → V → Finset A) :=
  (S ×ˢ S).biUnion fun p => labels p.1 p.2

omit [Fintype V] [DecidableEq V] in
theorem mem_candidates {S : Finset V} {labels : V → V → Finset A} {u v : V} {a : A}
    (hu : u ∈ S) (hv : v ∈ S) (ha : a ∈ labels u v) : a ∈ candidates S labels :=
  mem_biUnion.mpr ⟨(u,v), mem_product.mpr ⟨hu,hv⟩, ha⟩

theorem candidate_count (P : Kernel V) (z : V) (t : ℕ) {K : ℝ} (hK : 0 ≤ K)
    {labels : V → V → Finset A} {F : ℕ} (hF : ∀ v w, (labels v w).card ≤ F) :
    ((candidates (P.pool z K t) labels).card : ℝ) ≤ K^2 * F := by
  let S := P.pool z K t
  have hc : (candidates S labels).card ≤ S.card * S.card * F := by
    simpa [candidates] using card_biUnion_le_card_mul (S ×ˢ S)
      (fun p => labels p.1 p.2) F (fun p _ => hF _ _)
  have hc' : ((candidates S labels).card : ℝ) ≤ (S.card : ℝ) * S.card * F := by
    exact_mod_cast hc
  rw [sq]
  exact hc'.trans (mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (by positivity) (P.pool_card z hK t)) (by positivity))

end FourierInference.TwoQuery
