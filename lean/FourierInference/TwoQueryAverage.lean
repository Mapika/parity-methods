module

public import FourierInference.TwoQueryDescription
public import FourierInference.TwoQueryMarks
public import FourierInference.TwoQueryCost

/-!
# Walk description averaged over hidden words and starting addresses

The set of possible bit strings can depend on the conditioning value. An
unexpectedly long list of marked times is charged at the raw string rate.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

open Real

variable {X V A H I ι : Type*}

theorem Law.bits_bound {Ω : Type*} [Fintype Ω] (p : Law Ω)
    {m : ℕ} (b : Ω → ℕ → Bool) (sep : ∀ x y, (∀ t < m, b x t = b y t) → x = y) :
    p.bits ≤ m := by
  let f : Ω → (Fin m → Bool) := fun x i => b x i.val
  have hi : Function.Injective f := by
    intro x y he
    exact sep x y fun t ht => congrFun he ⟨t,ht⟩
  have card : Fintype.card Ω ≤ 2^m := by
    simpa [Fintype.card_pi_const] using Fintype.card_le_of_injective f hi
  let q := fun _ : Ω => (1 / (2:ℝ))^m
  have sum : ∑ x, q x ≤ 1 := by
    simp only [q, sum_const,card_univ,nsmul_eq_mul,one_div, inv_pow, ← div_eq_mul_inv]
    rw [div_le_one (by positivity)]
    exact_mod_cast card
  refine (p.entropy_test (q := q) (fun _ => by unfold q; positivity) sum).trans ?_
  have h : 0 < log 2 := log_pos (by norm_num)
  rw [div_le_iff₀ h]
  simp [Law.mean,q,log_pow,log_inv,← sum_mul,p.total]

namespace Walks

variable [Fintype X] [Fintype V] [DecidableEq V] [DecidableEq A] [Fintype I] [Nonempty I]
  {Ω : X → Type*} [∀ x, Fintype (Ω x)] (W : ∀ x, Walks (Ω x) V A I)
  (p : Law X) (q : ∀ x, Law (Ω x))

def totalCost (x : X) :=
  (q x).mean fun b => (W x).cost b (W x).m - (W x).cost b 0

theorem avg {E : Finset X} {r m : ℕ} {S J β : ℝ} (hS : 0 < S) (hJ : 0 ≤ J)
    (hs : ∀ x, (W x).S = S) (hm : ∀ x, (W x).m ≤ m)
    (width : ∀ x, log ((((W x).m+1)*((W x).m+1)*Fintype.card I*2^r : ℕ) : ℝ) / log 2 ≤ J)
    (usual : ∀ x, x ∉ E → (W x).regular r) (rare : p.mass E ≤ β) :
    p.mean (fun x => (q x).bits) ≤
      J * (1 + 4 * p.mean (totalCost W q) / S) + m * min 1 β := by
  classical
  have single (x) : (q x).bits ≤ J * (1 + 4 * totalCost W q x / S) +
      (if x ∈ E then (m:ℝ) else 0) := by
    by_cases h : x ∈ E
    · have hcost : 0 ≤ totalCost W q x := sum_nonneg fun b _ =>
        mul_nonneg ((q x).nn _) (sub_nonneg.mpr ((W x).mono b (Nat.zero_le _)))
      rw [ite_eq_left h]
      exact ((q x).bits_bound _ (W x).separate).trans
        ((Nat.cast_le.mpr (hm x)).trans (le_add_of_nonneg_left (by positivity)))
    · rw [ite_eq_right h, add_zero, ← hs x]
      exact (W x).description (usual x h) (q x) (width x)
  have he (x) : p.wt x * (J * (1 + 4 * totalCost W q x / S) +
        (if x ∈ E then (m:ℝ) else 0)) =
      J * (p.wt x + 4 * (p.wt x * totalCost W q x) / S) +
        (if x ∈ E then (m:ℝ) * p.wt x else 0) := by split <;> ring
  have mass : p.mass E ≤ min 1 β := le_min
    ((p.mass_le (subset_univ E)).trans_eq p.mass_univ) rare
  have h := sum_le_sum (s := (univ : Finset X)) fun x _ =>
    mul_le_mul_of_nonneg_left (single x) (p.nn x)
  simp only [he,sum_add_distrib,← sum_filter,← mul_sum,Law.sum_ratio,p.total] at h
  simp only [filter_mem_eq_inter,univ_inter] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)) _)

variable [Fintype H] [DecidableEq H] [Fintype ι]

theorem marks_bound {r m : ℕ} {S J s c : ℝ} (hS : 0 < S) (hJ : 0 ≤ J)
    (hs : ∀ x, (W x).S = S) (hm : ∀ x, (W x).m ≤ m)
    (width : ∀ x, log ((((W x).m+1)*((W x).m+1)*Fintype.card I*2^r : ℕ) : ℝ) / log 2 ≤ J)
    (family : ι → Trial X H A) (ht : ∀ i, (family i).Adapted p s c)
    (coverage : ∀ x b f, f < (W x).m → (W x).bit b f = true →
      ∃ i, ((W x).times f (W x).m ((W x).path b f)).card ≤ ((family i).marks x m).card)
    (hs' : 0 ≤ s) (hc : 0 ≤ c) :
    p.mean (fun x => (q x).bits) ≤ J * (1 + 4 * p.mean (totalCost W q) / S) +
      m * min 1 (Fintype.card ι * (m*c*s)^r) := by
  classical
  apply avg W p q hS hJ hs hm width _ (Trial.exceptional family ht hs' hc m r)
  intro x hx b f hf hmove
  obtain ⟨i,hi⟩ := coverage x b f hf hmove
  exact hi.trans (le_of_not_gt fun h => hx
    (mem_filter.mpr ⟨mem_univ _,i,h.le⟩))

end Walks
end FourierInference.TwoQuery
