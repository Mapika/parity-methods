module

public import FourierInference.JointPowers

/-!
# The mass of tails with all extensions too heavy

A finite form of the counting step. V labels an initial tuple of slots
and the other m address values form an element of Fin m → A.
The table contains the combined mass over all heads.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

namespace Extension

variable {V A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

def marg (p : (Fin m → A) → ℝ) (i : Fin m) (a : A) :=
  ∑ y, if y i = a then p y else 0

theorem marg_total (p : (Fin m → A) → ℝ) (i : Fin m) :
    ∑ a, marg p i a = ∑ y, p y := by
  unfold marg
  rw [sum_comm]
  simp

/-- Only tails on which every next-slot marginal exceeds L are charged. -/
def discard (L : ℝ) (p : (Fin m → A) → ℝ) :=
  ∑ y, if ∀ i, L < marg p i (y i) then p y else 0

theorem per_prefix {p : (Fin m → A) → ℝ} {M L : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hp : ∀ y, 0 ≤ p y) (hc : ∀ y, p y ≤ M) :
    discard L p ≤ M * ((∑ y, p y) / L)^m := by
  let f (i : Fin m) (a : A) := marg p i a / L
  have hn (i a) : 0 ≤ f i a := by
    refine div_nonneg (sum_nonneg fun y _ => ?_) hL.le
    split
    · exact hp _
    · exact le_rfl
  have hi (y : Fin m → A) :
      (if ∀ i, L < marg p i (y i) then p y else 0) ≤ M * ∏ i, f i (y i) := by
    split
    next h =>
      have H (s : Finset (Fin m)) : 1 ≤ ∏ i ∈ s, f i (y i) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i t hi ih =>
          rw [prod_insert hi]
          exact one_le_mul_of_one_le_of_one_le ((one_le_div hL).mpr (h i).le) ih
      exact (hc y).trans (le_mul_of_one_le_right hM (H univ))
    next => exact mul_nonneg hM (prod_nonneg fun i _ => hn i _)
  apply (sum_le_sum (s := univ) (fun y _ => hi y)).trans
  rw [← mul_sum, ← Fintype.prod_sum f]
  simp only [f, div_eq_mul_inv, ← sum_mul, marg_total, prod_const, card_univ, Fintype.card_fin, le_refl]

variable [Fintype V]

theorem total_discard {p : V → (Fin m → A) → ℝ} {M L D : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hM : 0 ≤ M)
    (hp : ∀ v y, 0 ≤ p v y) (hc : ∀ v y, p v y ≤ M)
    (hd : ∀ v, ∑ y, p v y ≤ D) :
    (∑ v, discard L (p v)) ≤ M / L^m * D^(m-1) * ∑ v, ∑ y, p v y := by
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  apply (per_prefix hL hM (hp v) (hc v)).trans
  have hn : 0 ≤ ∑ y, p v y := sum_nonneg fun y _ => hp v y
  have he : (∑ y, p v y)^m = (∑ y, p v y)^(m-1) * ∑ y, p v y := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [div_pow, he]
  calc
    _ = M / L^m * (∑ y, p v y)^(m-1) * ∑ y, p v y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (hd v) _) (by positivity)) hn

end Extension
end FourierInference.Joint
