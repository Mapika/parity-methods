module

public import FourierInference.TupleVariance

/-!
# Products with one omitted factor

An upper bound on the probability of a single failure among independent
trials. The trials may have different probabilities, including zero and one.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

variable {J : Type*} [DecidableEq J] {I : Type*} {r : ℕ}

theorem one_failure (p : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (t : Finset J) :
    (∑ i ∈ t, (1 - p i) * ∏ j ∈ t.erase i, p j) ≤ 1 - ∏ j ∈ t, p j := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi, prod_insert hi, erase_insert hi]
    have he : (∑ k ∈ t, (1-p k) * ∏ j ∈ (insert i t).erase k, p j) =
        p i * ∑ k ∈ t, (1-p k) * ∏ j ∈ t.erase k, p j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hne : i ≠ k := fun h => hi (h.symm ▸ hk)
      rw [erase_insert_of_ne hne, prod_insert (fun h => hi (mem_of_mem_erase h))]
      ring
    rw [he]
    have ht : ∏ j ∈ t, p j ≤ 1 := by
      clear ih he hi
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ht =>
        rw [prod_insert ha]
        exact (mul_le_of_le_one_left (prod_nonneg fun k _ => hp k) (hp' a)).trans ht
    linarith only [mul_le_mul_of_nonneg_left ih (hp i),
      mul_nonneg (sub_nonneg.mpr (hp' i)) (sub_nonneg.mpr ht)]

/-- An average over all choices of the slot to be replaced. -/
def derivative (u v : I → ℝ) (a : Fin r → I) : ℝ :=
  𝔼 k, v (a k) * ∏ j ∈ univ.erase k, u (a j)

def product (u : I → ℝ) (a : Fin r → I) := ∏ j, u (a j)

theorem product_bound {u : I → ℝ} (hu : ∀ i, |u i| ≤ 1) (a : Fin r → I) :
    |product u a| ≤ 1 := by
  simp only [product, abs_prod]
  suffices ∀ t : Finset (Fin r), (∏ j ∈ t, |u (a j)|) ≤ 1 from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi]
    exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (hu _)).trans ih

theorem derivative_self [NeZero r] (u : I → ℝ) (a : Fin r → I) :
    derivative u u a = product u a := by
  have H (k : Fin r) : u (a k) * ∏ j ∈ univ.erase k, u (a j) = product u a := by
    rw [mul_comm, prod_erase_mul _ (fun j => u (a j)) (mem_univ k)]
    rfl
  simp only [derivative, H, Fintype.expect_const]

theorem derivative_sub (u v w : I → ℝ) (a : Fin r → I) :
    derivative u (v-w) a = derivative u v a - derivative u w a := by
  simp only [derivative, Pi.sub_apply, sub_mul, expect_sub_distrib]
theorem derivative_bound [NeZero r] {u v : I → ℝ} (hu : ∀ i, |u i| ≤ 1)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hv : ∀ i, |v i| ≤ A * (1 - |u i|) + c) (a : Fin r → I) :
    (r : ℝ) * |derivative u v a| ≤ A * (1 - |product u a|) + r * c := by
  let p (k : Fin r) := |u (a k)|
  have hp (k) : 0 ≤ p k := abs_nonneg _
  have hp' (k) : p k ≤ 1 := hu _
  have H (t : Finset (Fin r)) : ∏ j ∈ t, p j ≤ 1 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi]
      exact (mul_le_of_le_one_left (prod_nonneg fun j _ => hp j) (hp' i)).trans ih
  have he (k : Fin r) : |v (a k) * ∏ j ∈ univ.erase k, u (a j)| ≤
      A * ((1-p k) * ∏ j ∈ univ.erase k, p j) + c := by
    rw [abs_mul, abs_prod]
    apply (mul_le_mul_of_nonneg_right (hv (a k)) (prod_nonneg (fun _ _ => abs_nonneg _))).trans
    change (A * (1 - p k) + c) * (∏ j ∈ univ.erase k, p j) ≤ _
    rw [add_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_of_le_one_right hc (H _))
  have hs := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (fun i _ => he i))
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  simp only [derivative, Fintype.expect_eq_sum_div_card, Fintype.card_fin, abs_div,
    abs_of_pos hr, product, abs_prod]
  rw [mul_div_cancel₀ _ hr.ne']
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left (one_failure p hp hp' univ) hA) le_rfl)

end FourierInference.Joint
