module

public import FourierInference.TuplePool

/-!
# The kernel of two tuple densities

Different positions of a tuple use independent pools. Two tuples need not
have distinct entries. Their mixed density moment factors over the pools.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

variable {I E : Type*} [Fintype I] [Fintype E] {h : ℕ}

theorem independent_product [DecidableEq E] (f : E → I → ℝ) :
    (𝔼 w : E → I, ∏ i, f i (w i)) = ∏ i, 𝔼 j, f i j := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow, prod_div_distrib,
    prod_const, card_univ, Fintype.prod_sum f]

/-- One pool per entry. The actual pool size is s+1. -/
abbrev Pools (I : Type*) (h s : ℕ) := Fin h → Fin (s+1) → I

variable [DecidableEq I] [Nonempty I] {s : ℕ}

def weight (a : Fin h → I) (W : Pools I h s) : ℝ := ∏ j, density (a j) (W j)

theorem weight_mean (s : ℕ) (a : Fin h → I) :
    (𝔼 W : Pools I h s, weight a W) = 1 := by
  rw [show (𝔼 W : Pools I h s, weight a W) = ∏ i, 𝔼 w : Fin (s+1) → I,
    density (a i) w from independent_product (fun i w => density (a i) w)]
  simp [density_mean]

def kernel (s : ℕ) (a b : I) := 1 + (atom b a - 1) / (s+1 : ℝ)

theorem weight_pair (s : ℕ) (a b : Fin h → I) :
    (𝔼 W : Pools I h s, weight a W * weight b W) =
      ∏ i, kernel s (a i) (b i) := by
  simp only [weight, ← prod_mul_distrib]
  rw [independent_product (I := Fin (s+1) → I) (fun i w => density (a i) w * density (b i) w)]
  simp only [density_moment, kernel]

def cov (s : ℕ) (a b : Fin h → I) :=
  (𝔼 W : Pools I h s, (weight a W - 1) * (weight b W - 1))

theorem cov_eq (s : ℕ) (a b : Fin h → I) :
    cov s a b = (∏ i, kernel s (a i) (b i)) - 1 := by
  simp only [cov, sub_mul, mul_sub, mul_one, one_mul, expect_sub_distrib,
    weight_pair, weight_mean, Fintype.expect_const]
  ring

omit [Nonempty I] in
theorem cov_symm (s : ℕ) (a b : Fin h → I) : cov s a b = cov s b a := by
  unfold cov
  exact avg_ext fun _ => mul_comm _ _

omit [Nonempty I] in
theorem kernel_abs (s : ℕ) (a b : I) :
    |kernel s a b| ≤ 1 + (Fintype.card I : ℝ) / (s+1) := by
  have ha : 0 ≤ atom b a := by unfold atom; split <;> positivity
  have hb : atom b a ≤ Fintype.card I := by unfold atom; split <;> simp
  have hp : (0:ℝ) < s + 1 := by positivity
  unfold kernel
  rw [abs_le]
  constructor <;> field_simp <;> linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem product_error {A : Type*} (p : Finset A) (f : A → E → ℝ)
    {K b : ℝ} (hK : 1 ≤ K) (hb : 0 ≤ b) (hf : ∀ i e, |f i e| ≤ K)
    (he : ∀ i, (𝔼 e, |f i e - 1|) ≤ b) :
    (𝔼 e, |(∏ i ∈ p, f i e) - 1|) ≤ p.card * b * K ^ (p.card - 1) := by
  classical
  have hk : 0 ≤ K := by linarith
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel]
    simp only [prod_insert hi]
    have h₁ (e : E) : |f i e * (∏ j ∈ p, f j e) - 1| ≤
        K * |(∏ j ∈ p, f j e) - 1| + |f i e - 1| := by
      rw [show f i e * (∏ j ∈ p, f j e) - 1 =
        f i e * ((∏ j ∈ p, f j e) - 1) + (f i e - 1) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (hf i e) (abs_nonneg _)) _
    apply (avg_mono h₁).trans
    rw [expect_add_distrib, ← mul_expect]
    apply (add_le_add (mul_le_mul_of_nonneg_left ih hk) (he i)).trans
    have H := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := p.card) hK) hb
    cases hp : p.card with
    | zero => simp
    | succ k =>
      rw [hp] at H
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, pow_succ] at *
      linarith only [H]

end FourierInference.Tuple
