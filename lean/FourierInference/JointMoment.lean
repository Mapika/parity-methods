module

public import FourierInference.TupleVariance

/-!
# Products under simultaneous atom bounds

The indicators may be dependent in all slots. A product prescription on
each subset of positions replaces a worst-case estimate on the whole tuple.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

variable {E J : Type*} [Fintype E] {L : ℝ}

/-- The mixed moment at prescribed labels, with each collision divided by
the label's sampling probability. The empty prescription causes no loss. -/
def Moments (X : J → E → ℝ) (L : ℝ) : Prop :=
  ∀ t : Finset J, (𝔼 e, ∏ i ∈ t, X i e) ≤ L ^ t.card

theorem Moments.add_one {X : J → E → ℝ} (h : Moments X L) :
    Moments (fun i e => 1 + X i e) (1+L) := by
  classical
  intro t
  rw [← prod_const (s := t)]
  simp only [prod_one_add, expect_sum_comm, prod_const]
  exact sum_le_sum fun u _ => h u

theorem Moments.divide {X : J → E → ℝ} (h : Moments X L) (s : ℝ) (hs : 0 ≤ s) :
    Moments (fun i e => X i e / s) (L / s) := by
  intro t
  simp only [prod_div_distrib, prod_const, ← expect_div, div_pow]
  exact div_le_div_of_nonneg_right (h t) (pow_nonneg hs t.card)

theorem product_deviation (f g : J → ℝ) (h : ∀ i, |f i - 1| ≤ g i) (t : Finset J) :
    |(∏ i ∈ t, f i) - 1| ≤ (∏ i ∈ t, (1+g i)) - 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have hn : 0 ≤ g i := (abs_nonneg _).trans (h i)
    have hf : |f i| ≤ 1 + g i := by
      have hh := abs_le.mp (h i)
      rw [abs_le]
      constructor <;> linarith
    rw [show f i * (∏ j ∈ t, f j) - 1 =
        f i * ((∏ j ∈ t, f j) - 1) + (f i - 1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have m := mul_le_mul hf ih (abs_nonneg _) (by linarith)
    linarith only [m, h i]

variable [Nonempty E]

theorem Moments.control {X Y : J → E → ℝ} (h : Moments X L)
    (hy : ∀ i e, |Y i e - 1| ≤ X i e) (t : Finset J) :
    (𝔼 e, |(∏ i ∈ t, Y i e) - 1|) ≤ (1+L)^t.card - 1 := by
  apply (avg_mono (fun e => product_deviation (fun i => Y i e) (fun i => X i e)
    (fun i => hy i e) t)).trans
  rw [expect_sub_distrib, Fintype.expect_const]
  exact sub_le_sub (h.add_one t) le_rfl
end FourierInference.Joint
