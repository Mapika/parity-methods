module

public import FourierInference.ResidualCubic

/-!
# Uniform error at every recursion depth

The parameters are pointwise. Error and abort probabilities may vary with
both the target and the clean word.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Residual

variable {I E : Type*} [Fintype E]

/-- At one clean word, bad is the unconditional probability of a wrong
surviving answer. Stop and discard record the probabilities of aborting
on this clean word and on a uniform input, respectively. -/
structure System (I E : Type*) where
  row : I → Row I E
  lower : I → ℝ
  bad : I → ℝ
  stop : I → ℝ
  discard : I → ℝ

namespace System

variable (S : System I E) (z : I → ℝ) (a : ℝ)

def mean (i : I) := S.lower i + (S.row i).form z z z

structure Valid : Prop where
  radius : 0 ≤ a
  half : a ≤ 1 / 2
  sign : ∀ i, |z i| = 1
  identity : ∀ i, S.mean z i = (1 - S.stop i - 2 * S.bad i) * z i
  bad_nn : ∀ i, 0 ≤ S.bad i
  bad_le : ∀ i, S.bad i ≤ a * (1 - a)
  stop_nn : ∀ i, 0 ≤ S.stop i
  stop_le : ∀ i, S.stop i ≤ S.discard i * a ^ 3
  budget : ∀ i, (S.row i).mass ≤ 1 - S.discard i

def step (v : I → ℝ) (i : I) :=
  (S.mean z i - (S.row i).form (z - v) (z - v) (z - v)) / scale a

def iterate : ℕ → I → ℝ
  | 0 => z
  | j + 1 => S.step z a (iterate j)

theorem clean_error (h : S.Valid z a) (i : I) :
    |scale a * z i - S.mean z i| ≤ a * (1 - a) + S.stop i := by
  rw [h.identity, ← sub_mul, abs_mul, h.sign, mul_one]
  unfold scale
  rw [abs_le]
  constructor <;> linarith only [h.bad_nn i, h.bad_le i, h.stop_nn i]

theorem one_step (h : S.Valid z a) (v : I → ℝ) (hv : ∀ i, |(z - v) i| ≤ a) (i : I) :
    |(z - S.step z a v) i| ≤ a := by
  have ha := h.radius
  have hb := ((S.row i).diagonal (z - v) ha hv).trans
    (mul_le_mul_of_nonneg_right (h.budget i) (pow_nonneg ha 3))
  rw [Pi.sub_apply, step]
  have hp := scale_pos a
  rw [show z i - (S.mean z i - (S.row i).form (z - v) (z - v) (z - v)) / scale a =
    (scale a * z i - S.mean z i + (S.row i).form (z - v) (z - v) (z - v)) / scale a by
      field_simp
      ring, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ((add_le_add (S.clean_error z a h i) hb).trans ?_)
  unfold scale
  linarith only [h.stop_le i]

theorem error (h : S.Valid z a) (j : ℕ) (i : I) :
    |(z - S.iterate z a j) i| ≤ a := by
  induction j generalizing i with
  | zero => simpa [iterate] using h.radius
  | succ j ih => exact S.one_step z a h _ ih i

theorem output (h : S.Valid z a) (j : ℕ) (i : I) :
    |S.iterate z a j i| ≤ 1 + a := by
  have he := S.error z a h j i
  rw [Pi.sub_apply, abs_sub_comm] at he
  simpa [h.sign, add_comm] using (abs_add_le (S.iterate z a j i - z i) (z i)).trans
    (add_le_add he (le_of_eq (h.sign i)))

theorem expansion (v : I → ℝ) (i : I) :
    scale a * S.step z a v i =
      S.lower i + (S.row i).form v z z +
        (S.row i).form (z - v) v z + (S.row i).form (z - v) (z - v) v := by
  rw [step, mul_div_cancel₀ _ (scale_pos a).ne', mean, add_sub_assoc, Row.telescope]
  ring

/-- At success probability at least three quarters the abort cost can
be paid at exactly one eighth of the discarded mass. -/
theorem endpoint
    (hs : ∀ i, |z i| = 1)
    (hid : ∀ i, S.mean z i = (1 - S.stop i - 2 * S.bad i) * z i)
    (hb : ∀ i, 0 ≤ S.bad i ∧ S.bad i ≤ 1 / 4)
    (hw : ∀ i, 0 ≤ S.stop i ∧ S.stop i ≤ S.discard i / 8)
    (hm : ∀ i, (S.row i).mass ≤ 1 - S.discard i)
    (j : ℕ) (i : I) : |z i - S.iterate z (1 / 2) j i| ≤ 1 / 2 := by
  apply S.error z (1 / 2) _ j i
  exact ⟨by norm_num, by norm_num, hs, hid, fun r => (hb r).1,
    fun r => by linarith only [(hb r).2], fun r => (hw r).1,
    fun r => by linarith only [(hw r).2], hm⟩

end System
end FourierInference.Residual
