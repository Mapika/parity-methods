module

public import FourierInference.ResidualIteration

/-!
# A two-group obstruction to direct substitution

The pointwise bound on the cubic error is attained at every finite step.
One group gives the negative sign after three uncorrected steps.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Residual

namespace Example

def gap : ℕ → ℝ
  | 0 => 0
  | j + 1 => (1 / 4 + gap j ^ 3) / (3 / 4)

theorem gap_range (j : ℕ) : 0 ≤ gap j ∧ gap j < 1 / 2 := by
  induction j with
  | zero => norm_num [gap]
  | succ j ih =>
    rw [gap]
    have h := ih.1
    have hc := pow_lt_pow_left₀ ih.2 h (show (3 : ℕ) ≠ 0 by decide)
    exact ⟨by positivity, by linarith only [hc]⟩

theorem gap_strict (j : ℕ) : gap j < gap (j + 1) := by
  rw [gap]
  have h := (gap_range j).1
  have he := (gap_range j).2
  have hp := mul_pos (sq_pos_of_pos (sub_pos.mpr he)) (show 0 < gap j + 1 by linarith)
  linarith only [hp]

def direct : ℕ → ℝ
  | 0 => 1
  | j + 1 => 3 / 4 * direct j - 1 / 4

theorem direct_formula (j : ℕ) : direct j = 2 * (3 / 4 : ℝ) ^ j - 1 := by
  induction j with
  | zero => norm_num [direct]
  | succ j ih => rw [direct, ih, pow_succ]; ring

theorem wrong_sign {j : ℕ} (hj : 3 ≤ j) : direct j < 0 := by
  rw [direct_formula]
  have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    (show (3 : ℝ) / 4 ≤ 1 by norm_num) hj
  linarith only [h]

/-- Predictions divided by the common sign in two groups of three. -/
def corrected : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | j + 1 =>
    let z := corrected j
    let x := 1 - z.1
    let y := 1 - z.2
    ((1 / 2 - (3 / 4 * x ^ 3 - 1 / 4 * y ^ 3)) / (3 / 4),
      (1 - y ^ 3) / (3 / 4))

theorem sharp (j : ℕ) : corrected j = (1 - gap j, 1 + gap j) := by
  induction j with
  | zero => norm_num [corrected, gap]
  | succ j ih =>
    simp only [corrected, ih, gap]
    ext <;> ring

theorem agreement (j : ℕ) : 1 / 2 < (corrected j).1 ∧ 1 ≤ (corrected j).2 := by
  rw [sharp]
  exact ⟨by linarith only [(gap_range j).2],
    le_add_of_nonneg_right (gap_range j).1⟩

end Example
end FourierInference.Residual
