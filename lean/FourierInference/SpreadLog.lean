module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.NormNum

/-!
# The potential for line packings

A bound on the increase in squared logarithm when new lines meet a hyperplane.
The arguments use natural logarithms throughout.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open Real

/-- The inequality in exponential coordinates, without division by a logarithm. -/
def Budget (q : ℝ) (s : ℕ) (u : ℝ) : Prop :=
  (log u)^2 ≤ 4 * (s : ℝ) * (log q)^2

theorem log_four : 1 ≤ log 4 := by
  have H := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  norm_num at H ⊢
  linarith

theorem log_sq_mono {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) :
    (log u)^2 ≤ (log v)^2 :=
  pow_le_pow_left₀ (log_nonneg hu) (log_le_log (by linarith) hv) 2

theorem Budget.mono {q u v : ℝ} {a b : ℕ} (h : Budget q a v)
    (hu : 1 ≤ u) (huv : u ≤ v) (hab : a ≤ b) : Budget q b u := by
  unfold Budget at *
  apply (log_sq_mono hu huv).trans
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (by norm_num)) (sq_nonneg _))

/-- The derivative of the logarithm squared is decreasing on [4,∞). -/
theorem logSlope {u v : ℝ} (hu : 4 ≤ u) (hv : u ≤ v) :
    log v / v ≤ log u / u := by
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  have H := log_le_sub_one_of_pos (div_pos v0 u0)
  rw [log_div v0.ne' u0.ne', le_sub_iff_add_le] at H
  have L := log_four.trans (log_le_log (by norm_num) hu)
  rw [div_le_div_iff₀ v0 u0]
  have HH := (le_div_iff₀ u0).mp H
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr L)]

theorem logGain {a b c : ℝ} (ha : 4 ≤ a) (hb : a ≤ b) (hc : 0 ≤ c) :
    (log (b+c))^2 - (log b)^2 ≤ (log (a+c))^2 - (log a)^2 := by
  let f (z : ℝ) := (log (z+c))^2 - (log z)^2
  let g (z : ℝ) := 2 * (log (z+c) / (z+c) - log z / z)
  have D (z : ℝ) (hz : z ∈ Set.Ici 4) : HasDerivAt f (g z) z := by
    change 4 ≤ z at hz
    have H := ((((hasDerivAt_id' z).add_const c).log (by dsimp; linarith)).pow 2).sub
      ((Real.hasDerivAt_log (x := z) (by linarith)).pow 2)
    convert H using 1
    dsimp [g]
    ring
  have C : AntitoneOn f (Set.Ici 4) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) _ (f' := g)
    · exact fun z hz => (D z (interior_subset hz)).hasDerivWithinAt
    · exact fun z hz => mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr (logSlope (interior_subset hz) (le_add_of_nonneg_right hc)))
    · exact fun z hz => (D z hz).continuousAt.continuousWithinAt
  exact C ha (ha.trans hb) hb

/-- The cut with all directions spanning the hyperplane. -/
theorem fullStep {q u v : ℝ} {s r : ℕ} (hq : 2 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hr : 1 ≤ r) (cap : v ≤ q^(r+1)) (av : v ≤ q^2 * u)
    (hs : Budget q s u) : Budget q (s+r) v := by
  have q0 : 0 < q := by linarith
  have L := log_nonneg (show 1 ≤ q by linarith)
  have rr : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have U := log_nonneg hu
  have V := log_nonneg hv
  have A := log_le_log (by linarith : 0 < v) cap
  rw [log_pow] at A
  push_cast at A
  have B := log_le_log (by linarith : 0 < v) av
  rw [log_mul (by positivity) (by linarith), log_pow] at B
  norm_num at B
  unfold Budget at *
  push_cast
  by_cases H : log v ≤ 2 * log q
  · nlinarith [pow_le_pow_left₀ V H 2, mul_le_mul_of_nonneg_right rr (sq_nonneg (log q)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sq_nonneg (log q))]
  · have J := pow_le_pow_left₀ (by linarith : 0 ≤ log v - 2*log q)
      (by linarith : log v - 2*log q ≤ log u) 2
    nlinarith [mul_le_mul_of_nonneg_right A L]

/-- Compare the two constraints against a cut chosen at u = a. On one side
the new value grows by a fixed factor, on the other by a fixed amount. -/
theorem gainAt {q u v a b : ℝ} {s r : ℕ} (_hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : 4 ≤ a) (hb : a ≤ b) (hadd : v - u ≤ b - a)
    (left : u ≤ a → (log v)^2 - (log u)^2 ≤ (log b)^2 - (log a)^2)
    (gain : (log b)^2 - (log a)^2 ≤ 4 * (r:ℝ) * (log q)^2)
    (hs : Budget q s u) : Budget q (s+r) v := by
  have B : (log v)^2 - (log u)^2 ≤ (log b)^2 - (log a)^2 := by
    rcases le_total u a with h | h
    · exact left h
    have H := logGain ha h (sub_nonneg.mpr hb)
    rw [add_sub_cancel] at H
    linarith [log_sq_mono hv (by linarith : v ≤ u + (b-a))]
  unfold Budget at *
  push_cast
  linarith

theorem gainFixed {q u v a b : ℝ} {s r : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : 4 ≤ a) (hb : a ≤ b) (hadd : v - u ≤ b - a)
    (gain : (log b)^2 - (log a)^2 ≤ 4 * (r:ℝ) * (log q)^2)
    (edge : Budget q (s+r) b) (hs : Budget q s u) : Budget q (s+r) v := by
  rcases le_or_gt u a with h | h
  · exact edge.mono hv (by linarith) le_rfl
  · exact gainAt hu hv ha hb hadd (fun e => (h.not_ge e).elim) gain hs

theorem gainScale {q u v a b : ℝ} {s r : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hadd : v - u ≤ a*b - a) (hmul : v ≤ u*b)
    (gain : (log (a*b))^2 - (log a)^2 ≤ 4 * (r:ℝ) * (log q)^2)
    (hs : Budget q s u) : Budget q (s+r) v := by
  refine gainAt hu hv ha (le_mul_of_one_le_right (by linarith) hb) hadd ?_ gain hs
  intro h
  have H := log_sq_mono hv hmul
  rw [log_mul (by linarith) (by linarith)] at H ⊢
  nlinarith [mul_le_mul_of_nonneg_right (log_le_log (by linarith) h) (log_nonneg hb)]

/-- Certify comparisons of logarithms using integer powers. -/
theorem logCompare (i j : ℕ) {a b : ℝ} (ha : 0 < a) (h : a^i ≤ b^j) :
    (i:ℝ) * log a ≤ (j:ℝ) * log b := by
  simpa only [log_pow] using log_le_log (pow_pos ha i) h

theorem logCap {q v a : ℝ} {s : ℕ} (hv : 1 ≤ v)
    (h : log v ≤ a * log q) (ha : a^2 ≤ 4 * (s:ℝ)) : Budget q s v := by
  unfold Budget
  apply (pow_le_pow_left₀ (log_nonneg hv) h 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)

/-- Finite comparisons by lower and upper rational endpoints. -/
theorem gainBox {q u v a b : ℝ} {s r : ℕ} (l m : ℝ) (hq : 2 ≤ q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (ha : 4 ≤ a) (hb : a ≤ b) (hadd : v - u ≤ b - a)
    (hl : 0 ≤ l) (al : l * log q ≤ log a) (bm : log b ≤ m * log q)
    (gap : m^2 - l^2 ≤ 4 * (r:ℝ)) (m0 : m^2 ≤ 4 * ((s:ℝ)+r))
    (hs : Budget q s u) : Budget q (s+r) v := by
  have B : 1 ≤ b := by linarith
  refine gainFixed hu hv ha hb hadd ?_ (logCap B bm (by push_cast; exact m0)) hs
  have h₁ := pow_le_pow_left₀ (log_nonneg B) bm 2
  have h₂ := pow_le_pow_left₀ (mul_nonneg hl (log_nonneg (by linarith : 1 ≤ q))) al 2
  rw [mul_pow] at h₁ h₂
  linarith [mul_le_mul_of_nonneg_right gap (sq_nonneg (log q))]

end FourierInference.Spread
