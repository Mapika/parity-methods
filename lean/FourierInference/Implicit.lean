module

public import FourierInference.Angles
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quantitative refresh probabilities without a Walsh table

The implicit rule removes the cubic tuples (j,k,k), replacing their signed
contribution by reducing the linear proposal. This file checks the analytic
margin, the finite proposal test, thinning, and the urn recursion.
-/

open Real Finset

@[expose] public section

noncomputable section
namespace FourierInference.Implicit

theorem corrected_monotone {c : ℝ} (hc : c ≤ 2) :
    MonotoneOn (fun x : ℝ => tan x - c*x^3/3) (Set.Icc 0 (π/4)) := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (π/4)) :
      HasDerivAt (fun t => tan t - c*t^3/3) (1 + tan x ^ 2 - c*x^2) x := by
    have hn := (cos_budget_pos hx.1 hx.2).ne'
    convert (hasDerivAt_tan hn).sub
      ((((hasDerivAt_id' x).fun_pow 3).const_mul c).div_const 3) using 1
    rw [one_div, ← inv_one_add_tan_sq hn, inv_inv]
    norm_num
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π/4))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have he := interior_subset hx
  rw [(hd x he).deriv]
  have hu : x ≤ tan x := le_tan he.1 ((mem_tan_interval he.1 he.2).2)
  have hv := tan_budget_le_one he.1 he.2
  nlinarith [he.1, mul_le_mul_of_nonneg_right hc (sq_nonneg x)]

/-- Upper bounds for both the mass offered and the non-refresh mass. -/
theorem corrected_bound {T Q d c : ℝ} (ht : 0 ≤ T) (ht' : T ≤ π/4) (hd : 1 ≤ d)
    (hq : T^2 ≤ d*Q) (hc : 0 ≤ c) (hc' : c ≤ 2) :
    tan T - c*T*Q/3 ≤ 1 - c*π^3/(192*d) := by
  have hdp : 0 < d := by linarith
  have h := corrected_monotone (show c/d ≤ 2 by rw [div_le_iff₀ hdp]; linarith)
    (show T ∈ Set.Icc (0 : ℝ) (π/4) from ⟨ht, ht'⟩)
    (show π/4 ∈ Set.Icc (0 : ℝ) (π/4) from ⟨ht.trans ht', le_rfl⟩) ht'
  dsimp only at h
  rw [tan_pi_div_four] at h
  refine le_trans (sub_le_sub_left ?_ _) (h.trans_eq (by ring))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hc ht)]

theorem square_mass {J : Type*} (B : Finset J) (v : J → ℝ) :
    (∑ j ∈ B, v j)^2 ≤ (B.card : ℝ) * ∑ j ∈ B, (v j)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => 1) v

/-- U is the finite rational proposal mass including a geometric tail.
The certified gap also credits the cubic refreshes. -/
theorem proposal {T Q d U : ℝ} (ht : 0 ≤ T) (ht' : T ≤ π/4) (hd : 1 ≤ d)
    (hq : T^2 ≤ d*Q) (hu : U ≤ tan T - T*Q/3 + 1/(64*d)) :
    U ≤ 1 ∧ 1/(4*d) ≤ 1 - U + T*Q/3 := by
  have hπ := sin_lt (by positivity : 0 < π / 6)
  rw [sin_pi_div_six] at hπ
  have hp : 3^3 ≤ π^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hdp : 0 < d := by linarith
  have h₁ := corrected_bound ht ht' hd hq (show (0:ℝ) ≤ 1 by norm_num) (by norm_num)
  have h₂ := corrected_bound ht ht' hd hq (show (0:ℝ) ≤ 2 by norm_num) le_rfl
  constructor
  · have hh : 1 / (64*d) ≤ 1*π^3/(192*d) := by field_simp; linarith
    linarith
  · have hh : 1/(4*d) + 1/(64*d) ≤ 2*π^3/(192*d) := by field_simp; linarith
    linarith

/-- No factorial arithmetic is needed in the proposal. This holds for
any sequence satisfying the coefficient recurrence of the tangent. -/
theorem geometric_envelope {a : ℕ → ℝ} (h₀ : a 0 = 1)
    (hs : ∀ k : ℕ, (2 * (k+1 : ℝ) + 1) * a (k+1) =
      ∑ i ∈ range (k+1), a i * a (k-i)) (k : ℕ) :
    0 ≤ a k ∧ a k ≤ (1/2 : ℝ)^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [h₀]
    | succ k =>
      have hp : 0 < 2 * (k+1 : ℝ) + 1 := by positivity
      have hh (i : ℕ) (hi : i ∈ range (k+1)) :
          0 ≤ a i * a (k-i) ∧ a i * a (k-i) ≤ (1/2 : ℝ)^k := by
        have hx := mem_range.mp hi
        have h₁ := ih i hx
        have h₂ := ih (k-i) (by omega)
        exact ⟨mul_nonneg h₁.1 h₂.1, (mul_le_mul h₁.2 h₂.2 h₂.1 (by positivity)).trans_eq
          (by rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ k)])⟩
      constructor
      · apply nonneg_of_mul_nonneg_right _ hp
        rw [hs]
        exact sum_nonneg fun i hi => (hh i hi).1
      rw [← mul_le_mul_iff_right₀ hp, hs]
      refine (sum_le_sum (fun i hi => (hh i hi).2)).trans ?_
      rw [sum_const, nsmul_eq_mul, card_range, pow_succ]
      push_cast
      nlinarith [show 0 ≤ (1/2 : ℝ)^k by positivity]

/-- The dropped cubic mass cancels the modification of the linear term. -/
theorem cancel_cubic (h Q t : ℝ) :
    t*h*(1-t^2*Q/3) - t^3*(h^3-h*Q)/3 = t*h - (t*h)^3/3 := by ring

/-- Linear thinning via the number of successes in three t-coins. -/
theorem thin_linear {Q : ℝ} (hq : Q ≤ 1) (t : ℝ) :
    0 ≤ 1/(3-Q) ∧ 1/(3-Q) ≤ 2/(3-Q) ∧ 2/(3-Q) ≤ 1 ∧
    (1-Q/3) * (3*t*(1-t)^2*(1/(3-Q)) + 3*t^2*(1-t)*(2/(3-Q)) + t^3) =
      t*(1-t^2*Q/3) := by
  have hd : 0 < 3-Q := by linarith
  refine ⟨by positivity, div_le_div_of_nonneg_right (by norm_num) hd.le, ?_, ?_⟩
  · rw [div_le_one hd]; linarith
  field_simp
  ring

/-- Probability of one ordered colour transcript with a red and b white draws. -/
def urnMass (a b : ℕ) : ℝ :=
  (a.factorial : ℝ) * b.factorial / (a+b+1).factorial

theorem urn_start : urnMass 0 0 = 1 := by simp [urnMass]

theorem urn_red (a b : ℕ) :
    urnMass a b * ((a+1 : ℝ)/(a+b+2)) = urnMass (a+1) b := by
  unfold urnMass
  rw [show a+1+b+1 = (a+b+1)+1 by omega, Nat.factorial_succ (a+b+1), Nat.factorial_succ a]
  push_cast
  rw [div_mul_div_comm, show (a : ℝ)+b+1+1 = a+b+2 by ring]
  ring

theorem urn_white (a b : ℕ) :
    urnMass a b * ((b+1 : ℝ)/(a+b+2)) = urnMass a (b+1) := by
  have he (m n : ℕ) : urnMass m n = urnMass n m := by
    unfold urnMass
    rw [add_comm m, mul_comm]
  rw [he a b, he a (b+1), add_comm (a : ℝ) b, urn_red]

end FourierInference.Implicit
