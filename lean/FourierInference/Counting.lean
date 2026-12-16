module

public import FourierInference.Moments
public import FourierInference.Reduction
public import FourierInference.Poisson

/-!
# Unbiased counting for every trimmed input

The mean is evaluated by iterating the expectation of the same log draw
on fresh independent coordinates. The final countable mixture is over the
Poisson length. The input need not already be reduced.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference.LogDraw

variable {J : Type*} {B : Finset J} (X : LogDraw B) (r : ℝ)

/-- Iterated expectation of a test function after k independent factors.
The variable u is the product accumulated so far, initially the free scalar. -/
def steps (g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, u => g u
  | k+1, u => X.expect (fun w => steps g k (u * (1 + w / r)))

/-- The expected test value of a Poisson product, with convergence included. -/
def ProductSum (F : ℂ) (g : ℂ → ℂ) (v : ℂ) :=
  HasSum (fun k => (poissonWeight r k : ℂ) * X.steps r g k F) v

variable {X r} {μ : ℂ}

theorem HasMean.steps_one (hm : X.HasMean μ) (k : ℕ) (u : ℂ) :
    X.steps r (fun _ => 1) k u = 1 := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [steps]
    simp_rw [ih]
    have he : testFun 1 0 0 0 = fun _ => 1 := by funext w; simp [testFun, statistic]
    simpa [he, statistic] using hm.expect_moments 1 0 0 0

theorem HasMean.steps_id (hm : X.HasMean μ) (k : ℕ) (u : ℂ) :
    X.steps r id k u = u * (1 + μ / r) ^ k := by
  induction k generalizing u with
  | zero => simp [steps]
  | succ k ih =>
    rw [steps]
    simp_rw [ih]
    let p := (1 + μ / r) ^ k
    have he : (fun w : ℂ => u * (1 + w / r) * p) =
        testFun (u * p) (u * p / r) 0 0 := by
      funext w
      simp only [testFun, statistic]
      ring
    rw [he, hm.expect_moments, statistic, pow_succ]
    unfold p
    ring

theorem HasMean.steps_sq (hm : X.HasMean μ) (hr : 0 < r) (k : ℕ) (u : ℂ) :
    X.steps r (fun z => ↑(‖z‖ ^ 2)) k u =
      ((‖u‖^2 * (1 + 2 * μ.re / r + X.varianceInput / r^2)^k : ℝ) : ℂ) := by
  induction k generalizing u with
  | zero => simp [steps]
  | succ k ih =>
    rw [steps]
    simp_rw [ih]
    let p := (1 + 2 * μ.re / r + X.varianceInput / r^2)^k
    let a := ‖u‖^2 * p
    have he : (fun w : ℂ => ((‖u * (1 + w / r)‖^2 * p : ℝ) : ℂ)) =
        testFun a 0 (↑(2*a/r)) (↑(a/r^2)) := by
      funext w
      rw [norm_mul, mul_pow, factor_norm_sq hr, testFun, statistic]
      unfold a
      push_cast
      ring
    rw [he, hm.expect_moments, statistic, pow_succ]
    unfold a p
    push_cast
    ring

theorem HasMean.product_normalized (hm : X.HasMean μ) (F : ℂ) (r : ℝ) :
    X.ProductSum r F (fun _ => 1) 1 := by
  unfold ProductSum
  simp_rw [hm.steps_one, mul_one]
  simpa using Complex.hasSum_ofReal.mpr (poisson_normalized r)

theorem HasMean.product_mean (hm : X.HasMean μ) (hr : 0 < r) (F : ℂ) :
    X.ProductSum r F id (F * Complex.exp μ) := by
  apply ((poisson_product_mean hr μ).mul_left F).congr_fun
  intro k
  rw [hm.steps_id]
  ring

theorem HasMean.product_second (hm : X.HasMean μ) (hr : 0 < r) (F : ℂ) :
    X.ProductSum r F (fun z => ↑(‖z‖ ^ 2))
      ↑(‖F * Complex.exp μ‖ ^ 2 * exp (X.varianceInput / r)) := by
  rw [norm_mul, mul_pow, mul_assoc]
  apply (Complex.hasSum_ofReal.mpr
    ((poisson_product_second hr μ X.varianceInput).mul_left (‖F‖ ^ 2))).congr_fun
  intro k
  rw [hm.steps_sq hr]
  push_cast
  ring

end FourierInference.LogDraw

namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
variable {A : J → Finset ι} {z : J → ℂ} {B : Finset J}

/-- Compose reduction with random integration at the requested activities. -/
theorem reduced_log_draw (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1) :
    ∃ (A' : J → Finset ι) (z' : J → ℂ) (C : Finset J) (F : ℂ)
      (X : LogDraw C) (μ : ℂ),
      Reduction A z B A' z' C F ∧ IsCore A' z' C ∧ X.HasMean μ ∧
      Complex.exp μ = weightEnumerator A' z' C ∧
      F * Complex.exp μ = weightEnumerator A z B := by
  obtain ⟨A',z',C,F,hr,hc⟩ := reduce_to_core A z B
  obtain ⟨ht',hz'⟩ := hr.angular ht hz
  have hw (j : J) (hj : j ∈ C) : ∃ i ∈ A' j, 3 ≤ rowWeight A' C i := by
    obtain ⟨i,hi⟩ := (hc j hj).2.1
    exact ⟨i,hi,(hc j hj).2.2 i hi⟩
  obtain ⟨L,c,T,_,hb,hsafe,hl⟩ := unbiased_core ht' hz' hw
  let X : LogDraw C := ⟨c,T,fun j hj => (hsafe j hj).1,hb,
    fun j hj => (hsafe j hj).2.1,fun j hj => (hsafe j hj).2.2⟩
  obtain ⟨he,hm⟩ := hl 1 (by simp)
  simp only [radial, one_mul] at he
  refine ⟨A',z',C,F,X,L 1,hr,hc,?_,he,by rw [he, hr.value]⟩
  simpa only [LogDraw.HasMean, LogDraw.first, X, one_pow] using hm

/-- Starting with the original kernel and angular hypothesis, a normalized
mixture of finite decisions has the correct mean and relative second moment
at most two. The Poisson rate may be any positive real ≥ the square of the
remaining column count. The cost and safety fields belong to the log draw.
Fair-bit implementations and their bit costs are separate questions. -/
theorem randomized_counting (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1) :
    ∃ (A' : J → Finset ι) (z' : J → ℂ) (C : Finset J) (F : ℂ) (X : LogDraw C),
      Reduction A z B A' z' C F ∧ IsCore A' z' C ∧
      ∀ r : ℝ, 0 < r → (C.card : ℝ)^2 ≤ r →
        X.ProductSum r F (fun _ => 1) 1 ∧
        X.ProductSum r F id (weightEnumerator A z B) ∧
        ∃ v : ℝ, 0 ≤ v ∧ v ≤ 2 * ‖weightEnumerator A z B‖^2 ∧
          X.ProductSum r F (fun z => ↑(‖z‖^2)) (v : ℂ) := by
  obtain ⟨A',z',C,F,X,μ,hr,hc,hm,_,he⟩ := reduced_log_draw ht hz
  refine ⟨A',z',C,F,X,hr,hc,?_⟩
  intro r h₀ h
  have hv := X.second_sums.2
  have hrate : X.varianceInput * (1 + 1 / 1) ≤ r := by
    linarith [hv.2, X.size_sq]
  have hvar := poisson_relative_variance h₀ zero_lt_one hv.1 hrate
  rw [← he]
  exact ⟨hm.product_normalized F r, hm.product_mean h₀ F, _,
    mul_nonneg (sq_nonneg _) (exp_pos _).le, by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith : exp (X.varianceInput / r) ≤ 2) (sq_nonneg _),
    hm.product_second h₀ F⟩

end FourierInference
