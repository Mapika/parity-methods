module

public import FourierInference.Cutoff

/-!
# Moments of a randomized log draw

Evaluate test functions on the actual finite tree, including zero on the
missing mass. Then average first over columns and then over the countable
cutoff distribution. The test class retains both moments needed when
composing independent factors.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference

/-- A linear combination of 1, z, Re z and |z|² evaluated on moments. -/
def statistic (a b c d μ : ℂ) (v : ℝ) : ℂ :=
  a + b * μ + c * μ.re + d * v

def testFun (a b c d : ℂ) (w : ℂ) : ℂ := statistic a b c d w (‖w‖ ^ 2)

namespace Lottery

def payoff (g : ℂ → ℂ) : Lottery → ℂ
  | zero => g 0
  | hit _ v => g v
  | mix (a := a) (b := b) (c := c) _ x y z =>
      a * payoff g x + b * payoff g y + c * payoff g z + (1 - (a+b+c : ℝ)) * g 0

def second : Lottery → ℝ
  | zero => 0
  | hit _ v => ‖v‖ ^ 2
  | mix (a := a) (b := b) (c := c) _ x y z =>
      a * second x + b * second y + c * second z

theorem Safe.second_bounds {K m r : ℕ} {x : Lottery} (hx : Safe K m r x) :
    0 ≤ x.second ∧ x.second ≤ 1 := by
  induction x generalizing r with
  | zero => simp [second]
  | hit n v =>
    simp only [Safe] at hx
    exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) hx.2.1⟩
  | mix h x y z hx' hy' hz' =>
    simp only [Safe] at hx
    obtain ⟨x₀,x₁⟩ := hx' hx.1
    obtain ⟨y₀,y₁⟩ := hy' hx.2.1
    obtain ⟨z₀,z₁⟩ := hz' hx.2.2
    exact ⟨add_nonneg (add_nonneg (mul_nonneg h.left x₀) (mul_nonneg h.middle y₀))
      (mul_nonneg h.right z₀), le_trans (add_le_add (add_le_add
        (mul_le_of_le_one_right h.left x₁) (mul_le_of_le_one_right h.middle y₁))
        (mul_le_of_le_one_right h.right z₁)) h.total⟩

theorem payoff_moments (x : Lottery) (s : ℝ) (a b c d : ℂ) :
    x.payoff (fun v => testFun a b c d (s * v)) =
      statistic a b c d (s * x.mean (fun _ => 1)) (s^2 * x.second) := by
  induction x with
  | zero => simp [payoff, testFun, statistic, mean, second]
  | hit n v =>
    simp only [payoff, testFun, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, mean, mul_one, second]
  | mix _ _ _ _ hx hy hz =>
    rw [payoff, hx, hy, hz]
    simp [statistic, testFun, second, mean, Complex.mul_re]
    ring

end Lottery

variable {J : Type*}

/-- The outer column selection, followed by a tree for the specified cutoff. -/
structure LogDraw (B : Finset J) where
  cost : J → ℝ
  tree : J → ℕ → Lottery
  nonneg : ∀ j ∈ B, 0 ≤ cost j
  bound : ∑ j ∈ B, cost j ≤ (B.card : ℝ) / √2
  safe : ∀ j ∈ B, ∀ i, (tree j i).Safe (i+1) (B.card+1) 0
  effort : ∀ j ∈ B, Summable (fun i => cutoffWeight i * (tree j i).work) ∧
    ∑' i, cutoffWeight i * (tree j i).work ≤ ((B.card : ℝ)+2)^2

namespace LogDraw

variable {B : Finset J} (X : LogDraw B)

def size := ∑ j ∈ B, X.cost j
def first (i : ℕ) := ∑ j ∈ B, (X.cost j : ℂ) * (X.tree j i).mean (fun _ => 1)
def second (i : ℕ) := X.size * ∑ j ∈ B, X.cost j * (X.tree j i).second

def atCutoff (i : ℕ) (g : ℂ → ℂ) :=
  if X.size = 0 then g 0 else
    (∑ j ∈ B, (X.cost j : ℂ) * (X.tree j i).payoff (fun v => g (X.size * v))) / X.size

theorem size_nonneg : 0 ≤ X.size := sum_nonneg X.nonneg

theorem second_bounds (i : ℕ) : 0 ≤ X.second i ∧ X.second i ≤ X.size ^ 2 := by
  have hh (j : J) (hj : j ∈ B) := (X.safe j hj i).second_bounds
  rw [second, sq]
  exact ⟨mul_nonneg X.size_nonneg (sum_nonneg fun j hj =>
      mul_nonneg (X.nonneg j hj) (hh j hj).1),
    mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
      mul_le_of_le_one_right (X.nonneg j hj) (hh j hj).2) X.size_nonneg⟩

theorem atCutoff_moments (i : ℕ) (a b c d : ℂ) :
    X.atCutoff i (testFun a b c d) = statistic a b c d (X.first i) (X.second i) := by
  rw [atCutoff]
  split
  next h =>
    have hz := (sum_eq_zero_iff_of_nonneg X.nonneg).mp h
    have he : X.first i = 0 := sum_eq_zero fun j hj => by rw [hz j hj]; simp
    simp [he, second, h, testFun, statistic]
  next h =>
    apply (div_eq_iff (by exact_mod_cast h : (X.size : ℂ) ≠ 0)).mpr
    simp_rw [Lottery.payoff_moments]
    rw [statistic, first, second, Complex.re_sum, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_sum, add_mul, add_mul, add_mul]
    conv_rhs =>
      lhs; lhs; lhs
      rw [size, Complex.ofReal_sum]
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp [statistic, Complex.mul_re]
    ring

/-- Expectation with the random integration cutoff. -/
def expect (g : ℂ → ℂ) :=
  ∑' i, (cutoffWeight i : ℂ) * X.atCutoff i g

def HasMean (μ : ℂ) := HasSum (fun i => (cutoffWeight i : ℂ) * X.first i) μ

def varianceInput := ∑' i, cutoffWeight i * X.second i

theorem second_sums : HasSum (fun i => cutoffWeight i * X.second i) X.varianceInput ∧
    0 ≤ X.varianceInput ∧ X.varianceInput ≤ X.size ^ 2 := by
  have hn (i : ℕ) := mul_nonneg (cutoff_nonneg i) (X.second_bounds i).1
  have hb (i : ℕ) := mul_le_mul_of_nonneg_left (X.second_bounds i).2 (cutoff_nonneg i)
  have hc := cutoff_normalized.mul_right (X.size ^ 2)
  have hs := Summable.of_nonneg_of_le hn hb hc.summable
  exact ⟨hs.hasSum, tsum_nonneg hn, (hs.tsum_le_tsum hb hc.summable).trans_eq
    (hc.tsum_eq.trans (one_mul _))⟩

theorem size_sq : 2 * X.size ^ 2 ≤ (B.card : ℝ)^2 := by
  have he : X.size ≤ (B.card : ℝ) / √2 := X.bound
  have hh := pow_le_pow_left₀ X.size_nonneg he 2
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hh
  linarith

variable {X} {μ : ℂ}

theorem HasMean.moments (hm : X.HasMean μ) (a b c d : ℂ) :
    HasSum (fun i => (cutoffWeight i : ℂ) * X.atCutoff i (testFun a b c d))
      (statistic a b c d μ X.varianceInput) := by
  have h₀ := (Complex.hasSum_ofReal.mpr cutoff_normalized).mul_left a
  rw [Complex.ofReal_one, mul_one] at h₀
  have h₁ := (show HasSum _ μ from hm).mul_left b
  have h₂ := (Complex.hasSum_ofReal.mpr (Complex.hasSum_re hm)).mul_left c
  have h₃ := (Complex.hasSum_ofReal.mpr X.second_sums.1).mul_left d
  apply (((h₀.add h₁).add h₂).add h₃).congr_fun
  intro i
  rw [atCutoff_moments]
  simp [statistic, Complex.mul_re]
  ring

theorem HasMean.expect_moments (hm : X.HasMean μ) (a b c d : ℂ) :
    X.expect (testFun a b c d) = statistic a b c d μ X.varianceInput :=
  (hm.moments a b c d).tsum_eq

end LogDraw
end FourierInference
