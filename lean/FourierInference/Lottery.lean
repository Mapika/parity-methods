module

public import FourierInference.Wiener

/-!
# Bounded sampling of one Taylor monomial

A finite decision tree can fail (pay zero), return a degree and a complex
multiplier, or branch with three probabilities and pay zero with the
remaining probability. We check its value on every coefficient. Work counts
branch decisions along a path. A successful path is charged only for the
degree actually returned, so two subcalls can share one degree limit.
-/

open Finset

@[expose] public section

noncomputable section
namespace FourierInference

/-- Missing probability goes to the zero payoff. -/
structure Probabilities (a b c : ℝ) : Prop where
  left : 0 ≤ a
  middle : 0 ≤ b
  right : 0 ≤ c
  total : a + b + c ≤ 1

inductive Lottery
  | zero
  | hit (d : ℕ) (v : ℂ)
  | mix {a b c : ℝ} (h : Probabilities a b c) (x y z : Lottery)

namespace Lottery

/-- Expectation at degree n, including the probability of reaching that degree. -/
def signal (n : ℕ) : Lottery → ℂ
  | zero => 0
  | hit d v => if d = n then v else 0
  | mix (a := a) (b := b) (c := c) _ x y z =>
      a * signal n x + b * signal n y + c * signal n z

/-- A payoff can be tested against any function of its degree. -/
def mean (f : ℕ → ℂ) : Lottery → ℂ
  | zero => 0
  | hit d v => v * f d
  | mix (a := a) (b := b) (c := c) _ x y z =>
      a * mean f x + b * mean f y + c * mean f z

/-- At most m(d+1) decisions for a returned degree d, or m(K+1) for
failure. The parameter r counts decisions already taken. -/
def Safe (K m r : ℕ) : Lottery → Prop
  | zero => r ≤ m * (K+1)
  | hit d v => d ≤ K ∧ ‖v‖ ≤ 1 ∧ r ≤ m * (d+1)
  | mix _ x y z => Safe K m (r+1) x ∧ Safe K m (r+1) y ∧ Safe K m (r+1) z

variable {K m r : ℕ} {x : Lottery}

/-- Expected payoff as a finite sum. -/
theorem Safe.mean_eq (hx : Safe K m r x) (f : ℕ → ℂ) :
    mean f x = ∑ n ∈ range (K+1), signal n x * f n := by
  induction x generalizing r with
  | zero => simp [signal, mean]
  | hit d v =>
    simp only [Safe] at hx
    simp [signal, mean, Nat.lt_succ_iff.mpr hx.1]
  | mix _ _ _ _ h₁ h₂ h₃ =>
    simp only [Safe] at hx
    simp only [signal, mean, h₁ hx.1, h₂ hx.2.1, h₃ hx.2.2, add_mul, mul_assoc,
      sum_add_distrib, mul_sum]

/-- Passing to one fewer column pays for the current decision. -/
theorem Safe.weaken (hx : Safe K m r x) : Safe K (m+1) (r+1) x := by
  induction x generalizing r with
  | zero => simp only [Safe, Nat.add_mul, one_mul] at *; omega
  | hit d v =>
    simp only [Safe, Nat.add_mul, one_mul] at *
    exact ⟨hx.1, hx.2.1, by omega⟩
  | mix _ _ _ _ h₁ h₂ h₃ =>
    simp only [Safe] at *
    exact ⟨h₁ hx.1, h₂ hx.2.1, h₃ hx.2.2⟩

/-- Add fixed charges and multiply the phase of a successful path. -/
def shift (i : ℕ) (w : ℂ) : Lottery → Lottery
  | zero => zero
  | hit d v => hit (i+d) (w*v)
  | mix h x y z => mix h (shift i w x) (shift i w y) (shift i w z)

theorem signal_shift (n i : ℕ) (w : ℂ) (x : Lottery) :
    signal n (shift i w x) = if i ≤ n then w * signal (n-i) x else 0 := by
  induction x with
  | zero => simp [signal, shift]
  | hit d v =>
    simp only [signal, shift]
    split_ifs <;> first | omega | ring
  | mix _ _ _ _ h₁ h₂ h₃ =>
    simp only [signal, shift, h₁, h₂, h₃]
    split <;> ring

theorem Safe.shift {i K' r' : ℕ} {w : ℂ} (hx : Safe K m r x) (hw : ‖w‖ ≤ 1)
    (hi : i + K ≤ K') (hr : r' ≤ r + m * i) :
    Safe K' m r' (x.shift i w) := by
  induction x generalizing r r' with
  | zero =>
    simp only [Safe, Lottery.shift] at *
    have h := Nat.mul_le_mul_left m (show K+1+i ≤ K'+1 by omega)
    rw [Nat.mul_add m (K+1)] at h
    omega
  | hit d v =>
    simp only [Safe, Lottery.shift] at *
    refine ⟨by omega, ?_, ?_⟩
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hx.2.1
    · rw [Nat.add_assoc, Nat.mul_add]; omega
  | mix _ _ _ _ h₁ h₂ h₃ =>
    simp only [Safe, Lottery.shift] at *
    exact ⟨h₁ hx.1 (by omega), h₂ hx.2.1 (by omega), h₃ hx.2.2 (by omega)⟩


/-- Charge one degree, run x, and give the unused budget to y.
The second tree is never evaluated on a failed first call. -/
def fork (K : ℕ) (w : ℂ) (y : ℕ → Lottery) : Lottery → Lottery
  | zero => zero
  | hit i v => shift (i+1) (w*v) (y (K-i))
  | mix h x₁ x₂ x₃ => mix h (fork K w y x₁) (fork K w y x₂) (fork K w y x₃)

theorem Safe.fork {w : ℂ} {y : ℕ → Lottery} (hx : Safe K m r x)
    (hy : ∀ l ≤ K, Safe l (m+1) 0 (y l)) (hw : ‖w‖ ≤ 1) :
    Safe (K+1) (m+1) (r+1) (x.fork K w y) := by
  induction x generalizing r with
  | zero =>
    simp only [Safe, Lottery.fork, Nat.add_mul, Nat.mul_add, one_mul, mul_one] at *
    omega
  | hit i v =>
    simp only [Safe, Lottery.fork] at *
    apply (hy (K-i) (Nat.sub_le _ _)).shift
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hx.2.1
    · omega
    · rw [Nat.add_mul, one_mul]; omega
  | mix _ _ _ _ h₁ h₂ h₃ =>
    simp only [Safe, Lottery.fork] at *
    exact ⟨h₁ hx.1, h₂ hx.2.1, h₃ hx.2.2⟩

theorem signal_fork_zero (K : ℕ) (w : ℂ) (y : ℕ → Lottery) (x : Lottery) :
    signal 0 (x.fork K w y) = 0 := by
  induction x with
  | zero => rfl
  | hit i v => simp [fork, signal_shift]
  | mix _ _ _ _ h₁ h₂ h₃ => simp [fork, signal, h₁, h₂, h₃]

/-- At each degree the sequential product implements exactly one convolution. -/
theorem signal_fork {n K : ℕ} (w : ℂ) (y : ℕ → Lottery) (x : Lottery) :
    signal (n+1) (x.fork K w y) =
      w * ∑ i ∈ range (n+1), signal i x * signal (n-i) (y (K-i)) := by
  induction x with
  | zero => simp [signal, fork]
  | hit d v =>
    simp only [fork, signal_shift, Nat.succ_le_succ_iff, signal, ite_mul, zero_mul,
      Nat.add_sub_add_right, sum_ite_eq, mem_range, Nat.lt_succ_iff]
    split <;> ring
  | mix _ _ _ _ h₁ h₂ h₃ =>
    simp only [signal, fork, h₁, h₂, h₃, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    ring

/-- A tree generates the normalized Taylor polynomial through K.
The scale c can be zero if that polynomial vanishes. -/
structure Generates (x : Lottery) (K m : ℕ) (c : ℝ) (f : ℂ → ℂ) : Prop where
  safe : Safe K m 0 x
  exact_coeff : ∀ n ≤ K, c * signal n x = coeff f n

theorem Generates.eval {c : ℝ} {f : ℂ → ℂ} (h : x.Generates K m c f) (q : ℂ) :
    c * mean (fun n => q ^ n) x = truncation f K q := by
  rw [h.safe.mean_eq, mul_sum]
  exact sum_congr rfl fun n hn => by
    rw [← mul_assoc, h.exact_coeff n (Nat.le_of_lt_succ (mem_range.mp hn))]

/-- The expected value of a charged product, expressed by analytic functions. -/
theorem Generates.fork_coeff {y : ℕ → Lottery} {c d : ℝ} {f g : ℂ → ℂ}
    (hx : x.Generates K m c f) (hy : ∀ l ≤ K, (y l).Generates l (m+1) d g)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) {n : ℕ} (hn : n ≤ K) (w : ℂ) :
    c * (d : ℂ) * signal (n+1) (x.fork K w y) = w * coeff (fun t => f t * g t) n := by
  rw [signal_fork, coeff_product hf hg, mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← hx.exact_coeff i (hi'.trans hn), ← (hy (K-i) (Nat.sub_le _ _)).exact_coeff
    (n-i) (Nat.sub_le_sub_right hn _)]
  ring


/-- Expected number of branch decisions, including decisions on failed paths. -/
def work : Lottery → ℝ
  | zero => 0
  | hit _ _ => 0
  | mix (a := a) (b := b) (c := c) _ x y z =>
      1 + a * work x + b * work y + c * work z

theorem work_nonneg (x : Lottery) : 0 ≤ work x := by
  induction x with
  | zero | hit => exact le_rfl
  | mix h _ _ _ h₁ h₂ h₃ =>
    rw [work]
    exact add_nonneg (add_nonneg (add_nonneg zero_le_one (mul_nonneg h.left h₁))
      (mul_nonneg h.middle h₂)) (mul_nonneg h.right h₃)

theorem work_shift (i : ℕ) (w : ℂ) (x : Lottery) : work (x.shift i w) = work x := by
  induction x with
  | zero | hit => rfl
  | mix _ _ _ _ h₁ h₂ h₃ => simp only [shift, work, h₁, h₂, h₃]

theorem work_fork {E : ℝ} {y : ℕ → Lottery} (he : 0 ≤ E)
    (hy : ∀ i ≤ K, work (y i) ≤ E) (w : ℂ) (x : Lottery) :
    work (x.fork K w y) ≤ work x + E := by
  induction x with
  | zero => simpa [work, fork] using he
  | hit d v => simpa [work, fork, work_shift] using hy (K-d) (Nat.sub_le K d)
  | mix h _ _ _ h₁ h₂ h₃ =>
    simp only [fork, work]
    linarith [mul_le_mul_of_nonneg_left h₁ h.left, mul_le_mul_of_nonneg_left h₂ h.middle,
      mul_le_mul_of_nonneg_left h₃ h.right, mul_le_mul_of_nonneg_right h.total he]

theorem work_mix {a b c W E : ℝ} {x y z : Lottery} (h : Probabilities a b c)
    (hw : 0 ≤ W) (he : 1 + W ≤ (1-c) * E)
    (hx : x.work ≤ W) (hy : y.work ≤ W) (hz : z.work ≤ W + E) :
    work (.mix h x y z) ≤ E := by
  rw [work]
  linarith [mul_le_mul_of_nonneg_left hx h.left, mul_le_mul_of_nonneg_left hy h.middle,
    mul_le_mul_of_nonneg_left hz h.right, mul_le_mul_of_nonneg_right h.total hw]

theorem Safe.work_le (h : Safe K m r x) :
    x.work + r ≤ (m : ℝ) * (K+1) := by
  induction x generalizing r with
  | zero =>
    simp only [work, zero_add]
    exact_mod_cast (show r ≤ m * (K+1) from h)
  | hit d v =>
    simp only [work, zero_add]
    simp only [Safe] at h
    exact_mod_cast h.2.2.trans (Nat.mul_le_mul_left m (Nat.succ_le_succ h.1))
  | mix p _ _ _ h₁ h₂ h₃ =>
    simp only [Safe] at h
    specialize h₁ h.1
    specialize h₂ h.2.1
    specialize h₃ h.2.2
    push_cast at h₁ h₂ h₃
    have hh : 0 ≤ (m : ℝ) * (K+1) - (r+1) := by
      exact sub_nonneg.mpr (le_trans (le_add_of_nonneg_left (work_nonneg _)) h₁)
    rw [work]
    linarith [mul_le_mul_of_nonneg_left h₁ p.left, mul_le_mul_of_nonneg_left h₂ p.middle,
      mul_le_mul_of_nonneg_left h₃ p.right, mul_le_mul_of_nonneg_right p.total hh]

end Lottery
end FourierInference
