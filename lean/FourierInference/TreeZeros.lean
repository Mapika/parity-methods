module

public import FourierInference.TreeSums

/-!
# Dense zeros of binary parity trees

The backbone contains 4k+2 bare bits and 2n amplified bits.
The real partition sum is an explicit difference of two polynomials.
-/

open Real

@[expose] public section

noncomputable section
namespace FourierInference.Transition

open Complex (I)

variable {s t g : ℝ} {p : ℕ}

def entry (a : Pair) (x : Bool) : ℂ := if x then I * a.2 else a.1
def activity (t : ℝ) (x : Bool) : ℂ := if x then I * t else 1

/-- A check combines the two possible child parities by XOR. -/
theorem entry_xor (a b : Pair) (x : Bool) :
    entry (xorPair a b) x = ∑ z : Bool, entry a z * entry b (x ^^ z) := by
  rw [Fintype.sum_bool]
  cases x
  · simp [entry, xorPair]
    linear_combination -(a.2 : ℂ)*b.2 * Complex.I_sq
  · simp [entry, xorPair]
    ring

/-- A bit multiplies its weight by both incident conditional sums. -/
theorem entry_join (a b : Pair) (x : Bool) (t : ℝ) :
    entry (joinPair t a b) x = activity t x * entry a x * entry b x := by
  cases x
  · simp [entry, activity, joinPair]
  · simp [entry, activity, joinPair]
    linear_combination -I*t*(a.2 : ℂ)*b.2 * Complex.I_sq

theorem entry_short (x : Bool) (t : ℝ) :
    entry (1,t^5) x = activity t x ^ 5 := by
  cases x
  · simp [entry, activity]
  · simp [entry, activity, mul_pow, show I^5 = I by rw [show 5 = 4+1 by rfl, pow_succ,
      Complex.I_pow_four, one_mul]]

/-- Sum over the common bit on the backbone. -/
def chainSum (k n : ℕ) (f : Branch) (t : ℝ) : ℝ :=
  (f t).1^(2*n) - t^(4*k+2) * (t * (f t).2)^(2*n)

theorem chain_formula (k n : ℕ) (f : Branch) (t : ℝ) :
    (chainSum k n f t : ℂ) = ∑ x : Bool, activity t x ^ (4*k+2) *
      (activity t x * entry (f t) x)^(2*n) := by
  have he : I^(4*k+2) = -1 := by rw [pow_add, pow_mul, Complex.I_pow_four,
    one_pow, one_mul, Complex.I_sq]
  have hi : I * (t : ℂ) * (I * (f t).2) = -((t : ℂ) * (f t).2) := by
    rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul]
  rw [Fintype.sum_bool]
  simp only [entry, activity, ↓reduceIte, Bool.false_eq_true, one_pow, one_mul,
    hi, (even_two_mul n).neg_pow, chainSum, mul_pow, he]
  push_cast
  ring

/-- Choose even and odd lengths giving strictly different signs at
the two endpoints, without any diophantine approximation. -/
theorem choose_lengths (hs : 0 < s) (hst : s < t) (ht : t < 1) (hg : 1 < g) :
    ∃ k n : ℕ, 1 < t^(4*k+2) * g^(2*n) ∧ s^(4*k+2) * g^(2*n) < 1 := by
  have ht₀ := hs.trans hst
  have hg₀ : 0 < g := by linarith
  have hx : s/t < 1 := (div_lt_one ht₀).mpr hst
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (1:ℝ) / g^2) hx
  let m := 4*k+2
  have he : (s/t)^m < 1/g^2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hx.le (show k ≤ m by dsimp [m]; omega)) hk
  have hgg : 1 < g^2 := by nlinarith
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1 / t^m) hgg
  have hm : 0 < t^m := by positivity
  have hex : ∃ n : ℕ, 1 < t^m * g^(2*n) := by
    exact ⟨l, by rw [pow_mul, mul_comm]; exact (div_lt_iff₀ hm).mp hl⟩
  let n := Nat.find hex
  have hn : 1 < t^m * g^(2*n) := Nat.find_spec hex
  have hp : n ≠ 0 := by
    intro ha
    rw [ha, mul_zero, pow_zero, mul_one] at hn
    linarith [pow_lt_one₀ ht₀.le ht (show m ≠ 0 by dsimp [m]; omega)]
  have hn' := not_lt.mp (Nat.find_min hex (show n-1 < n by omega))
  have hbound : t^m * g^(2*n) ≤ g^2 := by
    rw [show 2*n = 2*(n-1)+2 by omega, pow_add g, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hn'
  refine ⟨k,n,hn,?_⟩
  change s^m * g^(2*n) < 1
  calc
    _ = (s/t)^m * (t^m * g^(2*n)) := by
      rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ hm.ne']
    _ ≤ (s/t)^m * g^2 := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ < 1 := (lt_div_iff₀ (by positivity : 0 < g^2)).mp he

/-- On a cone, the sign of the chain sum reduces to a scalar power test. -/
theorem signed_sum {f : Branch} {x : ℝ} (h : Polar (f t) x) (hx : |x| < π/2)
    (k n : ℕ) :
    chainSum k n f t = (f t).1^(2*n) * (1 - t^(4*k+2) * (t*tan x)^(2*n)) := by
  rw [chainSum, (h.ratio hx).2]
  simp only [mul_pow]
  ring

theorem dense_zeros (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (hc : π/4 < p * arctan t) :
    ∃ (fs : List Branch) (k n : ℕ) (z : ℝ),
      fs.length ≤ p ∧ (∀ f ∈ fs, Tree p f) ∧ z ∈ Set.Ioo s t ∧
      chainSum k n (foldRow fs) z = 0 := by
  have ht₀ := hs.trans hst
  obtain ⟨xs, hl, hm, hx, hd, hg⟩ := amplifier ht₀ ht hc
  obtain ⟨fs, he, hf, hc⟩ := fold_realize ht₀.le hm
  obtain ⟨k,n,ha,hb⟩ := choose_lengths hs hst ht hg
  have hd' : |tilt xs| < π/2 := by rwa [abs_of_pos hx]
  have hi : chainSum k n (foldRow fs) t < 0 := by
    rw [signed_sum hc.tip hd']
    exact mul_neg_of_pos_of_neg (pow_pos (hc.tip.ratio hd').1 _) (by linarith)
  have lo : 0 < chainSum k n (foldRow fs) s := by
    obtain ⟨y,hy,hp⟩ := hc.inside s hs.le hst.le
    have hh := hy.trans_lt hd'
    have h₀ := tan_pos_of_pos_of_lt_pi_div_two hx hd
    have ht' := tan_bounded hy hd'
    rw [abs_of_pos h₀] at ht'
    have hcomparison : |s * tan y| ≤ t * tan (tilt xs) := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul hst.le ht' (abs_nonneg _) ht₀.le
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hcomparison (2*n)
    rw [(even_two_mul n).pow_abs] at hpow
    rw [signed_sum hp hh]
    exact mul_pos (pow_pos (hp.ratio hh).1 _) (sub_pos.mpr
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (by positivity)) hb))
  have hcont : Continuous (chainSum k n (foldRow fs)) :=
    (hc.cont.fst.pow _).sub ((continuous_id.pow _).mul ((continuous_id.mul hc.cont.snd).pow _))
  obtain ⟨z,hz,hzero⟩ := intermediate_value_Ioo' hst.le hcont.continuousOn ⟨hi,lo⟩
  exact ⟨fs,k,n,z,he.le.trans hl,hf,hz,hzero⟩

end FourierInference.Transition
