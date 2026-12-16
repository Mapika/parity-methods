module

public import FourierInference.Tuning

/-!
# Paired corrections above the Clifford point

Two long chains give a negative imaginary arm. Its magnitude decreases
geometrically with the length. Paired upgrades make the two negative
prefactors cancel, and the same tuning lemma applies.
-/

open Real

@[expose] public section

noncomputable section
namespace FourierInference.Transition

variable {t u x M q h B : ℝ} {K : ℕ}

def atten (x : ℝ) := 2*x/(x^2-1)

def adjust (t u : ℝ) := (1+t*u)/(1-t^3*u)

/-- The check with two identical chains, and the bit with a second
ordinary arm. Both have negative zero-state normalization. -/
theorem paired_arm (t : ℝ) (hx : 1 < x) :
    let a := xorPair (1,x) (1,x)
    let b := joinPair t (1,t) a
    a.1 < 0 ∧ a.2 = -atten x * a.1 ∧ b.1 < 0 ∧ b.2 = t^2 * atten x * b.1 := by
  have hh : 0 < x^2-1 := by nlinarith
  have ha : 2*x = -atten x * (1-x*x) := by
    rw [atten]
    field_simp
    ring
  simp only [xorPair, joinPair, one_mul, mul_one]
  refine ⟨by nlinarith, by simpa [two_mul] using ha, by nlinarith, ?_⟩
  linear_combination -t^2 * ha

theorem adjust_identity (t u : ℝ) :
    t * adjust t u = (t + t^2*u)/(1-t*(t^2*u)) := by
  rw [adjust, ← mul_div_assoc]
  congr 1 <;> ring

lemma atten_bounds (hM : 1 < M) (hx : 0 < x) (h1 : x ≤ 1) :
    (1/M)*x ≤ atten (M/x) ∧ atten (M/x) ≤ atten M * x := by
  have hmp : 0 < M := by linarith
  have ha : 0 < M^2 - 1 := by nlinarith
  have hb : 0 < M^2 - x^2 := by nlinarith
  have he : atten (M/x) = 2*M*x/(M^2-x^2) := by
    rw [atten, div_pow, div_sub_one (by positivity)]
    field_simp
  rw [he, atten]
  constructor
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hmp hb]
    nlinarith [mul_pos (sq_pos_of_pos hmp) hx, mul_pos (sq_pos_of_pos hx) hx]
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) ha (by nlinarith)

lemma adjust_bounds (ht : 1 < t) (hu : 0 ≤ u) (hs : 2*t^3*u < 1) :
    1 + u ≤ adjust t u ^ 2 ∧ adjust t u ^ 2 ≤ 1 + 16 * t^3 * u := by
  have ht' : 0 < t := by linarith
  have hd : 0 < 1-t^3*u := by linarith
  have hh : t ≤ t^3 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ t^2 by nlinarith) ht'.le]
  have htu : t*u ≤ t^3*u := mul_le_mul_of_nonneg_right hh hu
  have hlo : 1 + u ≤ adjust t u := by
    rw [adjust, le_div_iff₀ hd]
    nlinarith [mul_nonneg (show 0 ≤ 1+u by linarith) (mul_nonneg (pow_nonneg ht'.le 3) hu)]
  have hup : adjust t u ≤ 1 + 4*(t^3*u) := by
    rw [adjust, div_le_iff₀ hd]
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg ht'.le 3) hu)
      (show 0 ≤ 1-2*(t^3*u) by linarith)]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ adjust t u - 1 by linarith)
      (show 0 ≤ 3 - adjust t u by linarith)]

def doubleUpgrade (t M q : ℝ) (i : ℕ) := adjust t (atten (M / q^i)) ^ 2

/-- Input the first chain magnitude M > 1, with q = t⁻⁴.
The two copies of each chosen scale are counted as one pair. -/
theorem high_tuning (ht : 1 < t) (hM : 1 < M) (hs : 2*t^3*atten M < 1)
    (hq : 0 < q) (hq' : q < 1) (hB : 16*t^3*atten M ≤ B)
    (hK : B < K * (1/M) * q) (hh : 1 ≤ h) (hu : h ≤ 1 + B) (d : ℕ) :
    ∃ ds : List ℕ, ds.length ≤ K*d ∧ (∀ j ∈ ds, 1 ≤ j ∧ j ≤ d) ∧
      1 ≤ h / factors (doubleUpgrade t M q) ds ∧
      h / factors (doubleUpgrade t M q) ds ≤ 1 + B * q^d := by
  have ht' : 0 < t := by linarith
  have hM' : 0 < M := by linarith
  apply geometric_tuning hq (by positivity) _ hK hh hu
  intro i
  have hp := pow_pos hq i
  have h1 := pow_le_one₀ hq.le hq'.le (n := i)
  obtain ⟨hl,hr⟩ := atten_bounds hM hp h1
  have hm : 0 < atten M := div_pos (by positivity) (by nlinarith)
  have he := hr.trans (mul_le_of_le_one_right hm.le h1)
  have hj := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*t^3)).trans_lt hs
  obtain ⟨ha,hb⟩ := adjust_bounds ht (le_trans (by positivity) hl) hj
  refine ⟨(add_le_add_right hl 1).trans ha, hb.trans ?_⟩
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 16*t^3)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hB hp.le

end FourierInference.Transition
