module

public import FourierInference.Components
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integrated tails for a single monomial

When H = c t^d the feedback equation f = H - H f has nonzero
coefficients only at positive multiples of d. The resulting log tail
is an ordinary scalar series with the first floor(K/d) terms removed.
-/

open Filter Finset Real
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference

variable {f U : ℂ → ℂ} {d : ℕ} {c : ℂ} {x δ : ℝ}

theorem coeff_monomial (d n : ℕ) (c : ℂ) :
    coeff (fun t => t^d * c) n = if d = n then c else 0 := by
  rw [show (fun t : ℂ => t^d * c) = (fun t => c * t^d) from funext (fun _ => mul_comm _ _),
    coeff, iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow]
  rcases lt_trichotomy d n with h|h|h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h, h.ne]
  · subst d
    have hh : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp [Nat.descFactorial_self, hh]
  · simp [zero_pow (show d - n ≠ 0 by omega), h.ne']

theorem monomial_cap (hu : U =ᶠ[𝓝 0] fun t => t^d * c) (hb : ∀ K, mass K U ≤ δ) :
    ‖c‖ ≤ δ := by
  have hh := hb d
  rw [mass_congr _ hu, mass, sum_eq_single_of_mem d (mem_range.mpr (by omega))] at hh
  · simpa only [coeff_monomial, ite_true] using hh
  · intro n _ hn
    simp [coeff_monomial, hn.symm]

theorem coeff_feedback (hf : AnalyticAt ℂ f 0)
    (he : f =ᶠ[𝓝 0] fun t => t^d * c - t^d * c * f t) (n : ℕ) :
    coeff f n = (if d = n then c else 0) - (if d ≤ n then c * coeff f (n-d) else 0) := by
  have h : AnalyticAt ℂ (fun t : ℂ => t^d*c) 0 :=
    (analyticAt_id.pow d).fun_mul analyticAt_const
  have hh : coeff f n = coeff (fun t => t^d*c) n - coeff (fun t => t^d*c*f t) n := by
    unfold coeff
    rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_sub h.contDiffAt
      (h.fun_mul hf).contDiffAt, sub_div]
  rw [hh, coeff_monomial, coeff_product h hf]
  congr 1
  simp only [coeff_monomial, ite_mul, zero_mul, sum_ite_eq, mem_range, Nat.lt_succ_iff]

theorem coeff_feedback_dvd (hf : AnalyticAt ℂ f 0)
    (he : f =ᶠ[𝓝 0] fun t => t^d * c - t^d * c * f t)
    (hd : 0 < d) {n : ℕ} (hn : ¬d ∣ n) : coeff f n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hne : d ≠ n := fun h => hn (h ▸ dvd_refl d)
    rw [coeff_feedback hf he, ite_eq_right hne]
    split
    next h =>
      have hn' : ¬ d ∣ n - d := by
        intro hv
        exact hn (by simpa only [Nat.sub_add_cancel h] using dvd_add hv (dvd_refl d))
      rw [ih _ (by omega) hn']
      ring
    · ring

theorem norm_feedback_multiple (hf : AnalyticAt ℂ f 0)
    (he : f =ᶠ[𝓝 0] fun t => t^d * c - t^d * c * f t) (hd : 0 < d) (k : ℕ) :
    ‖coeff f ((k+1)*d)‖ = ‖c‖ ^ (k+1) := by
  induction k with
  | zero =>
    have h₀ : coeff f 0 = 0 := by rw [coeff_feedback hf he]; simp [hd.ne']
    simp only [zero_add, one_mul, pow_one]
    rw [coeff_feedback hf he]
    simp [h₀]
  | succ k ih =>
    have hp : 0 < (k+1) * d := by positivity
    rw [coeff_feedback hf he, Nat.succ_mul, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel, zero_sub, norm_neg, norm_mul, ih, pow_succ _ (k+1), mul_comm]

/-- Remainder of -log(1-x) after h terms. -/
def scalarTail (x : ℝ) (h : ℕ) :=
  -log (1-x) - ∑ i ∈ range h, x^(i+1) / ((i : ℝ)+1)

@[simp] theorem scalarTail_zero (x : ℝ) : scalarTail x 0 = -log (1-x) := by simp [scalarTail]

theorem scalarTail_sum (hx : 0 ≤ x) (hx' : x < 1) (h : ℕ) :
    HasSum (fun n : ℕ => x^(n+h+1) / ((n : ℝ)+h+1)) (scalarTail x h) := by
  simpa only [Nat.cast_add, scalarTail] using
    (hasSum_nat_add_iff' h).mpr (hasSum_pow_div_log_of_abs_lt_one
      (show |x| < 1 by rw [abs_of_nonneg hx]; exact hx'))

theorem scalarTail_nonneg (hx : 0 ≤ x) (hx' : x < 1) (h : ℕ) : 0 ≤ scalarTail x h :=
  (scalarTail_sum hx hx' h).nonneg (fun _ => by positivity)

def multipleTail (δ q : ℝ) (K d : ℕ) :=
  scalarTail (δ * q^d) (K/d) / d

theorem scalarTail_mono {y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) (n : ℕ) :
    scalarTail x n ≤ scalarTail y n := by
  refine hasSum_le ?_ (scalarTail_sum hx (hxy.trans_lt hy) n)
    (scalarTail_sum (hx.trans hxy) hy n)
  intro k
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by positivity)

/-- Exact integrated absolute mass, with a proof of convergence. -/
theorem multipleTail_sum (hf : AnalyticAt ℂ f 0)
    (he : f =ᶠ[𝓝 0] fun t => t^d * c - t^d * c * f t) (hd : 0 < d)
    (hc : ‖c‖ < 1) {q : ℂ} (hq : ‖q‖ ≤ 1) (K : ℕ) :
    HasSum (fun n => if K+1 ≤ n then ‖coeff f n / (n : ℂ) * q^n‖ else 0)
      (multipleTail ‖c‖ ‖q‖ K d) := by
  let g (n : ℕ) := (n+K/d+1)*d
  have hinj : Function.Injective g := by
    intro n m h
    have := Nat.eq_of_mul_eq_mul_right hd h
    omega
  have hx : ‖c‖ * ‖q‖^d < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq)).trans_lt hc
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    split
    next hi =>
      have hn' : ¬ d ∣ n := by
        intro hm
        have hh := (Nat.div_lt_iff_lt_mul hd).mpr
          (show K < n/d*d by rw [Nat.div_mul_cancel hm]; omega)
        apply hn
        refine ⟨n/d-(K/d+1),?_⟩
        rw [show g _ = (n/d-(K/d+1)+K/d+1)*d from rfl,
          show n/d-(K/d+1)+K/d+1 = n/d by omega, Nat.div_mul_cancel hm]
      simp [coeff_feedback_dvd hf he hd hn']
    · rfl
  · have hs := (scalarTail_sum (by positivity) hx (K/d)).div_const (d : ℝ)
    apply hs.congr_fun
    intro n
    have h : K+1 ≤ (n+K/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
    simp only [Function.comp_apply,g,ite_eq_left h,norm_mul,norm_div,
      norm_feedback_multiple hf he hd,Complex.norm_natCast,norm_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_mul,mul_pow,div_div,div_mul_eq_mul_div]
    rw [← pow_mul, Nat.mul_comm d]

theorem multipleTail_window (hf : AnalyticAt ℂ f 0)
    (he : f =ᶠ[𝓝 0] fun t => t^d * c - t^d * c * f t) (hd : 0 < d)
    (hb : ‖c‖ ≤ δ) (hδ : δ < 1) {q : ℂ} (hq : ‖q‖ ≤ 1) (K N : ℕ) :
    (∑ n ∈ range N, if K+1 ≤ n then ‖coeff f n / (n : ℂ) * q^n‖ else 0) ≤
      multipleTail δ ‖q‖ K d := by
  have hs := multipleTail_sum hf he hd (hb.trans_lt hδ) hq K
  have hx := (mul_le_of_le_one_right ((norm_nonneg _).trans hb)
    (pow_le_one₀ (norm_nonneg q) hq (n := d))).trans_lt hδ
  refine ((hs.summable.sum_le_tsum (range N) ?_).trans_eq hs.tsum_eq).trans ?_
  · intro n _
    split <;> positivity
  exact div_le_div_of_nonneg_right (scalarTail_mono (by positivity)
    (mul_le_mul_of_nonneg_right hb (by positivity)) hx _) (by positivity)

end FourierInference
