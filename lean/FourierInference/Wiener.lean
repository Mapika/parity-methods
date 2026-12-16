module

public import FourierInference.LogSeries
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Absolute Taylor sums

Use only the first K+1 coefficients throughout the algebraic estimates.
This allows us to prove absolute convergence at the boundary without assuming
it for a quotient or exchanging any potentially divergent series.
-/

open Filter Finset Metric
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference

/-- Partial sum of the absolute Taylor coefficients at zero. -/
def mass (K : ℕ) (f : ℂ → ℂ) : ℝ := ∑ n ∈ range (K + 1), ‖coeff f n‖

variable {f g : ℂ → ℂ}

theorem mass_nonneg (K : ℕ) (f : ℂ → ℂ) : 0 ≤ mass K f :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem mass_congr (K : ℕ) (h : f =ᶠ[𝓝 0] g) : mass K f = mass K g :=
  sum_congr rfl fun n _ => by rw [coeff, coeff, h.iteratedDeriv_eq n]

@[simp] theorem mass_const (K : ℕ) (c : ℂ) : mass K (fun _ => c) = ‖c‖ := by
  rw [mass, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [coeff]
  · intro n _ hn
    simp [coeff, iteratedDeriv_const, hn]

theorem mass_linear (K : ℕ) (c : ℂ) : mass K (fun t => t * c) ≤ ‖c‖ := by
  have he (n : ℕ) : coeff (fun t => t * c) n = if n = 1 then c else 0 := by
    rw [show (fun t : ℂ => t * c) = (fun t => c * t) from funext (fun _ => mul_comm _ _),
      coeff, iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_id_zero]
    split <;> simp_all
  by_cases hk : K = 0
  · simp [mass, hk, he]
  rw [mass, sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [he]
  · intro n _ hn
    simp [he, hn]

theorem mass_add (K : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    mass K (fun t => f t + g t) ≤ mass K f + mass K g := by
  rw [mass, mass, mass, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  unfold coeff
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]
  exact norm_add_le _ _

theorem mass_sub (K : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    mass K (fun t => f t - g t) ≤ mass K f + mass K g := by
  rw [mass, mass, mass, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  unfold coeff
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]
  exact norm_sub_le _ _

theorem coeff_product (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun t => f t * g t) n = ∑ i ∈ range (n+1), coeff f i * coeff g (n-i) := by
  unfold coeff
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

theorem mass_mul (K : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    mass K (fun t => f t * g t) ≤ mass K f * mass K g := by
  calc
    _ ≤ ∑ n ∈ range (K+1), ∑ i ∈ range (n+1), ‖coeff f i‖ * ‖coeff g (n-i)‖ := by
      apply sum_le_sum
      intro n _
      rw [coeff_product hf hg]
      simpa only [norm_mul] using
        norm_sum_le (range (n+1)) (fun i => coeff f i * coeff g (n-i))
    _ = ∑ i ∈ range (K+1), ∑ j ∈ range (K+1-i), ‖coeff f i‖ * ‖coeff g j‖ :=
      sum_range_diag_flip _ (fun i j => ‖coeff f i‖ * ‖coeff g j‖)
    _ ≤ _ := by
      rw [mass, mass, Finset.sum_mul]
      apply sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
        (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Estimate a quotient by moving the entire nonconstant correction
to the right before taking coefficient sums. -/
theorem mass_solve {h : ℂ → ℂ} {b : ℝ} {K : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (he : f =ᶠ[𝓝 0] fun t => g t - h t * f t) (hb : mass K h ≤ b) :
    (1 - b) * mass K f ≤ mass K g := by
  have h₁ : mass K f ≤ mass K g + b * mass K f :=
    calc
      _ = _ := mass_congr K he
      _ ≤ _ := mass_sub K hg (hh.fun_mul hf)
      _ ≤ _ := add_le_add le_rfl ((mass_mul K hh hf).trans
        (mul_le_mul_of_nonneg_right hb (mass_nonneg K _)))
  linarith

theorem mass_sum_bound {C : ℝ} (h : ∀ K, mass K f ≤ C) :
    Summable (fun n => ‖coeff f n‖) ∧ ∑' n, ‖coeff f n‖ ≤ C := by
  have h' (n : ℕ) : ∑ i ∈ range n, ‖coeff f i‖ ≤ C := by
    cases n with
    | zero => simpa only [range_zero, sum_empty] using (mass_nonneg 0 f).trans (h 0)
    | succ k => exact h k
  exact ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) h',
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) h'⟩

end FourierInference
