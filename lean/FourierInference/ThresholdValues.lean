module

public import FourierInference.Critical
public import FourierInference.Exact

/-!
# Numerical brackets for the two sharp thresholds

All four signs reduce to rational enclosures for natural logarithms.
-/

open Real Set

@[expose] public section

noncomputable section
namespace FourierInference

theorem exp_product_gt_one (v x : ℚ) (n : ℕ) (hv : 0 < v)
    (h : 0 < logApprox ((v-1)/(v+1)) n - logError ((v-1)/(v+1)) n + x) :
    1 < (v : ℝ) * exp x := by
  let t := (v-1)/(v+1)
  have hp : (0 : ℝ) < v := by exact_mod_cast hv
  have hh : (0:ℝ) < (logApprox t n : ℝ) - logError t n + x := by exact_mod_cast h
  have he : |log (v:ℝ) - logApprox t n| ≤ logError t n := log_enclosure hv n
  apply (log_pos_iff (by positivity)).mp
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp]
  linarith [(abs_le.mp he).1]

theorem exp_product_lt_one (v x : ℚ) (n : ℕ) (hv : 0 < v)
    (h : logApprox ((v-1)/(v+1)) n + logError ((v-1)/(v+1)) n + x < 0) :
    (v : ℝ) * exp x < 1 := by
  let t := (v-1)/(v+1)
  have hp : (0 : ℝ) < v := by exact_mod_cast hv
  have hh : (logApprox t n : ℝ) + logError t n + x < 0 := by exact_mod_cast h
  have he : |log (v:ℝ) - logApprox t n| ≤ logError t n := log_enclosure hv n
  by_contra! h'
  have hg := log_nonneg h'
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at hg
  linarith [(abs_le.mp he).2]

def rootTest (x : ℝ) := (1-x)*(1-x+x^2)*exp (2*x)

theorem rootTest_decreasing : StrictAntiOn rootTest (Icc (1/2) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold rootTest; fun_prop) ?_
  intro x hx
  rw [interior_Icc] at hx
  have ht := (hasDerivAt_id' x).const_sub 1
  have h : HasDerivAt rootTest (x^2*(1-2*x)*exp (2*x)) x := by
    convert (ht.fun_mul (ht.fun_add ((hasDerivAt_id' x).fun_pow 2))).fun_mul
      ((hasDerivAt_id' x).const_mul 2).exp using 1
    · rfl
    norm_num
    ring
  have h' := hx.1
  rw [h.deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith))
    (by linarith)) (exp_pos _)

set_option maxHeartbeats 1500000 in
theorem discountLimit_bracket : 0.767148751 < discountLimit ∧ discountLimit < 0.767148752 := by
  have h₁ : 1 < rootTest 0.6309532407 := by
    let x := (6309532407/10000000000 : ℚ)
    have h := exp_product_gt_one ((1-x)*(1-x+x^2)) (2*x) 27 (by decide +kernel)
      (by decide +kernel)
    norm_num [x,rootTest] at h ⊢
    exact h
  have h₂ : rootTest 0.6309532409 < 1 := by
    let x := (6309532409/10000000000 : ℚ)
    have h := exp_product_lt_one ((1-x)*(1-x+x^2)) (2*x) 27 (by decide +kernel)
      (by decide +kernel)
    norm_num [x,rootTest] at h ⊢
    exact h
  obtain ⟨hl,hu,he⟩ := discountRoot_spec
  have hy : discountRoot ∈ Icc (1/2) 1 := ⟨hl.le,by linarith⟩
  have ht : rootTest discountRoot = 1 := he
  have hlo : 0.6309532407 < discountRoot := by
    by_contra! h
    exact (h₁.trans_le (rootTest_decreasing.antitoneOn hy (by constructor <;> norm_num) h)).ne
      ht.symm
  have hhi : discountRoot < 0.6309532409 := by
    by_contra! h
    exact (lt_of_le_of_lt (rootTest_decreasing.antitoneOn (by constructor <;> norm_num) hy h)
      h₂).ne ht
  unfold discountLimit
  constructor <;> nlinarith

set_option maxHeartbeats 1500000 in
/-- The nonzero boundary threshold lies in the displayed interval. -/
theorem boundary_bracket :
    ∃ r : ℝ, 0.796812130 < r ∧ r < 0.796812131 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ < 1 → (-log (1-δ) ≤ 2*δ ↔ δ ≤ r) := by
  let f (x : ℝ) := (1-x)*exp (2*x)
  have hlo : 1 < f 0.796812130 := by
    let x := (796812130/1000000000 : ℚ)
    have h := exp_product_gt_one (1-x) (2*x) 37 (by decide +kernel) (by decide +kernel)
    norm_num [x,f] at h ⊢
    exact h
  have hhi : f 0.796812131 < 1 := by
    let x := (796812131/1000000000 : ℚ)
    have h := exp_product_lt_one (1-x) (2*x) 37 (by decide +kernel) (by decide +kernel)
    norm_num [x,f] at h ⊢
    exact h
  have hdec : StrictAntiOn f (Icc (1/2) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold f; fun_prop) ?_
    intro x hx
    rw [interior_Icc] at hx
    have h : HasDerivAt f ((1-2*x)*exp (2*x)) x := by
      convert ((hasDerivAt_id' x).const_sub 1).fun_mul
        ((hasDerivAt_id' x).const_mul 2).exp using 1
      ring
    rw [h.deriv]
    exact mul_neg_of_neg_of_pos (by linarith [hx.1]) (exp_pos _)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc'
    (by norm_num : (0.796812130:ℝ) ≤ 0.796812131)
    (show ContinuousOn f _ by unfold f; fun_prop)
    (show (1:ℝ) ∈ Icc _ _ from ⟨hhi.le,hlo.le⟩)
  have hr' : r ∈ Icc (1/2) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨r,lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_,?_⟩
  · intro h
    rw [h] at hlo
    linarith
  · intro h
    rw [← h] at hhi
    linarith
  intro δ hd hd'
  have hg : 0 < 1 - δ := by linarith
  have hf : -log (1-δ) ≤ 2*δ ↔ 1 ≤ f δ := by
    rw [← log_le_log_iff (by norm_num : (0:ℝ) < 1) (show 0 < f δ from
      mul_pos hg (exp_pos _)), log_one]
    unfold f
    rw [log_mul hg.ne' (exp_pos _).ne', log_exp]
    constructor <;> intro <;> linarith
  rw [hf]
  rcases le_total (1/2) δ with h|h
  · have hh : δ ∈ Icc (1/2) 1 := ⟨h, hd'.le⟩
    rw [← he]
    exact hdec.le_iff_ge hr' hh
  · refine iff_of_true ?_ (h.trans hr'.1)
    exact le_trans (b := (1-δ)*(2*δ+1)) (by nlinarith)
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) hg.le)

end FourierInference
