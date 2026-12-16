module

public import FourierInference.Block

/-!
# An optimal tail bound in the small-cap regime

Integrate the block inequality for a finite sum. Equality in the scalar
comparison occurs for a single monomial at the cutoff, with sign chosen
to align geometric powers. No limiting interchange is necessary.
-/

open Filter Finset Metric Real

@[expose] public section

noncomputable section
namespace FourierInference

variable {a : ℕ → ℝ} {q δ : ℝ} {l N : ℕ}

def integralWindow (a : ℕ → ℝ) (l N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, if l ≤ n then x^n * a n / n else 0

def logMajorant (δ : ℝ) (l : ℕ) (x : ℝ) := -log (1 - δ * x^l) / l

theorem integralWindow_deriv (hl : 0 < l) (a : ℕ → ℝ) (N : ℕ)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (integralWindow a l N) (window a x l N / x) x := by
  unfold integralWindow window
  rw [sum_div]
  refine HasDerivAt.fun_sum (A := fun n x => if l ≤ n then x^n * a n / n else 0) ?_
  intro n _
  by_cases hn : l ≤ n
  · simp only [ite_eq_left hn]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hl.trans_le hn
    convert (((hasDerivAt_id' x).fun_pow n).mul_const (a n)).div_const (n : ℝ) using 1
    rw [show x ^ n = x ^ (n-1) * x from by
      conv_lhs => rw [← Nat.sub_add_cancel (hl.trans_le hn), pow_succ]]
    field_simp
  · simpa only [ite_eq_right hn, zero_div] using
      (hasDerivAt_const (𝕜 := ℝ) x (0 : ℝ))

theorem logMajorant_deriv (hl : 0 < l) {x : ℝ} (hx : 0 < x) (h : δ * x^l < 1) :
    HasDerivAt (logMajorant δ l) (δ * x^l / (1 - δ * x^l) / x) x := by
  have hh := ((((hasDerivAt_id' x).fun_pow l).const_mul δ).const_sub 1).log
    (sub_pos.mpr h).ne'
  convert hh.fun_neg.div_const l using 1
  · rfl
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have he : x ^ l = x ^ (l-1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ]
  rw [← neg_div, neg_neg, div_right_comm _ _ x, div_right_comm _ _ (l : ℝ)]
  congr 1
  rw [he]
  field_simp

theorem integrate_window (hl : 0 < l) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      window a x l N ≤ δ * x^l / (1 - δ * x^l)) :
    integralWindow a l N q ≤ logMajorant δ l q := by
  let F (x : ℝ) := logMajorant δ l x - integralWindow a l N x
  have hn (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) q) : δ * x^l < 1 :=
    (mul_le_of_le_one_right hd (pow_le_one₀ hx.1 (hx.2.trans hq'))).trans_lt hd'
  have hc : ContinuousOn F (Set.Icc (0 : ℝ) q) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold F logMajorant integralWindow
    have hh := (sub_pos.mpr (hn x hx)).ne'
    have hcont : ContinuousAt (fun t => ∑ n ∈ range N,
        if l ≤ n then t^n * a n / n else 0) x := by
      simp_rw [← sum_filter]
      fun_prop
    have hg : ContinuousAt (fun t => 1 - δ * t^l) x := by fun_prop
    exact ContinuousAt.fun_sub ((hg.log hh).fun_neg.div_const _) hcont
  have hm : MonotoneOn F (Set.Icc (0 : ℝ) q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => δ * x^l / (1 - δ * x^l) / x - window a x l N / x)
      (convex_Icc 0 q) hc ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact ((logMajorant_deriv hl hx.1 (hn x ⟨hx.1.le, hx.2.le⟩)).sub
        (integralWindow_deriv hl a N x hx.1)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right
        (h x hx.1.le (hx.2.le.trans hq')) hx.1.le)
  have he : F 0 = 0 := by
    have h₀ : integralWindow a l N 0 = 0 := by
      refine sum_eq_zero fun n _ => ?_
      split
      next hn => simp [zero_pow (hl.trans_le hn).ne']
      · rfl
    simp [F, h₀, logMajorant, zero_pow hl.ne']
  exact sub_nonneg.mp (he ▸ hm (Set.left_mem_Icc.mpr hq) (Set.right_mem_Icc.mpr hq) hq)


/-- The optimal log majorant for the given mass and starting degree.
For large caps the earlier first-passage bound remains available. -/
def sharpTail (δ q : ℝ) (K d : ℕ) :=
  if δ ≤ 1/2 then logMajorant δ (max K d + 1) q else passageBound δ q K d

theorem sharp_column {f U : ℂ → ℂ} {d : ℕ}
    (hf : AnalyticAt ℂ f 0) (hU : AnalyticAt ℂ U 0)
    (he : f =ᶠ[nhds 0] fun t => U t - U t * f t) (hb : ∀ K, mass K U ≤ δ)
    (hd₁ : δ < 1) (hz : ∀ n ≤ d, coeff f n = 0)
    {q : ℂ} (hq : ‖q‖ ≤ 1) (K N : ℕ) :
    (∑ n ∈ range N, if K+1 ≤ n then ‖coeff f n / (n : ℂ) * q ^ n‖ else 0) ≤
      sharpTail δ ‖q‖ K d := by
  unfold sharpTail
  split
  next hd =>
    have h₀ : f 0 = 0 := by simpa [coeff] using hz 0 (Nat.zero_le _)
    have hδ := (mass_nonneg 0 U).trans (hb 0)
    have hw (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
        window (fun n => ‖coeff f n‖) x (max K d + 1) N ≤
          δ * x^(max K d + 1) / (1 - δ * x^(max K d + 1)) := by
      cases N with
      | zero =>
        have hh := sub_pos.mpr
          ((mul_le_of_le_one_right hδ (pow_le_one₀ hx hx' (n := max K d + 1))).trans_lt hd₁)
        simp only [window, range_zero, sum_empty]
        positivity
      | succ N => exact block_window hf hU he h₀ hb hd hx hx' _ N
    refine le_trans ?_ (integrate_window (Nat.succ_pos _) hδ hd₁ (norm_nonneg q) hq hw)
    unfold integralWindow
    apply sum_le_sum
    intro n _
    by_cases hn : n ≤ d
    · simp [hz n hn]
    have h : max K d + 1 ≤ n ↔ K+1 ≤ n := by omega
    simp only [h]
    split
    · rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, mul_comm, ← mul_div_assoc]
    · exact le_rfl
  · exact passage_window hf hU he hb hd₁ hz hq K N

variable {ι J : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
variable {A : J → Finset ι} {z : J → ℂ} {B : Finset J}

theorem sharp_log_certificate (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    {p w : J → ι → ℝ} (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j))
    (hw : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (w j)) :
    ∃ L, IsLogBranch (radial A z B) L ∧ ∀ q : ℂ, ‖q‖ ≤ 1 →
      Complex.exp (L q) = radial A z B q ∧ ∀ K : ℕ,
      ‖L q - truncation L K q‖ ≤ ∑ j ∈ B,
        sharpTail (columnBudget A z B p j) ‖q‖ K ⌈∑ i ∈ A j, w j i⌉₊ := by
  refine log_certificate_of_columns ht hz
    (fun q K j => sharpTail (columnBudget A z B p j) ‖q‖ K ⌈∑ i ∈ A j, w j i⌉₊) ?_
  intro q hq K N j hj
  obtain ⟨U, hf, hU, he, hb⟩ := contribution_series ht hj (hp j hj)
  exact sharp_column hf hU he hb ((columnBudget_bounds ht hj (hp j hj)).2.trans_lt
    (hz j hj)) (fun _ h' => contribution_coeff_zero ht hz (hw j hj) h') hq K N

end FourierInference
