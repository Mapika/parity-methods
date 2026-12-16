module

public import FourierInference.Monomial

/-!
# An exact envelope for every column of a binary check system

Take the maximum over the possible repetition lengths between the first
degree allowed by the packing and the first omitted degree. The endpoint
also dominates every small-mass column. No activity slack is required.
-/

open Filter Finset Real
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference

/-- b is the count of guaranteed initial zero coefficients in positive
degree, so the first possible term is of degree b+1. -/
def codeEnvelope (δ q : ℝ) (K b : ℕ) :=
  (Icc (b+1) (max K b + 1)).sup'
    ⟨max K b + 1, mem_Icc.mpr ⟨by omega,le_rfl⟩⟩ (multipleTail δ q K)

theorem multipleTail_top {K d : ℕ} (h : K < d) (δ q : ℝ) :
    multipleTail δ q K d = logMajorant δ d q := by
  simp [multipleTail, Nat.div_eq_of_lt h, logMajorant]

theorem logMajorant_le_envelope (δ q : ℝ) (K b : ℕ) :
    logMajorant δ (max K b + 1) q ≤ codeEnvelope δ q K b := by
  rw [← multipleTail_top (K := K) (by omega)]
  exact le_sup' (multipleTail δ q K) (mem_Icc.mpr ⟨by omega,le_rfl⟩)

theorem logMajorant_mono {δ δ' q : ℝ} {a b : ℕ} (hd : 0 ≤ δ) (hd' : δ ≤ δ')
    (hd₁ : δ' < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (h : 0 < a) (hab : a ≤ b) :
    logMajorant δ b q ≤ logMajorant δ' a q := by
  have hx := hd.trans hd'
  have hu : 0 < 1 - δ' * q^a :=
    sub_pos.mpr ((mul_le_of_le_one_right hx (pow_le_one₀ hq hq')).trans_lt hd₁)
  have he : δ * q^b ≤ δ' * q^a :=
    mul_le_mul hd' (pow_le_pow_of_le_one hq hq' hab) (by positivity) hx
  unfold logMajorant
  exact div_le_div₀ (neg_nonneg.mpr (log_nonpos hu.le (sub_le_self _ (by positivity))))
    (neg_le_neg (log_le_log hu (sub_le_sub_left he 1)))
    (by positivity) (by exact_mod_cast hab)

theorem multipleTail_le_envelope {K b d : ℕ} {δ q : ℝ}
    (hd : 0 ≤ δ) (hd₁ : δ < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (h : b < d) :
    multipleTail δ q K d ≤ codeEnvelope δ q K b := by
  by_cases hh : d ≤ max K b + 1
  · exact le_sup' (multipleTail δ q K) (mem_Icc.mpr ⟨h,hh⟩)
  rw [multipleTail_top (by omega)]
  exact (logMajorant_mono hd le_rfl hd₁ hq hq' (Nat.succ_pos _) (by omega)).trans
    (logMajorant_le_envelope _ _ _ _)

variable {ι J : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
variable {A : J → Finset ι} {z : J → ℂ} {B : Finset J} {j : J}

theorem envelope_column (ht : Trimmed A z B) (hj : j ∈ B)
    {δ : ℝ} (hb : ∀ K, mass K (markedRatio A z B j) ≤ δ) (hd : δ < 1)
    {b : ℕ} (hz : ∀ n ≤ b, coeff (contribution A z B j) n = 0)
    {q : ℂ} (hq : ‖q‖ ≤ 1) (K N : ℕ) :
    (∑ n ∈ range N, if K+1 ≤ n then
      ‖coeff (contribution A z B j) n / (n : ℂ) * q^n‖ else 0) ≤ codeEnvelope δ ‖q‖ K b := by
  let f := contribution A z B j
  let U := markedRatio A z B j
  have hu := markedRatio_analytic A z B j
  have hf : AnalyticAt ℂ f 0 ∧ (f =ᶠ[𝓝 0] fun t => U t - U t * f t) :=
    contribution_erase z hj
  have hp := (mass_nonneg 0 U).trans (hb 0)
  have small (hl : ∀ K, mass K U ≤ 1/2) :
      (∑ n ∈ range N, if K+1 ≤ n then ‖coeff f n / (n : ℂ) * q^n‖ else 0) ≤
        codeEnvelope δ ‖q‖ K b := by
    have hh := sharp_column hf.1 hu hf.2 (fun n => le_min (hb n) (hl n))
      ((min_le_left _ _).trans_lt hd) hz hq K N
    rw [sharpTail, ite_eq_left (min_le_right _ _)] at hh
    exact hh.trans ((logMajorant_mono (le_min hp (by norm_num)) (min_le_left _ _)
      hd (norm_nonneg _) hq (Nat.succ_pos _) le_rfl).trans (logMajorant_le_envelope _ _ _ _))
  rcases markedRatio_cases ht hj with hl|⟨d,c,hpos,he⟩
  · apply small
    intro n
    exact (hl n).trans (by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have he' : f =ᶠ[𝓝 0] fun t => t^d * c - t^d * c * f t := by
    filter_upwards [hf.2,he] with t a h
    change U t = _ at h
    rw [h] at a
    exact a
  by_cases hh : b < d
  · exact (multipleTail_window hf.1 he' hpos (monomial_cap he hb) hd hq K N).trans
      (multipleTail_le_envelope hp hd (norm_nonneg _) hq hh)
  have hc : c = 0 := by
    have h := norm_feedback_multiple hf.1 he' hpos 0
    simpa [f,hz d (by omega)] using h.symm
  apply small
  intro n
  unfold U
  rw [mass_congr n he,hc]
  simp

/-- The deterministic log certificate with the finite maximum for any
admissible column budget, including budgets above 1/2. -/
theorem envelope_log_certificate (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    {p w : J → ι → ℝ} (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j))
    (hw : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (w j)) :
    ∃ L, IsLogBranch (radial A z B) L ∧ ∀ q : ℂ, ‖q‖ ≤ 1 →
      Complex.exp (L q) = radial A z B q ∧ ∀ K : ℕ,
      ‖L q - truncation L K q‖ ≤ ∑ j ∈ B,
        codeEnvelope (columnBudget A z B p j) ‖q‖ K ⌈∑ i ∈ A j, w j i⌉₊ := by
  refine log_certificate_of_columns ht hz
    (fun q K j => codeEnvelope (columnBudget A z B p j) ‖q‖ K ⌈∑ i ∈ A j, w j i⌉₊) ?_
  intro q hq K N j hj
  exact envelope_column ht hj (markedRatio_mass ht hj (hp j hj))
    ((columnBudget_bounds ht hj (hp j hj)).2.trans_lt (hz j hj))
    (fun _ h' => contribution_coeff_zero ht hz (hw j hj) h') hq K N

end FourierInference
