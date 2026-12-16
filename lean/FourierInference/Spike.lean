module

public import FourierInference.Exponential
public import FourierInference.Parity

/-!
# The common obstruction

A single full-support interaction couples otherwise independent sites.
The exponential and parity examples use exactly the same two-angle identity.
-/

open Finset Real
open Complex (I)

@[expose] public section

noncomputable section
namespace FourierInference

/-- Average with one full-support factor and one singleton factor per site. -/
theorem spike_linear (n : ℕ) (a b : ℂ) :
    mean (fun σ : Fin n → Bool =>
      (1 + a * chi univ σ) * ∏ i, (1 + b * spin (σ i))) = 1 + a * b ^ n := by
  have h₀ : mean (fun σ : Fin n → Bool => ∏ i, (1 + b * spin (σ i))) = 1 := by
    rw [mean_prod (fun _ s => 1 + b * spin s)]
    apply prod_eq_one
    intro i _
    simp [spin]
    ring
  have h₁ : mean (fun σ : Fin n → Bool =>
      chi univ σ * ∏ i, (1 + b * spin (σ i))) = b ^ n := by
    simp_rw [chi, ← prod_mul_distrib]
    rw [mean_prod (fun _ s => spin s * (1 + b * spin s))]
    have e : (spin false * (1 + b * spin false) + spin true * (1 + b * spin true)) / 2 =
        b := by simp [spin]; ring
    simp only [e, prod_const, card_univ, Fintype.card_fin]
  simp_rw [add_mul, one_mul, mul_assoc]
  rw [mean_add, mean_smul, h₀, h₁]

theorem phase_linear {x : ℝ} (hx : cos x ≠ 0) {s : ℂ} (hs : s * s = 1) :
    Complex.exp (I * (x * s)) = (cos x : ℂ) * (1 + I * (tan x : ℂ) * s) := by
  have h : (cos x : ℂ) * (tan x : ℂ) = (sin x : ℂ) := by
    rw [← Complex.ofReal_mul, tan_eq_sin_div_cos, mul_div_cancel₀ _ hx]
  rcases mul_self_eq_one_iff.mp hs with rfl | rfl
  · rw [mul_one, mul_comm I, Complex.exp_ofReal_mul_I, ← h]
    ring
  · rw [mul_neg_one, mul_comm I, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I,
      cos_neg, sin_neg, Complex.ofReal_neg, ← h]
    ring

theorem chi_sq {ι : Type*} (S : Finset ι) (σ : ι → Bool) : chi S σ * chi S σ = 1 := by
  simp [chi, ← prod_mul_distrib]

/-- Characteristic function of the two-angle example. -/
def spikeMean (n : ℕ) (α β : ℝ) : ℂ :=
  mean fun σ : Fin n → Bool => Complex.exp (I * (α * chi univ σ)) *
    ∏ i, Complex.exp (I * (β * spin (σ i)))

theorem spikeMean_eq (n : ℕ) {α β : ℝ} (ha : cos α ≠ 0) (hb : cos β ≠ 0) :
    spikeMean n α β = (cos α : ℂ) * (cos β : ℂ) ^ n *
      (1 + I * (tan α : ℂ) * (I * (tan β : ℂ)) ^ n) := by
  rw [← spike_linear n, ← mean_smul]
  unfold spikeMean
  congr 1
  funext σ
  simp_rw [phase_linear ha (chi_sq _ _), phase_linear hb (spin_sq _),
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

/-- For dimensions congruent to 1 mod 4 the two terms cancel exactly. -/
theorem spikeMean_zero {k : ℕ} {α β : ℝ} (ha : cos α ≠ 0) (hb : cos β ≠ 0)
    (h : tan α * tan β ^ (4 * k + 1) = 1) : spikeMean (4 * k + 1) α β = 0 := by
  have he : (tan α : ℂ) * (tan β : ℂ) ^ (4 * k + 1) = 1 := by exact_mod_cast h
  have hi : I ^ (4 * k + 1) = I := by rw [pow_succ, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [spikeMean_eq _ ha hb, mul_pow, hi]
  have hz : I * (tan α : ℂ) * (I * (tan β : ℂ) ^ (4 * k + 1)) = -1 := by
    rw [mul_mul_mul_comm, Complex.I_mul_I, he, mul_one]
  rw [hz, add_neg_cancel, mul_zero]

/-- Arbitrarily large dimensions in the required residue class. -/
theorem exists_spike_dimension {b ε : ℝ} (hb : 1 < b) (he : 0 < ε) (K : ℕ) :
    ∃ k ≥ K, (b ^ (4 * k + 1))⁻¹ < ε := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ε⁻¹ hb
  refine ⟨m + K, by omega, ?_⟩
  rw [inv_lt_comm₀ (pow_pos (by linarith : 0 < b) _) he]
  exact hm.trans_le (pow_le_pow_right₀ hb.le (by omega))

theorem one_lt_tan {x : ℝ} (hl : π / 4 < x) (hu : x < π / 2) : 1 < tan x := by
  rw [← tan_pi_div_four]
  exact strictMonoOn_tan (mem_tan_interval (by positivity) le_rfl)
    ⟨by linarith [pi_pos], hu⟩ hl

/-- One full support and one singleton per site. -/
def spikeSupport (n : ℕ) : Option (Fin n) → Finset (Fin n)
  | none => univ
  | some i => {i}

/-- Real coefficients, with no free complex phase in the polynomial. -/
def spikeWeight (n : ℕ) (α β : ℝ) : Option (Fin n) → ℝ
  | none => α
  | some _ => β

theorem spike_expMean (n : ℕ) (α β : ℝ) :
    expMean (spikeSupport n) (fun j => spikeWeight n α β j) univ 0 I =
      spikeMean n α β := by
  unfold expMean spikeMean fourier
  congr 1
  funext σ
  rw [zero_add, Fintype.sum_option, mul_add, Complex.exp_add, mul_sum, Complex.exp_sum]
  simp [spikeSupport, spikeWeight]

theorem spike_load (n : ℕ) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (i : Fin n) :
    load (spikeSupport n) (fun j => spikeWeight n α β j) univ i = α + β := by
  rw [load, Fintype.sum_option]
  simp [spikeSupport, spikeWeight, Complex.norm_real, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Every larger constant fails for real coefficients in arbitrarily high dimensions.
The spectral parameter is exactly I, whose norm is one. -/
theorem expMean_sharp {C : ℝ} (hC : π / 4 < C) (K : ℕ) :
    ∃ (k : ℕ) (α β : ℝ), K < k ∧ 0 < α ∧ π / 4 < β ∧
      (∀ i, π / 4 < load (spikeSupport (4 * k + 1))
        (fun j => spikeWeight _ α β j) univ i ∧
        load (spikeSupport (4 * k + 1)) (fun j => spikeWeight _ α β j) univ i < C) ∧
      expMean (spikeSupport (4 * k + 1)) (fun j => spikeWeight _ α β j) univ 0 I = 0 := by
  obtain ⟨β, hb, hb'⟩ := exists_between (lt_min hC (show π / 4 < π / 2 by linarith [pi_pos]))
  obtain ⟨hbc, hbu⟩ := lt_min_iff.mp hb'
  have ht := one_lt_tan hb hbu
  obtain ⟨k, hk, hk'⟩ := exists_spike_dimension ht (sub_pos.mpr hbc) (K + 1)
  have ht' : 0 < tan β ^ (4 * k + 1) := pow_pos (by linarith) _
  let α := arctan ((tan β ^ (4 * k + 1))⁻¹)
  have ha : 0 < α := arctan_pos.mpr (inv_pos.mpr ht')
  have hac : α < C - β := (arctan_le_self (inv_pos.mpr ht').le).trans_lt hk'
  refine ⟨k, α, β, hk, ha, hb, ?_, ?_⟩
  · intro i
    rw [spike_load _ ha.le (by linarith [pi_pos])]
    constructor <;> linarith
  · rw [spike_expMean]
    apply spikeMean_zero (cos_arctan_pos _).ne'
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hbu⟩).ne'
    rw [tan_arctan, inv_mul_cancel₀ ht'.ne']

end FourierInference
