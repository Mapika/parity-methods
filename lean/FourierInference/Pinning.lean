module

public import FourierInference.Race
public import FourierInference.Rational

/-!
# Pinning spins and sampling the exact joint law

Erase one site from every support and flip the incident coefficients if the
chosen spin is negative. The two counts give the correct transition and
the probabilities telescope along any ordering of the sites.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι]

def pinSupport (A : J → Finset ι) (i : ι) (j : J) := (A j).erase i

def pinReal (A : J → Finset ι) (z : J → ℝ) (i : ι) (b : Bool) (j : J) :=
  if i ∈ A j ∧ b = true then -z j else z j

@[simp] theorem pin_norm (A : J → Finset ι) (z : J → ℝ) (i : ι) (b : Bool) (j : J) :
    ‖(pinReal A z i b j : ℂ)‖ = ‖(z j : ℂ)‖ := by
  unfold pinReal
  split <;> simp

theorem pin_factor (A : J → Finset ι) (z : J → ℝ) (i : ι) (b : Bool) (j : J) (σ : ι → Bool) :
    ↑(pinReal A z i b j) * chi (pinSupport A i j) σ =
      (z j : ℂ) * chi (A j) (Function.update σ i b) := by
  have he : chi ((A j).erase i) (Function.update σ i b) = chi ((A j).erase i) σ := by
    refine prod_congr rfl ?_
    intro l hl
    rw [Function.update_of_ne (mem_erase.mp hl).1]
  by_cases h : i ∈ A j
  · have hh := mul_prod_erase (A j) (fun l => spin (Function.update σ i b l)) h
    change spin _ * chi _ _ = chi _ _ at hh
    rw [he, Function.update_self] at hh
    rw [← hh]
    cases b <;> simp [pinReal, pinSupport, h, spin]
  rw [erase_eq_of_notMem h] at he
  simp [pinReal, pinSupport, h, he]

variable {A : J → Finset ι} {z : J → ℝ} {B : Finset J} [DecidableEq J]

theorem Trimmed.pin (ht : Trimmed A (fun j => z j) B) (i : ι) (b : Bool) :
    Trimmed (pinSupport A i) (fun j => pinReal A z i b j) B := by
  intro j hj l hl
  obtain ⟨hne,hl⟩ := mem_erase.mp hl
  simpa only [angle, pinSupport, mem_erase, ne_eq, hne, not_false_eq_true, true_and, pin_norm] using ht j hj l hl

variable [Fintype ι]

omit [DecidableEq J] in
theorem mean_pin_add (g : (ι → Bool) → ℂ) (i : ι) :
    mean (fun σ => g (Function.update σ i false)) +
    mean (fun σ => g (Function.update σ i true)) = 2 * mean g := by
  let flip := fun σ : ι → Bool => Function.update σ i (!σ i)
  have he : Function.Involutive flip := by
    intro σ
    simp [flip]
  let e : (ι → Bool) ≃ (ι → Bool) := ⟨flip,flip,he,he⟩
  have hh (σ : ι → Bool) : g (Function.update σ i false) + g (Function.update σ i true) =
      g σ + g (e σ) := by
    change _ = _ + g (flip σ)
    have h := Function.update_eq_self i σ
    unfold flip
    cases hb : σ i <;> rw [hb] at h <;> simp [h, add_comm]
  rw [← mean_add]
  simp_rw [hh]
  rw [mean_add, two_mul]
  simp [mean, e.sum_comp g]

def realCount (A : J → Finset ι) (z : J → ℝ) (B : Finset J) :=
  (weightEnumerator A (fun j => z j) B).re

omit [DecidableEq J] in
theorem realCount_cast (A : J → Finset ι) (z : J → ℝ) (B : Finset J) :
    (realCount A z B : ℂ) = weightEnumerator A (fun j => z j) B := by
  apply Complex.conj_eq_iff_re.mp
  unfold weightEnumerator
  rw [map_sum]
  apply sum_congr rfl
  intro T _
  split <;> simp [map_prod]

theorem realCount_pos (ht : Trimmed A (fun j => z j) B)
    (hz : ∀ j ∈ B, ‖(z j : ℂ)‖ < 1) : 0 < realCount A z B := by
  simpa [radial, realCount] using (radial_real_pos ht hz zero_le_one le_rfl).1

def pinCount (A : J → Finset ι) (z : J → ℝ) (B : Finset J) (i : ι) (b : Bool) :=
  realCount (pinSupport A i) (pinReal A z i b) B

omit [DecidableEq J] in
theorem pinCount_sum (A : J → Finset ι) (z : J → ℝ) (B : Finset J) (i : ι) :
    pinCount A z B i false + pinCount A z B i true = 2 * realCount A z B := by
  apply Complex.ofReal_injective
  simp only [pinCount, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    realCount_cast, weightEnumerator_eq_moment, moment_empty_label, pin_factor]
  exact mean_pin_add (fun σ => ∏ j ∈ B, (1 + (z j : ℂ) * chi (A j) σ)) i

theorem pinCount_pos (ht : Trimmed A (fun j => z j) B)
    (hz : ∀ j ∈ B, ‖(z j : ℂ)‖ < 1) (i : ι) (b : Bool) : 0 < pinCount A z B i b := by
  apply realCount_pos (ht.pin i b)
  simpa only [pin_norm]

def pinProb (A : J → Finset ι) (z : J → ℝ) (B : Finset J) (i : ι) (b : Bool) :=
  pinCount A z B i b / (2 * realCount A z B)

def pinOdds (A : J → Finset ι) (z : J → ℝ) (B : Finset J) (i : ι) :=
  log (pinCount A z B i false) - log (pinCount A z B i true)

theorem pinProb_sum (ht : Trimmed A (fun j => z j) B)
    (hz : ∀ j ∈ B, ‖(z j : ℂ)‖ < 1) (i : ι) :
    pinProb A z B i false + pinProb A z B i true = 1 := by
  rw [pinProb, pinProb, ← add_div, pinCount_sum, div_self (mul_pos two_pos (realCount_pos ht hz)).ne']

/-- The up-exit probability is precisely the conditional positive-spin probability. -/
theorem pin_race (ht : Trimmed A (fun j => z j) B)
    (hz : ∀ j ∈ B, ‖(z j : ℂ)‖ < 1) (i : ι) {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ}
    (h : WalkHarmonic m (exp (-(pinOdds A z B i / m))) f)
    (h₀ : f 0 = 0) (h₂ : f (2*m) = 1) :
    f m = pinProb A z B i false := by
  have hp := pinCount_pos ht hz i false
  have hn := pinCount_pos ht hz i true
  rw [race_probability hm _ h h₀ h₂, pinOdds, exp_sub, exp_log hp, exp_log hn, pinProb,
    ← pinCount_sum A z B i]
  field_simp
  ring

/-- Probability of the prescribed signs under sequential conditioning. -/
def spinPath (A : J → Finset ι) (z : J → ℝ) (B : Finset J) (σ : ι → Bool) :
    List ι → ℝ
  | [] => 1
  | i :: l => pinProb A z B i (σ i) *
      spinPath (pinSupport A i) (pinReal A z i (σ i)) B σ l

theorem spinPath_mass (ht : Trimmed A (fun j => z j) B)
    (hz : ∀ j ∈ B, ‖(z j : ℂ)‖ < 1) (σ : ι → Bool)
    (l : List ι) (hc : ∀ j ∈ B, A j ⊆ l.toFinset) :
    (spinPath A z B σ l : ℂ) * (2^l.length * realCount A z B) =
      ∏ j ∈ B, (1 + (z j : ℂ) * chi (A j) σ) := by
  induction l generalizing A z with
  | nil =>
    have he : (fun τ => ∏ j ∈ B, (1 + (z j : ℂ) * chi (A j) τ)) =
        fun _ : ι → Bool => ∏ j ∈ B, (1 + (z j : ℂ) * chi (A j) σ) := by
      funext τ
      apply prod_congr rfl
      intro j hj
      have hh : A j = ∅ := by simpa using hc j hj
      simp [hh]
    simp only [spinPath, Complex.ofReal_one, List.length_nil, pow_zero, one_mul, realCount_cast,
      weightEnumerator_eq_moment, moment_empty_label, he]
    simpa using mean_smul (ι := ι) (∏ j ∈ B, (1 + (z j : ℂ) * chi (A j) σ)) (fun _ => 1)
  | cons i l ih =>
    have hc' (j : J) (hj : j ∈ B) : pinSupport A i j ⊆ l.toFinset := by
      intro k hk
      have h := hc j hj (mem_of_mem_erase hk)
      simpa [(mem_erase.mp hk).1] using h
    have hz' : ∀ j ∈ B, ‖(pinReal A z i (σ i) j : ℂ)‖ < 1 := by
      simpa only [pin_norm] using hz
    have hh := ih (ht.pin i (σ i)) hz' hc'
    simp_rw [pin_factor, Function.update_eq_self] at hh
    rw [← hh, spinPath, List.length_cons, pow_succ, pinProb, pinCount,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hn : (realCount A z B : ℂ) ≠ 0 := by exact_mod_cast (realCount_pos ht hz).ne'
    field_simp

theorem spinPath_pos (ht : Trimmed A (fun j => z j) B)
    (hz : ∀ j ∈ B, ‖(z j : ℂ)‖ < 1) (σ : ι → Bool) (l : List ι) :
    0 < spinPath A z B σ l := by
  induction l generalizing A z with
  | nil => exact zero_lt_one
  | cons i l ih =>
    rw [spinPath, pinProb]
    exact mul_pos (div_pos (pinCount_pos ht hz i _) (mul_pos two_pos (realCount_pos ht hz)))
      (ih (ht.pin i (σ i)) (by simpa only [pin_norm] using hz))

theorem spinPath_normalized (ht : Trimmed A (fun j => z j) B)
    (hz : ∀ j ∈ B, ‖(z j : ℂ)‖ < 1) :
    ∑ σ, spinPath A z B σ univ.toList = 1 := by
  have hn : (realCount A z B : ℂ) ≠ 0 := by exact_mod_cast (realCount_pos ht hz).ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card ι) (two_ne_zero : (2 : ℂ) ≠ 0)) hn)
  rw [sum_mul, one_mul]
  have he (σ : ι → Bool) := spinPath_mass ht hz σ univ.toList
    (by simp)
  simp only [length_toList, card_univ] at he
  simp_rw [he]
  rw [realCount_cast, weightEnumerator_eq_moment, moment_empty_label, mean,
    mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]

omit [DecidableEq ι] [DecidableEq J] [Fintype ι] in
/-- The extra coin needed for the logarithm of a free rational factor. -/
theorem log_coin (u : ℝ) (hu : 1 ≤ u) (hu' : u ≤ 2) :
    0 ≤ 2 * (1 - 1/u) ∧ 2 * (1 - 1/u) ≤ 1 ∧
    HasSum (fun n : ℕ => (1/2 : ℝ)^(n+1) * (2*(1-1/u))^(n+1) / (n+1 : ℝ)) (log u) := by
  have hp : 0 < u := by linarith
  have h₀ : 0 ≤ 1 - 1/u := sub_nonneg.mpr (div_le_one_of_le₀ hu hp.le)
  have h₁ : 2 * (1 - 1/u) ≤ 1 := by field_simp; linarith
  refine ⟨by linarith, h₁, ?_⟩
  have he := hasSum_pow_div_log_of_abs_lt_one (show |1-1/u| < 1 by
    rw [abs_of_nonneg h₀]
    linarith)
  rw [sub_sub_cancel, one_div, log_inv, neg_neg] at he
  apply he.congr_fun
  intro n
  rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero, one_mul, one_div]

end FourierInference
