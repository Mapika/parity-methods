module

public import FourierInference.Spike

/-!
# Sharpness for a common activity

Use one full column and m copies of each unit column. All rows have weight
m + 1. The proof finds a root by continuity, without numerical root finding.
-/

open Finset Real
open Complex (I)

@[expose] public section

noncomputable section
namespace FourierInference

def spikeColumns (n m : ℕ) : Option (Fin n × Fin m) → Finset (Fin n)
  | none => univ
  | some p => {p.1}

@[simp] theorem spike_rowWeight (n m : ℕ) (i : Fin n) :
    rowWeight (spikeColumns n m) univ i = m + 1 := by
  rw [rowWeight, card_eq_sum_ones, sum_filter, Fintype.sum_option, Fintype.sum_prod_type]
  simp [spikeColumns, add_comm]

/-- At the imaginary activity I tan x, scaling by cos x for every column
converts the entire product to the two-angle example. -/
theorem spike_enumerator (n m : ℕ) {x : ℝ} (hx : cos x ≠ 0) :
    (cos x : ℂ) ^ (m * n + 1) *
      weightEnumerator (spikeColumns n m) (fun _ => I * (tan x : ℂ)) univ =
    spikeMean n x (m * x) := by
  rw [weightEnumerator_eq_moment, moment_empty_label, ← mean_smul]
  unfold spikeMean
  congr 1
  funext σ
  have h (s : Bool) : Complex.exp (I * (↑((m : ℝ) * x) * spin s)) =
      ((cos x : ℂ) * (1 + I * (tan x : ℂ) * spin s)) ^ m := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← phase_linear hx (spin_sq s),
      ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [Fintype.prod_option, Fintype.prod_prod_type, phase_linear hx (chi_sq _ _)]
  simp only [spikeColumns, chi_singleton, prod_const, card_univ, Fintype.card_fin, h,
    mul_pow, prod_mul_distrib, pow_succ, pow_mul]
  ring

theorem spike_enumerator_zero {k m : ℕ} {x : ℝ} (hx : cos x ≠ 0)
    (hy : cos (m * x) ≠ 0) (h : tan x * tan (m * x) ^ (4 * k + 1) = 1) :
    weightEnumerator (spikeColumns (4 * k + 1) m) (fun _ => I * (tan x : ℂ)) univ = 0 := by
  have he := (spike_enumerator (4 * k + 1) m hx).trans (spikeMean_zero hx hy h)
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx))

/-- The excluded boundary at row weight two is really a zero. -/
theorem weightEnumerator_two_zero (k : ℕ) :
    weightEnumerator (spikeColumns (4 * k + 1) 1) (fun _ => I) univ = 0 := by
  have hc := (cos_budget_pos (x := π / 4) (by positivity) le_rfl).ne'
  simpa [tan_pi_div_four] using
    (spike_enumerator_zero (k := k) (m := 1) hc (by simp) (by simp [tan_pi_div_four]))

/-- For any larger candidate radius C the crossing occurs strictly before C.
Both tangent arguments stay on the principal branch throughout the interval. -/
theorem exists_parity_crossing {m : ℕ} (hm : 2 ≤ m) {C : ℝ} (hC : radius (m + 1) < C)
    (K : ℕ) :
    ∃ (k : ℕ) (x : ℝ), K < k ∧ radius (m + 1) < tan x ∧ tan x < C ∧
      0 < cos x ∧ 0 < cos (m * x) ∧ tan x * tan (m * x) ^ (4 * k + 1) = 1 := by
  let a := π / (4 * (m : ℝ))
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ha : 0 < a ∧ a ≤ π / 4 := radius_angle (r := m + 1) (by omega)
  have hma : (m : ℝ) * a = π / 4 := by unfold a; field_simp
  have hc : a < arctan C := by
    have h := mem_tan_interval ha.1.le ha.2
    exact (arctan_tan h.1 h.2).symm.trans_lt (arctan_strictMono hC)
  have hu : a < π / 2 / m := by
    rw [lt_div_iff₀ hm', mul_comm, hma]
    linarith [pi_pos]
  obtain ⟨b, hab, hb⟩ := exists_between (lt_min hc hu)
  obtain ⟨hbc, hbu⟩ := lt_min_iff.mp hb
  have hmb : (m : ℝ) * b < π / 2 := by rw [mul_comm]; exact (lt_div_iff₀ hm').mp hbu
  have hb' := hbc.trans (arctan_lt_pi_div_two C)
  have hbt := tan_pos_of_pos_of_lt_pi_div_two (ha.1.trans hab) hb'
  have ht := one_lt_tan (hma ▸ mul_lt_mul_of_pos_left hab hm' : π / 4 < m * b) hmb
  obtain ⟨k, hk, hk'⟩ := exists_spike_dimension ht hbt (K + 1)
  let f (x : ℝ) := tan x * tan (m * x) ^ (4 * k + 1)
  have hx {x : ℝ} (h : x ∈ Set.Icc a b) : x ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_pos, h.1, ha.1], h.2.trans_lt hb'⟩
  have hy : Set.MapsTo (fun x : ℝ => m * x) (Set.Icc a b) (Set.Ioo (-(π / 2)) (π / 2)) := by
    intro x h
    exact ⟨lt_trans (by linarith [pi_pos] : -(π / 2) < 0)
      (mul_pos hm' (ha.1.trans_le h.1)), (mul_le_mul_of_nonneg_left h.2 hm'.le).trans_lt hmb⟩
  have hf : ContinuousOn f (Set.Icc a b) :=
    (continuousOn_tan_Ioo.mono (fun _ h => hx h)).mul
      ((continuousOn_tan_Ioo.comp (continuousOn_const.mul continuousOn_id) hy).pow _)
  have hfa : f a < 1 := by
    unfold f
    rw [hma, tan_pi_div_four, one_pow, mul_one]
    exact radius_lt_one (r := m + 1) (by omega)
  have hfb : 1 < f b := by
    have hp : 0 < tan (m * b) ^ (4 * k + 1) := pow_pos (by linarith) _
    exact (div_lt_iff₀ hp).mp (by rwa [one_div])
  obtain ⟨x, hxi, hfx⟩ := intermediate_value_Icc hab.le hf
    (show (1 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨hfa.le, hfb.le⟩)
  have hax : a < x := lt_of_le_of_ne hxi.1 (fun e => hfa.ne (e ▸ hfx))
  refine ⟨k, x, hk, strictMonoOn_tan (mem_tan_interval ha.1.le ha.2) (hx hxi) hax,
    ?_, cos_pos_of_mem_Ioo (hx hxi), cos_pos_of_mem_Ioo (hy hxi), hfx⟩
  exact (strictMonoOn_tan (hx hxi) (arctan_mem_Ioo C) (hxi.2.trans_lt hbc)).trans_eq
    (tan_arctan C)

/-- Arbitrarily large binary matrices with all rows of weight r and a zero
at one common activity of modulus strictly between the radius and C. -/
theorem weightEnumerator_sharp {r : ℕ} (hr : 3 ≤ r) {C : ℝ} (hC : radius r < C) (K : ℕ) :
    ∃ (k : ℕ) (t : ℝ), K < k ∧ radius r < t ∧ t < C ∧
      (∀ i, rowWeight (spikeColumns (4 * k + 1) (r - 1)) univ i = r) ∧
      weightEnumerator (spikeColumns (4 * k + 1) (r - 1)) (fun _ => I * (t : ℂ)) univ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨k, x, hk, hx, hx', hc, hc', he⟩ :=
    exists_parity_crossing (m := m) (by omega) hC K
  exact ⟨k, tan x, hk, hx, hx', fun _ => spike_rowWeight _ _ _,
    spike_enumerator_zero hc.ne' hc'.ne' he⟩

end FourierInference
