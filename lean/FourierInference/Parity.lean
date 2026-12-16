module

public import FourierInference.Deletion

/-!
# Binary weight enumerators

The columns are sets of row indices. A word is a subset of columns, and the
binary kernel condition says that every row meets this subset evenly.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι]

/-- Number of selected columns meeting a row. -/
def rowWeight (A : J → Finset ι) (B : Finset J) (i : ι) : ℕ :=
  (B.filter (fun j => i ∈ A j)).card

variable [Fintype ι]

/-- Multivariate weight enumerator of the binary kernel, defined by its words. -/
def weightEnumerator (A : J → Finset ι) (z : J → ℂ) (B : Finset J) : ℂ :=
  ∑ T ∈ B.powerset, if ∀ i, Even (rowWeight A T i) then ∏ j ∈ T, z j else 0

theorem prod_chi_eq (A : J → Finset ι) (T : Finset J) (σ : ι → Bool) :
    ∏ j ∈ T, chi (A j) σ = ∏ i, spin (σ i) ^ rowWeight A T i := by
  simp_rw [chi_univ_prod]
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter, prod_const]
  rfl

theorem mean_prod_chi (A : J → Finset ι) (T : Finset J) :
    mean (fun σ => ∏ j ∈ T, chi (A j) σ) =
      if ∀ i, Even (rowWeight A T i) then 1 else 0 := by
  simp_rw [prod_chi_eq]
  rw [mean_prod (fun i b => spin b ^ rowWeight A T i)]
  split
  next h =>
    apply prod_eq_one
    intro i _
    simp [spin, (h i).neg_one_pow]
  next h =>
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [spin, (Nat.not_even_iff_odd.mp hi).neg_one_pow])

/-- Character orthogonality relates the kernel sum to the empty moment. -/
theorem weightEnumerator_eq_moment (A : J → Finset ι) (z : J → ℂ) (B : Finset J) :
    weightEnumerator A z B = moment A z B ∅ := by
  rw [moment_empty_label]
  simp_rw [prod_one_add, prod_mul_distrib]
  rw [mean_sum B.powerset (fun T σ => (∏ j ∈ T, z j) * ∏ j ∈ T, chi (A j) σ)]
  unfold weightEnumerator
  apply sum_congr rfl
  intro T _
  rw [mean_smul, mean_prod_chi]
  split <;> simp

variable [DecidableEq J] {A : J → Finset ι} {z : J → ℂ} {B : Finset J}

/-- An anisotropic disk. Different rows and columns may have different budgets. -/
theorem weightEnumerator_ne_zero (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1) :
    weightEnumerator A z B ≠ 0 := by
  rw [weightEnumerator_eq_moment]
  exact ht.nonzero hz

/-- Sharp common radius for maximum row weight `r ≥ 2`. -/
def radius (r : ℕ) : ℝ := tan (π / (4 * ((r - 1 : ℕ) : ℝ)))

@[simp] theorem radius_two : radius 2 = 1 := by simp [radius, tan_pi_div_four]

theorem radius_angle {r : ℕ} (hr : 2 ≤ r) :
    0 < π / (4 * ((r - 1 : ℕ) : ℝ)) ∧ π / (4 * ((r - 1 : ℕ) : ℝ)) ≤ π / 4 := by
  have hm : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r - 1 by omega)
  constructor
  · positivity
  · exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)

theorem radius_le_one {r : ℕ} (hr : 2 ≤ r) : radius r ≤ 1 :=
  tan_budget_le_one (radius_angle hr).1.le (radius_angle hr).2

theorem radius_lt_one {r : ℕ} (hr : 3 ≤ r) : radius r < 1 := by
  have hm : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
  have ha := radius_angle (r := r) (by omega)
  rw [radius, ← tan_pi_div_four]
  exact strictMonoOn_tan (mem_tan_interval ha.1.le ha.2)
    (mem_tan_interval (ha.1.le.trans ha.2) le_rfl)
    (div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith))

omit [Fintype ι] in
theorem trimmed_of_rowWeight {r : ℕ} (hr : 2 ≤ r) (hw : ∀ i, rowWeight A B i ≤ r)
    (hz : ∀ j ∈ B, ‖z j‖ ≤ radius r) : Trimmed A z B := by
  intro j hj i hi
  let m := r - 1
  let x := π / (4 * (m : ℝ))
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (by unfold m; omega)
  have hx : 0 < x ∧ x ≤ π / 4 := radius_angle hr
  have hc : rowWeight A (B.erase j) i ≤ m := by
    unfold rowWeight
    rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hj, hi⟩)]
    exact Nat.sub_le_sub_right (hw i) 1
  unfold angle
  rw [← sum_filter]
  calc
    _ ≤ ∑ _k ∈ (B.erase j).filter (fun k => i ∈ A k), x := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_of_mem_erase (mem_filter.mp hk).1
      have ht := mem_tan_interval hx.1.le hx.2
      exact (arctan_mono (hz k hk')).trans_eq (arctan_tan ht.1 ht.2)
    _ = (rowWeight A (B.erase j) i : ℝ) * x := by rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ (m : ℝ) * x := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hx.1.le
    _ = π / 4 := by unfold x; field_simp

/-- The open disk for all widths, including width two. -/
theorem weightEnumerator_open {r : ℕ} (hr : 2 ≤ r) (hw : ∀ i, rowWeight A B i ≤ r)
    (hz : ∀ j ∈ B, ‖z j‖ < radius r) : weightEnumerator A z B ≠ 0 :=
  weightEnumerator_ne_zero (trimmed_of_rowWeight hr hw fun j hj => (hz j hj).le)
    fun j hj => (hz j hj).trans_le (radius_le_one hr)

/-- The closed disk for width at least three, with no bound on column weights. -/
theorem weightEnumerator_closed {r : ℕ} (hr : 3 ≤ r) (hw : ∀ i, rowWeight A B i ≤ r)
    (hz : ∀ j ∈ B, ‖z j‖ ≤ radius r) : weightEnumerator A z B ≠ 0 :=
  weightEnumerator_ne_zero (trimmed_of_rowWeight (by omega) hw hz)
    fun j hj => (hz j hj).trans_lt (radius_lt_one hr)

end FourierInference
