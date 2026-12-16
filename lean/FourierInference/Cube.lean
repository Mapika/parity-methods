module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

/-!
# The finite sign cube

A sample is a function from sites to Booleans. Distinct indices may label the
same support, so products can contain arbitrary repetitions.
-/

open Finset
open scoped symmDiff

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*}

/-- Boolean false and true encode the signs +1 and -1, respectively. -/
def spin (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> simp [spin]

/-- Walsh character on a set of sites. -/
def chi (S : Finset ι) (σ : ι → Bool) : ℂ := ∏ i ∈ S, spin (σ i)

@[simp] theorem chi_empty (σ : ι → Bool) : chi ∅ σ = 1 := by simp [chi]

@[simp] theorem chi_singleton (i : ι) (σ : ι → Bool) : chi {i} σ = spin (σ i) := by
  simp [chi]

variable [DecidableEq ι] [Fintype ι]

theorem chi_univ_prod (S : Finset ι) (σ : ι → Bool) :
    chi S σ = ∏ i, if i ∈ S then spin (σ i) else 1 := by
  rw [← prod_filter]
  simp [chi]

theorem chi_symmDiff (S T : Finset ι) (σ : ι → Bool) :
    chi (S ∆ T) σ = chi S σ * chi T σ := by
  simp only [chi_univ_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [mem_symmDiff, hs, ht]

/-- Uniform average, including the one-point cube when the site type is empty. -/
def mean (f : (ι → Bool) → ℂ) : ℂ := (∑ σ, f σ) / 2 ^ Fintype.card ι

theorem mean_add (f g : (ι → Bool) → ℂ) :
    mean (fun σ => f σ + g σ) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

theorem mean_smul (c : ℂ) (f : (ι → Bool) → ℂ) :
    mean (fun σ => c * f σ) = c * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_sum (B : Finset J) (f : J → (ι → Bool) → ℂ) :
    mean (fun σ => ∑ j ∈ B, f j σ) = ∑ j ∈ B, mean (f j) := by
  simp only [mean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

/-- Independence, derived by expanding a product of two-term sums. -/
theorem mean_prod (f : ι → Bool → ℂ) :
    mean (fun σ => ∏ i, f i (σ i)) = ∏ i, ((f i false + f i true) / 2) := by
  rw [mean, ← Fintype.prod_sum (κ := fun _ => Bool) f, prod_div_distrib]
  simp [add_comm]

@[simp] theorem mean_one : mean (fun _ : ι → Bool => 1) = 1 := by
  have h : ((1 : ℂ) + 1) / 2 = 1 := by rw [one_add_one_eq_two, div_self two_ne_zero]
  simpa only [h, prod_const_one] using mean_prod (ι := ι) (fun _ _ => 1)

theorem mean_chi_zero {S : Finset ι} {i : ι} (hi : i ∈ S) : mean (chi S) = 0 := by
  have h := mean_prod (fun j b => if j ∈ S then spin b else 1)
  simp_rw [← chi_univ_prod] at h
  rw [h]
  exact prod_eq_zero (mem_univ i) (by simp [hi, spin])

/-- Unnormalised Walsh moment. The empty label is the partition function. -/
def moment (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (S : Finset ι) : ℂ :=
  mean fun σ => chi S σ * ∏ j ∈ B, (1 + z j * chi (A j) σ)

theorem moment_empty_label (A : J → Finset ι) (z : J → ℂ) (B : Finset J) :
    moment A z B ∅ = mean (fun σ => ∏ j ∈ B, (1 + z j * chi (A j) σ)) := by
  simp [moment]

@[simp] theorem moment_nil (A : J → Finset ι) (z : J → ℂ) (S : Finset ι) :
    moment A z ∅ S = mean (chi S) := by simp [moment]

@[simp] theorem mean_chi_empty : mean (chi (∅ : Finset ι)) = 1 := by
  simpa only [show chi (∅ : Finset ι) = fun _ => 1 from funext chi_empty] using
    (mean_one (ι := ι))

variable [DecidableEq J] {A : J → Finset ι} {z : J → ℂ} {B : Finset J} {j : J}

/-- Deletion shifts the queried character by the support of the removed factor. -/
theorem moment_erase (hj : j ∈ B) (S : Finset ι) :
    moment A z B S =
      moment A z (B.erase j) S + z j * moment A z (B.erase j) (S ∆ A j) := by
  unfold moment
  rw [← mean_smul, ← mean_add]
  congr 1
  funext σ
  rw [← mul_prod_erase B _ hj, chi_symmDiff]
  ring

theorem partition_erase (hj : j ∈ B) :
    moment A z B ∅ =
      moment A z (B.erase j) ∅ + z j * moment A z (B.erase j) (A j) := by
  have e : (∅ : Finset ι) ∆ A j = A j := by ext; simp [mem_symmDiff]
  simpa only [e] using (moment_erase (A := A) (z := z) hj ∅)

/-- A site absent from every remaining factor kills any moment containing it. -/
theorem moment_untouched {S : Finset ι} {i : ι} (hi : i ∈ S)
    (hu : ∀ j ∈ B, i ∉ A j) : moment A z B S = 0 := by
  induction B using Finset.strongInductionOn generalizing S with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · rw [moment_nil, mean_chi_zero hi]
    have hu' : ∀ k ∈ B.erase j, i ∉ A k := fun k hk => hu k (mem_of_mem_erase hk)
    have hi' : i ∈ S ∆ A j := mem_symmDiff.mpr (.inl ⟨hi, hu j hj⟩)
    rw [moment_erase hj, ih _ (erase_ssubset hj) hi hu', ih _ (erase_ssubset hj) hi' hu']
    simp

end FourierInference
