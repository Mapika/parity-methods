module

public import FourierInference.Rational

/-!
# Active rows and fractional pruning

The active-row expansion in the counting paper, at arbitrary complex weights.
The two row sums are restricted to opposite parities. The pruning argument
extends to real fractional weights on the active sites.
-/

open Finset
open scoped symmDiff

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [Fintype ι]
variable (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (S : Finset ι)

/-- Binary sum of the columns in T. -/
def syndrome (T : Finset J) : Finset ι := univ.filter fun i => ¬ Even (rowWeight A T i)

@[simp] theorem mem_syndrome (T : Finset J) (i : ι) :
    i ∈ syndrome A T ↔ ¬ Even (rowWeight A T i) := by simp [syndrome]

theorem chi_syndrome (T : Finset J) (σ : ι → Bool) :
    chi (syndrome A T) σ = ∏ j ∈ T, chi (A j) σ := by
  rw [chi_univ_prod, prod_chi_eq]
  apply prod_congr rfl
  intro i _
  by_cases h : Even (rowWeight A T i)
  · cases σ i <;> simp [spin, h, h.neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp h
    cases σ i <;> simp [spin, h, ho.neg_one_pow]

/-- Every monomial of a shifted numerator has the specified syndrome. -/
theorem moment_words :
    moment A z B S = ∑ T ∈ B.powerset, if S = syndrome A T then ∏ j ∈ T, z j else 0 := by
  unfold moment
  simp_rw [prod_one_add, prod_mul_distrib, mul_sum]
  rw [mean_sum B.powerset (fun T σ => chi S σ * ((∏ j ∈ T, z j) * ∏ j ∈ T, chi (A j) σ))]
  apply sum_congr rfl
  intro T _
  simp_rw [← chi_syndrome, mul_left_comm (chi S _), ← chi_symmDiff]
  rw [mean_smul]
  split
  next h => rw [symmDiff_eq_empty.mpr h, mean_chi_empty, mul_one]
  next h =>
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (mt symmDiff_eq_empty.mp h)
    rw [mean_chi_zero hi, mul_zero]

variable [DecidableEq J]

/-- Delete any set of columns simultaneously. -/
theorem moment_split {E : Finset J} (h : E ⊆ B) :
    moment A z B S = ∑ T ∈ E.powerset,
      (∏ j ∈ T, z j) * moment A z (B \ E) (S ∆ syndrome A T) := by
  unfold moment
  simp_rw [← mean_smul, ← mean_sum]
  congr 1
  funext σ
  rw [← prod_sdiff h, prod_one_add E, mul_sum, mul_sum]
  apply sum_congr rfl
  intro T _
  rw [prod_mul_distrib, chi_symmDiff, chi_syndrome]
  ring

def incident (i : ι) := B.filter fun j => i ∈ A j

def ratio (S : Finset ι) := moment A z B S / moment A z B ∅

/-- In a deleted row the numerator selects odd subsets when the label is
active and even subsets otherwise. The denominator always uses the latter. -/
def rowSum (i : ι) (S : Finset ι) : ℂ :=
  ∑ T ∈ (incident A B i).powerset,
    if (i ∈ S ↔ ¬ Even T.card)
      then (∏ j ∈ T, z j) * ratio A z (B \ incident A B i) (S ∆ syndrome A T)
      else 0

theorem rowSum_eq (i : ι) :
    rowSum A z B i S = moment A z B S / moment A z (B \ incident A B i) ∅ := by
  let E := incident A B i
  have hs : E ⊆ B := filter_subset _ _
  rw [moment_split A z B S hs, Finset.sum_div]
  unfold rowSum
  apply sum_congr rfl
  intro T hT
  have hr : rowWeight A T i = T.card := by
    exact congrArg card (filter_eq_self.mpr fun j hj =>
      (mem_filter.mp (mem_powerset.mp hT hj)).2)
  split
  · rw [ratio, mul_div_assoc]
  next hn =>
    have hi : i ∈ S ∆ syndrome A T := by
      rw [mem_symmDiff, mem_syndrome, hr]
      tauto
    have hu : ∀ j ∈ B \ E, i ∉ A j := by
      intro j hj hij
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, hij⟩)
    rw [moment_untouched hi hu, mul_zero, zero_div]

/-- The active-row recurrence. It is an exact identity wherever both
normalising constants are nonzero, including a neighbourhood of zero. -/
theorem active_row (i : ι) (hB : moment A z B ∅ ≠ 0)
    (hD : moment A z (B \ incident A B i) ∅ ≠ 0) :
    rowSum A z B i ∅ ≠ 0 ∧ ratio A z B S = rowSum A z B i S / rowSum A z B i ∅ := by
  rw [rowSum_eq, rowSum_eq, ratio]
  exact ⟨div_ne_zero hB hD, (div_div_div_cancel_right₀ hD _ _).symm⟩

variable {A B S} {p : ι → ℝ} {T : Finset J}

omit [DecidableEq J] in
/-- Each queried row sees at least one selected column. Each column can
account for at most one unit of the row packing. -/
theorem IsPacking.syndrome_le (hp : IsPacking A B S p)
    (ht : T ⊆ B) (he : S = syndrome A T) :
    ⌈∑ i ∈ S, p i⌉₊ ≤ T.card := by
  apply Nat.ceil_le.mpr
  have hh (i : ι) (hi : i ∈ S) : ∃ j ∈ T, i ∈ A j := by
    by_contra! h
    have hz : rowWeight A T i = 0 := by
      unfold rowWeight
      rw [filter_eq_empty_iff.mpr h, card_empty]
    rw [he, mem_syndrome, hz] at hi
    exact hi Even.zero
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, if i ∈ A j then p i else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j, hj, hij⟩ := hh i hi
      exact le_trans (le_of_eq (ite_eq_left hij).symm) (single_le_sum
        (f := fun k => if i ∈ A k then p i else 0)
        (fun k _ => by split <;> first | exact hp.1 i | exact le_rfl) hj)
    _ = ∑ j ∈ T, ∑ i ∈ S ∩ A j, p i := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, filter_mem_eq_inter]
    _ ≤ ∑ _ ∈ T, (1 : ℝ) := sum_le_sum fun j hj => hp.2 j (ht hj)
    _ = _ := by simp

/-- After removing d powers of the radial parameter, the numerator
is still a polynomial, with an explicit finite formula. -/
def shiftedPoly (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (S : Finset ι)
    (d : ℕ) (t : ℂ) : ℂ :=
  ∑ T ∈ B.powerset, if S = syndrome A T then t ^ (T.card - d) * ∏ j ∈ T, z j else 0

omit [DecidableEq J] in
theorem differentiable_shiftedPoly (d : ℕ) : Differentiable ℂ (shiftedPoly A z B S d) := by
  unfold shiftedPoly
  apply Differentiable.fun_sum
  intro T _
  by_cases h : S = syndrome A T <;> simp only [h, ↓reduceIte] <;> fun_prop

omit [DecidableEq J] in
theorem IsPacking.moment_factor (hp : IsPacking A B S p) {d : ℕ}
    (hd : d ≤ ⌈∑ i ∈ S, p i⌉₊) (t : ℂ) :
    moment A (fun j => t * z j) B S = t ^ d * shiftedPoly A z B S d t := by
  rw [moment_words, shiftedPoly, mul_sum]
  apply sum_congr rfl
  intro T hT
  split
  next h =>
    have ht := hd.trans (hp.syndrome_le (mem_powerset.mp hT) h)
    rw [prod_mul_distrib, prod_const, ← mul_assoc, ← pow_add, Nat.add_sub_of_le ht]
  next => rw [mul_zero]

end FourierInference
