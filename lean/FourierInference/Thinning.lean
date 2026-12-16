module

public import FourierInference.Parity

/-!
# Convert a spin sample to a weighted kernel word

The joint weight for a spin configuration and a set of retained columns
has two simple marginals. Given the retained set, divide its marginal by
the size of its binary kernel to draw a uniform word. All identities are
algebraic. To interpret the weights as probabilities take real activities
in [0,1) and divide by the positive weight enumerator.
-/

open Finset

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq J]

def subWeight (z : J → ℂ) (B R : Finset J) : ℂ :=
  (∏ j ∈ R, z j) * ∏ j ∈ B \ R, (1 - z j)

def jointWeight (A : J → Finset ι) (z : J → ℂ) (B R : Finset J) (σ : ι → Bool) : ℂ :=
  subWeight z B R * ∏ j ∈ R, (1 + chi (A j) σ)

/-- Conditional weights factor by column. A satisfied column has keep
weight 2z and discard weight 1-z. A violated column cannot be kept. -/
theorem joint_spin (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (σ : ι → Bool) :
    (∑ R ∈ B.powerset, jointWeight A z B R σ) =
      ∏ j ∈ B, (1 + z j * chi (A j) σ) := by
  let a (j : J) := z j * (1 + chi (A j) σ)
  let b (j : J) := 1 - z j
  have he (j : J) : 1 + z j * chi (A j) σ = a j + b j := by unfold a b; ring
  simp_rw [he]
  rw [prod_add]
  refine sum_congr rfl fun R _ => ?_
  unfold jointWeight subWeight a b
  rw [prod_mul_distrib]
  ring

theorem subWeight_sum (z : J → ℂ) {B T : Finset J} (hT : T ⊆ B) :
    (∑ R ∈ B.powerset, if T ⊆ R then subWeight z B R else 0) = ∏ j ∈ T, z j := by
  let b (j : J) := if j ∈ T then (0 : ℂ) else 1 - z j
  have h : (∏ j ∈ B, (z j + b j)) = ∏ j ∈ T, z j := by
    have he (j : J) : z j + b j = if j ∈ T then z j else 1 := by
      unfold b
      split <;> ring
    simp_rw [he]
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hT]
  rw [← h, prod_add]
  apply sum_congr rfl
  intro R _
  split
  next hR =>
    unfold subWeight
    congr 1
    refine prod_congr rfl fun j hj => ?_
    exact (ite_eq_right (fun hj' => (mem_sdiff.mp hj).2 (hR hj'))).symm
  next hR =>
    obtain ⟨j, hj, hj'⟩ := not_subset.mp hR
    rw [prod_eq_zero (s := B \ R) (f := b) (mem_sdiff.mpr ⟨hT hj, hj'⟩) (by simp [b, hj]),
      mul_zero]

variable [DecidableEq ι] [Fintype ι]

/-- Words in the kernel of the submatrix on R. -/
def kernelWords (A : J → Finset ι) (R : Finset J) :=
  R.powerset.filter (fun T => ∀ i, Even (rowWeight A T i))

omit [DecidableEq J] in
theorem kernel_card_ne (A : J → Finset ι) (R : Finset J) :
    ((kernelWords A R).card : ℂ) ≠ 0 := by
  have h : (kernelWords A R).Nonempty := ⟨∅,
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun i => by simp [rowWeight]⟩⟩
  exact_mod_cast card_ne_zero.mpr h

/-- The extra factor in the retained-set law is the kernel size. -/
theorem joint_retained (A : J → Finset ι) (z : J → ℂ) (B R : Finset J) :
    mean (jointWeight A z B R) = subWeight z B R * (kernelWords A R).card := by
  unfold jointWeight
  rw [mean_smul]
  have h := weightEnumerator_eq_moment A (fun _ => 1) R
  rw [moment_empty_label] at h
  simp only [weightEnumerator, prod_const_one, sum_boole, one_mul] at h
  rw [← h]
  rfl

/-- Uniform completion on the restricted kernel gives exactly the desired
weight to each word of the original kernel. -/
theorem joint_word (A : J → Finset ι) (z : J → ℂ) {B T : Finset J} (hT : T ⊆ B) :
    (∑ R ∈ B.powerset, if T ∈ kernelWords A R then
      mean (jointWeight A z B R) / (kernelWords A R).card else 0) =
      if ∀ i, Even (rowWeight A T i) then ∏ j ∈ T, z j else 0 := by
  split
  next h =>
    simp only [kernelWords, mem_filter, mem_powerset, h, implies_true, and_true]
    rw [← subWeight_sum z hT]
    refine sum_congr rfl fun R _ => ?_
    rw [joint_retained]
    exact if_congr Iff.rfl (mul_div_cancel_right₀ _ (kernel_card_ne A R)) rfl
  next h => simp [kernelWords, h]

end FourierInference
