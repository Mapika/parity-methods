module

public import FourierInference.Envelope
public import FourierInference.Repetition

/-!
# Attainment of the binary envelope

Every candidate length is represented by a repetition code. The winning
length attains the upper bound on the integrated absolute coefficient
mass at each column, simultaneously for all its coordinates.
-/

open Filter Finset Real
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference.Repetition

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem equalBits_all (j : J) : equalBits columns univ j = univ := by
  apply eq_univ_of_forall
  intro k
  refine mem_equalBits.mpr ⟨mem_univ _, fun T h => ?_⟩
  rcases (words T).mp (mem_kernelSets.mp h).2 with h|h <;> simp [h]

theorem feedback (z : J → ℂ) (j : J) :
    let f := contribution columns z univ j
    let d := Fintype.card J
    let c := ∏ k, z k
    f =ᶠ[𝓝 0] fun t => t^d * c - t^d * c * f t := by
  have hc : equalBits columns univ j ∈ kernelSets columns univ := by
    rw [equalBits_all]
    exact mem_kernelSets.mpr ⟨Subset.refl _, (words _).mpr (.inr rfl)⟩
  have hh := markedRatio_monomial (z := z) (mem_univ _) hc
  rw [equalBits_all, card_univ] at hh
  have he := (contribution_erase (A := columns) z (mem_univ j)).2
  filter_upwards [hh,he] with t h e
  change markedRatio columns z univ j t = _ at h
  dsimp only [markedRatio] at h
  rw [h] at e
  exact e

theorem exact_tail [Nonempty J] (z : J → ℂ) (j : J) (hc : ‖∏ k, z k‖ < 1)
    {q : ℂ} (hq : ‖q‖ ≤ 1) (K : ℕ) :
    HasSum (fun n => if K+1 ≤ n then
        ‖coeff (contribution columns z univ j) n / (n : ℂ) * q^n‖ else 0)
      (multipleTail ‖∏ k, z k‖ ‖q‖ K (Fintype.card J)) :=
  multipleTail_sum (contribution_erase z (mem_univ j)).1 (feedback z j)
    Fintype.card_pos hc hq K

theorem envelope_attained {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    {q : ℂ} (hq : ‖q‖ ≤ 1) (K b : ℕ) :
    ∃ (d : ℕ) (z : Fin d → ℂ), b+1 ≤ d ∧ d ≤ max K b + 1 ∧
      Trimmed columns z univ ∧ (∀ j, ‖z j‖ < 1) ∧ ∀ j,
      columnBudget columns z univ (fun j i => if i ∈ selected j then 1 else 0) j = δ ∧
      (∀ n ≤ b, coeff (contribution columns z univ j) n = 0) ∧
      HasSum (fun n => if K+1 ≤ n then
        ‖coeff (contribution columns z univ j) n / (n : ℂ) * q^n‖ else 0)
        (codeEnvelope δ ‖q‖ K b) := by
  have hne : (Icc (b+1) (max K b+1)).Nonempty :=
    ⟨max K b+1, mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  obtain ⟨d,hde,he⟩ := exists_mem_eq_sup' hne (multipleTail δ ‖q‖ K)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hde
  have hpos : 0 < d := by omega
  have : NeZero d := ⟨hpos.ne'⟩
  let z (_ : Fin d) : ℂ := ↑(δ ^ (d : ℝ)⁻¹)
  have heq (j : Fin d) : ‖z j‖ = δ ^ (d : ℝ)⁻¹ := by
    simp [z,abs_of_nonneg (Real.rpow_nonneg hd _)]
  have hs : ∏ j, ‖z j‖ = δ := by
    simp only [heq, prod_const, card_univ, Fintype.card_fin,
      Real.rpow_inv_natCast_pow hd hpos.ne']
  have hz (j : Fin d) : ‖z j‖ < 1 := by rw [heq j]; exact rpow_lt_one hd hd' (by positivity)
  have ht := trimmed_of_rowWeight (A := columns) (B := univ) (z := z) (le_refl 2) width
    (fun j _ => (hz j).le.trans_eq radius_two.symm)
  refine ⟨d,z,hl,hu,ht,hz,fun j => ⟨(budget z j).trans hs,?_,?_⟩⟩
  · intro n hn
    have hu : n < Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
    rw [coeff_feedback (contribution_erase z (mem_univ j)).1 (feedback z j)]
    rw [ite_eq_right hu.ne', ite_eq_right (not_le.mpr hu), sub_zero]
  · have hh : ‖∏ j, z j‖ = δ := by rw [norm_prod,hs]
    have h := exact_tail z j (hh.trans_lt hd') hq K
    rw [hh,Fintype.card_fin,← he] at h
    exact h

end FourierInference.Repetition
