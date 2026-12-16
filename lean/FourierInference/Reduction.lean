module

public import FourierInference.Contraction

/-!
# Reduction to a core

A certificate records each local operation and the scalar from free
columns. Every input has such a reduction. Its validity for the weight
enumerator and for the angular conditions is checked separately.
-/

open Finset

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [DecidableEq J]

/-- Every remaining bit has nonzero activity, occurs in a check and
meets only checks of size at least three. -/
def IsCore (A : J → Finset ι) (z : J → ℂ) (B : Finset J) : Prop :=
  ∀ j ∈ B, z j ≠ 0 ∧ (A j).Nonempty ∧ ∀ i ∈ A j, 3 ≤ rowWeight A B i

/-- A trace of reductions with the surviving data and the exact scalar
as outputs. No division or approximation is used. -/
inductive Reduction :
    (J → Finset ι) → (J → ℂ) → Finset J →
    (J → Finset ι) → (J → ℂ) → Finset J → ℂ → Prop where
  | done (A z B) : Reduction A z B A z B 1
  | discard {A z B A' z' C F j} (hj : j ∈ B)
      (h : z j = 0 ∨ ∃ i ∈ A j, ∀ l ∈ B.erase j, i ∉ A l)
      (rest : Reduction A z (B.erase j) A' z' C F) : Reduction A z B A' z' C F
  | free {A z B A' z' C F j} (hj : j ∈ B) (h : A j = ∅)
      (rest : Reduction A z (B.erase j) A' z' C F) :
      Reduction A z B A' z' C ((1 + z j) * F)
  | pair {A z B A' z' C F j k i} (hj : j ∈ B) (hk : k ∈ B.erase j)
      (hij : i ∈ A j) (hik : i ∈ A k) (h0 : ∀ l ∈ (B.erase j).erase k, i ∉ A l)
      (rest : Reduction (mergeSupport A j k) (mergeWeight z j k) (B.erase j) A' z' C F) :
      Reduction A z B A' z' C F

variable {A A' : J → Finset ι} {z z' : J → ℂ} {B C : Finset J} {F : ℂ}

theorem Reduction.subset (hr : Reduction A z B A' z' C F) : C ⊆ B := by
  induction hr with
  | done => exact Subset.refl _
  | discard _ _ _ ih | free _ _ _ ih | pair _ _ _ _ _ _ ih =>
    exact ih.trans (erase_subset _ _)

theorem Reduction.angular (hr : Reduction A z B A' z' C F)
    (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1) :
    Trimmed A' z' C ∧ (∀ j ∈ C, ‖z' j‖ < 1) := by
  induction hr with
  | done => exact ⟨ht,hz⟩
  | discard _ _ _ ih | free _ _ _ ih =>
    exact ih (ht.subset (erase_subset _ _)) (fun l hl => hz l (mem_of_mem_erase hl))
  | pair hj hk _ _ _ _ ih =>
    exact ih (ht.merge hz hj hk) (merge_norm_lt hz hj _)

theorem Reduction.value [Fintype ι] (hr : Reduction A z B A' z' C F) :
    weightEnumerator A z B = F * weightEnumerator A' z' C := by
  induction hr with
  | done => simp
  | @discard A z B _ _ _ _ j hj h _ ih =>
    rw [← ih, weightEnumerator_eq_moment, partition_erase hj, weightEnumerator_eq_moment]
    rcases h with hz | ⟨i,hi,h0⟩
    · simp [hz]
    · simp [moment_untouched (z := z) hi h0]
  | free hj h _ ih =>
    rw [mul_assoc, ← ih, weightEnumerator_eq_moment, partition_erase hj, weightEnumerator_eq_moment, h]
    ring
  | pair hj hk hij hik h0 _ ih => rw [enumerator_merge _ hj hk hij hik h0, ih]

theorem reduce_to_core (A : J → Finset ι) (z : J → ℂ) (B : Finset J) :
    ∃ A' z' C F, Reduction A z B A' z' C F ∧ IsCore A' z' C := by
  induction B using Finset.strongInductionOn generalizing A z with
  | _ B ih =>
    by_cases h : IsCore A z B
    · exact ⟨_,_,_,_,.done _ _ _,h⟩
    unfold IsCore at h
    push Not at h
    obtain ⟨j,hj,h⟩ := h
    have step := ih _ (erase_ssubset hj)
    by_cases hz : z j = 0
    · obtain ⟨A',z',C,F,hr,hc⟩ := step A z
      exact ⟨_,_,_,_,.discard hj (.inl hz) hr,hc⟩
    rcases (A j).eq_empty_or_nonempty with he | he
    · obtain ⟨A',z',C,F,hr,hc⟩ := step A z
      exact ⟨_,_,_,_,.free hj he hr,hc⟩
    obtain ⟨i,hi,hw⟩ := h hz he
    by_cases h1 : ∀ l ∈ B.erase j, i ∉ A l
    · obtain ⟨A',z',C,F,hr,hc⟩ := step A z
      exact ⟨_,_,_,_,.discard hj (.inr ⟨i,hi,h1⟩) hr,hc⟩
    push Not at h1
    obtain ⟨k,hk,hik⟩ := h1
    have h0 : ∀ l ∈ (B.erase j).erase k, i ∉ A l := by
      intro l hl hil
      have hs : {l,k,j} ⊆ B.filter (fun u => i ∈ A u) := by
        simp [insert_subset_iff, mem_of_mem_erase (mem_of_mem_erase hl), mem_of_mem_erase hk,
          hj, hi, hik, hil]
      have hlt : 3 ≤ rowWeight A B i := by
        have hn : l ∉ ({k,j} : Finset J) := by
          simp [(mem_erase.mp hl).1, (mem_erase.mp (mem_of_mem_erase hl)).1]
        simpa [rowWeight, hn, (mem_erase.mp hk).1] using card_le_card hs
      exact (not_lt.mpr hlt) hw
    obtain ⟨A',z',C,F,hr,hc⟩ := step (mergeSupport A j k) (mergeWeight z j k)
    exact ⟨_,_,_,_,.pair hj hk hi hik h0 hr,hc⟩

end FourierInference
