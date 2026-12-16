module

public import FourierInference.Cutoff

/-!
# Removing equations of size at most two

A pair equation identifies its two bits. The surviving column has support
the symmetric difference and activity the product. The proof uses the
same ambient index types throughout, changing the active finset only.
-/

open Finset Real
open scoped symmDiff

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [DecidableEq J]
variable {A : J → Finset ι} {z : J → ℂ} {B C : Finset J} {j k : J} {i : ι}

def mergeSupport (A : J → Finset ι) (j k : J) (l : J) :=
  if l = k then A j ∆ A k else A l

def mergeWeight (z : J → ℂ) (j k : J) (l : J) :=
  if l = k then z j * z k else z l

@[simp] theorem mergeSupport_same (A : J → Finset ι) (j k : J) :
    mergeSupport A j k k = A j ∆ A k := by simp [mergeSupport]

@[simp] theorem mergeWeight_same (z : J → ℂ) (j k : J) :
    mergeWeight z j k k = z j * z k := by simp [mergeWeight]

theorem angle_merge_erase (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (j k : J) (i : ι) :
    angle (mergeSupport A j k) (mergeWeight z j k) (B.erase k) i =
      angle A z (B.erase k) i := by
  apply sum_congr rfl
  intro l hl
  simp [mergeSupport, mergeWeight, (mem_erase.mp hl).1]

theorem angle_merge_le (hz : ∀ l ∈ B, ‖z l‖ < 1)
    (hj : j ∈ B) (hk : k ∈ B.erase j) (i : ι) :
    angle (mergeSupport A j k) (mergeWeight z j k) (B.erase j) i ≤ angle A z B i := by
  by_cases hm : i ∈ mergeSupport A j k k
  · rw [angle_erase hk hm, angle_merge_erase, mergeWeight_same, norm_mul]
    rw [mergeSupport_same, mem_symmDiff] at hm
    rcases hm with h | h
    · rw [angle_erase hj h.1]
      exact add_le_add (angle_mono _ _ (erase_subset _ _))
        (arctan_mono (mul_le_of_le_one_right (norm_nonneg _) (hz k (mem_of_mem_erase hk)).le))
    · refine le_trans ?_ (angle_mono z i (erase_subset j B))
      rw [angle_erase hk h.1]
      exact add_le_add le_rfl (arctan_mono (mul_le_of_le_one_left (norm_nonneg _) (hz j hj).le))
  rw [angle_erase_of_notMem hk hm, angle_merge_erase]
  exact angle_mono _ _ ((erase_subset _ _).trans (erase_subset _ _))

theorem Trimmed.merge (ht : Trimmed A z B) (hz : ∀ l ∈ B, ‖z l‖ < 1)
    (hj : j ∈ B) (hk : k ∈ B.erase j) :
    Trimmed (mergeSupport A j k) (mergeWeight z j k) (B.erase j) := by
  intro l hl a ha
  by_cases he : l = k
  · subst l
    rw [angle_merge_erase]
    rw [mergeSupport_same, mem_symmDiff] at ha
    rcases ha with h | h
    · exact (angle_mono _ _ (erase_subset _ _)).trans (ht j hj a h.1)
    · exact (angle_mono _ _ (erase_subset_erase k (erase_subset j B))).trans
        (ht k (mem_of_mem_erase hk) a h.1)
  simp only [mergeSupport, he, ↓reduceIte] at ha
  have hj' : j ∈ B.erase l := mem_erase.mpr ⟨(mem_erase.mp hl).1.symm, hj⟩
  have hk' : k ∈ (B.erase l).erase j := by
    rw [erase_right_comm]
    exact mem_erase.mpr ⟨Ne.symm he, hk⟩
  rw [erase_right_comm]
  exact (angle_merge_le (A := A) (fun u hu => hz u (mem_of_mem_erase hu)) hj' hk' a).trans
    (ht l (mem_of_mem_erase hl) a ha)

omit [DecidableEq ι] in
theorem merge_norm_lt (hz : ∀ l ∈ B, ‖z l‖ < 1) (hj : j ∈ B) (k : J) :
    ∀ l ∈ B.erase j, ‖mergeWeight z j k l‖ < 1 := by
  intro l hl
  have h := hz l (mem_of_mem_erase hl)
  by_cases he : l = k
  · subst l
    rw [mergeWeight_same, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz j hj).le).trans_lt h
  simp [mergeWeight, he, h]

variable [Fintype ι]

theorem moment_merge_erase (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (j k : J)
    (S : Finset ι) :
    moment (mergeSupport A j k) (mergeWeight z j k) (B.erase k) S =
      moment A z (B.erase k) S := by
  unfold moment
  congr 1
  funext σ
  congr 1
  apply prod_congr rfl
  intro l hl
  simp [mergeSupport, mergeWeight, (mem_erase.mp hl).1]

theorem enumerator_merge (z : J → ℂ) (hj : j ∈ B) (hk : k ∈ B.erase j)
    (hij : i ∈ A j) (hik : i ∈ A k) (h0 : ∀ l ∈ (B.erase j).erase k, i ∉ A l) :
    weightEnumerator A z B =
      weightEnumerator (mergeSupport A j k) (mergeWeight z j k) (B.erase j) := by
  simp only [weightEnumerator_eq_moment]
  rw [partition_erase hj, partition_erase hk, moment_erase hk (A j),
    moment_untouched hik h0, moment_untouched hij h0,
    partition_erase hk, mergeSupport_same, mergeWeight_same,
    moment_merge_erase, moment_merge_erase]
  ring

end FourierInference
