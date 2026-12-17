module

public import FourierInference.ColumnSlots

/-!
# Greedy extraction of disjoint repairs

At each step overwrite the target and the union of the earlier query sets.
As long as at most a positions were changed, the next strategy still beats guessing.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G K I : Type*} [Field K] [AddCommGroup G] [Module K G] {v : I → G} {x : I}

structure Family (K : Type*) [Field K] [Module K G] (v : I → G) (x : I) (m : ℕ)
    (r : ℕ := 3) where
  S : Fin m → Finset I
  small : ∀ i, (S i).card ≤ r
  omits : ∀ i, x ∉ S i
  unique : ∀ i j z, z ∈ S i → z ∈ S j → i = j
  spans : ∀ i, v x ∈ Submodule.span K (v '' (S i : Set I))

theorem Family.repairs {m : ℕ} (F : Family K v x m) (hx : v x ≠ 0) :
    Nonempty (Repairs K v x m) := by
  let R (i : Fin m) : Row K v x (F.S i) :=
    Classical.choice (slots hx (F.small i) (F.spans i))
  refine ⟨⟨fun i => (R i.1).pos i.2, fun i => (R i.1).coef i.2, fun i => (R i).first,
    ?_, fun i => (R i).equation⟩⟩
  rintro ⟨i, t⟩ ⟨j, s⟩ hi hj h
  change (R i).pos t = (R j).pos s at h
  have he := F.unique i j _ ((R i).occupies t hi) (h.symm ▸ (R j).occupies s hj)
  subst j
  exact Prod.ext rfl ((R i).distinct t s hi hj h)

variable [Fintype K] [DecidableEq K] [Fintype G] {a : ℕ}

theorem extract_many {r : ℕ} (H : Corrects K v a r) (x : I) (m : ℕ) (hm : r * m < a + r) :
    Nonempty (Family K v x m r) := by
  classical
  induction m with
  | zero =>
    exact ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ m ih =>
    rw [Nat.mul_succ] at hm
    obtain ⟨F⟩ := ih (by omega)
    let U := insert x (univ.biUnion F.S)
    have h₀ : (univ.biUnion F.S).card ≤ r * m := by
      apply card_biUnion_le.trans
      exact (sum_le_sum (fun j (_ : j ∈ univ) => F.small j)).trans
        (by simp [Nat.mul_comm])
    have hU : U.card ≤ a := (card_insert_le _ _).trans (by omega)
    obtain ⟨T, ht, hd, he⟩ := local_span H x U hU
    have hu (j : Fin m) (z : I) (hz : z ∈ F.S j) : z ∈ U :=
      mem_insert_of_mem (mem_biUnion.mpr ⟨j, mem_univ j, hz⟩)
    have noT (z : I) (hz : z ∈ T) := disjoint_left.mp hd hz
    let V : Fin (m + 1) → Finset I := Fin.cons T F.S
    have zv : V 0 = T := Fin.cons_zero _ _
    have sv (i : Fin m) : V i.succ = F.S i := Fin.cons_succ _ _ _
    refine ⟨⟨V, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => rwa [zv]
      | succ i => rw [sv]; exact F.small i
    · intro i
      cases i using Fin.cases with
      | zero => rw [zv]; exact fun hz => noT x hz (mem_insert_self _ _)
      | succ i => rw [sv]; exact F.omits i
    · intro i j z hi hj
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · rw [zv] at hi
        rw [sv] at hj
        exact (noT z hi (hu _ z hj)).elim
      · rw [sv] at hi
        rw [zv] at hj
        exact (noT z hj (hu _ z hi)).elim
      · rw [sv] at hi hj
        exact congrArg Fin.succ (F.unique _ _ z hi hj)
    · intro i
      cases i using Fin.cases with
      | zero => rwa [zv]
      | succ i => rw [sv]; exact F.spans i

theorem extract (H : Corrects K v a) (x : I) (m : ℕ) (hm : 3 * m ≤ a + 2) :
    Nonempty (Family K v x m) := extract_many H x m (by omega)

end FourierInference.Column
