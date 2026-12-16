module

public import FourierInference.RepairBase
public import FourierInference.RepairLift

/-!
# An optimal-size batch for every dimension

This lower bound uses only plane checks. Every repair has at most five helpers.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

open Finset

def optimum (d : ℕ) := 9 * (8^d - 1) / 35 - if d % 4 = 2 then 1 else 0

theorem optimum_step (d : ℕ) : optimum (4+d) = 1053 * 8^d + optimum d := by
  unfold optimum
  rw [pow_add]
  have h : 0 < 8^d := Nat.pow_pos (by decide)
  have he : d % 4 = 2 → 64 ≤ 8^d := by
    intro hd
    exact Nat.pow_le_pow_right (n := 8) (by decide) (show 2 ≤ d by omega)
  norm_num
  split_ifs <;> omega

/-- The extra lost slot occurs at unused capacity 1 modulo 5 after filling all rays. -/
theorem exceptional (d : ℕ) (hd : d % 4 = 2) : 9 * (8^d-1) % 35 = 7 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 4
    · have h2 : d = 2 := by omega
      subst d
      decide
    · obtain ⟨k,rfl⟩ : ∃ k, d = 4+k := ⟨d-4,by omega⟩
      have hk := ih k (by omega) (by omega)
      have hp : 0 < 8^k := Nat.pow_pos (by decide)
      rw [pow_add]
      norm_num
      omega

theorem exists_batch (d : ℕ) : Nonempty (Batch (Space d) (Fin (optimum d))) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases ht : d ≤ 4
    · rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with
        rfl|rfl|rfl|rfl|rfl
      · exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
          fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
      · exact ⟨base1⟩
      · exact ⟨base2⟩
      · exact ⟨base3⟩
      · exact ⟨base4⟩
    · obtain ⟨k,rfl⟩ : ∃ k, d = 4+k := ⟨d-4,by omega⟩
      obtain ⟨B⟩ := ih k (by omega)
      exact ⟨(lift base4 B).reindex (Fintype.equivOfCardEq
        (by simp [Fintype.card_prod, optimum_step]))⟩

/-- Sets are offsets from the requested position j. Translating by j is bijective. -/
def Repairs {V : Type} [AddCommGroup V] (C : Set (V → ZMod 2)) (j : V) (S : Finset V) :=
  (0 : V) ∉ S ∧ ∀ f ∈ C, ∑ x ∈ S, f (j+x) = f j

def Available {V : Type} [AddCommGroup V] (C : Set (V → ZMod 2)) (j : V) (r : ℕ) :=
  ∃ S : Fin r → Finset V, (∀ i, Repairs C j (S i)) ∧ (Set.univ : Set (Fin r)).PairwiseDisjoint S

theorem lower {d : ℕ} (C : Set (Space d → ZMod 2))
    (hC : ∀ f ∈ C, LineCode f) (j : Space d) :
    ∃ S : Fin (optimum d) → Finset (Space d),
      (∀ i, Repairs C j (S i) ∧ (S i).card ≤ 5) ∧ Set.univ.PairwiseDisjoint S := by
  obtain ⟨B⟩ := exists_batch d
  refine ⟨fun i => (B.row i).toFinset, fun i => ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun h0 => B.nz _ _ (List.mem_toFinset.mp h0) rfl
  · intro f hf
    rw [List.sum_toFinset _ (B.simple i)]
    exact (B.shape i).repairs (hC f hf) j
  · exact (List.toFinset_card_le _).trans (B.shape i).length_le
  · intro i _ k _ hne
    exact Finset.disjoint_left.mpr fun x hx hx' =>
      hne (B.separate i k x (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hx'))

theorem available {d : ℕ} (C : Set (Space d → ZMod 2))
    (hC : ∀ f ∈ C, LineCode f) (j : Space d) :
    Available C j (optimum d) := by
  obtain ⟨S,hS,hD⟩ := lower C hC j
  exact ⟨S,fun i => (hS i).1,hD⟩

end FourierInference.Repair
