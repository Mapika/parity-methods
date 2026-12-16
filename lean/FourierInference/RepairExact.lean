module

public import FourierInference.RepairRays

/-!
# Exact XOR availability in every dimension

Four base packings, linear lifting, binary test functions, and the two
zero-sum obstructions give a greatest cardinality at each coordinate.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

open Finset

variable {d r : ℕ}

theorem upper_profile {S : Fin r → Finset (Space d)}
    (p : ∀ i, Profile (S i)) (hd : Set.univ.PairwiseDisjoint S) :
    r ≤ optimum d := by
  let U := univ.biUnion S
  have hud : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint S := by
    simpa using hd
  have hsub : U ⊆ outside (Space d) := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    exact (mem_outside _).mpr fun h => (p i).nz (h ▸ hx)
  have hu : U.card ≤ 8^d - 1 := by simpa using card_le_card hsub
  have hnu : U.card + 1 ≠ 8^d - 1 := by
    have hsum : ∑ x ∈ U, x = 0 := by
      rw [sum_biUnion hud, sum_eq_zero (fun i _ => (p i).zero)]
    simpa using not_one_missing _ _ hsub (by simp) hsum outside_sum
  have ht := triple_count p hd
  have he (i : Fin r) :
      ∃ z : ℕ, (S i).card + 2*(if (S i).card = 3 then 1 else 0) = 5+2*z := by
    have h := (p i).row_bound
    have h' := (p i).odd
    exact ⟨((S i).card-5)/2,by split <;> omega⟩
  choose z hz using he
  have heq : U.card + 2 * (univ.filter fun i => (S i).card = 3).card =
      r*5 + 2*∑ i, z i := by
    rw [card_biUnion hud, card_filter, mul_sum, ← sum_add_distrib,
      sum_congr rfl (fun i _ => hz i), sum_add_distrib, sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin, mul_sum]
  unfold optimum
  split
  · rename_i h
    have hm := exceptional d h
    omega
  · omega

/-- All functions with the translated four-point checks on affine GF(8) lines. -/
def planeCode (d : ℕ) : Set (Space d → ZMod 2) := {f | LineCode f}

theorem upper (j : Space d) (h : Available (planeCode d) j r) : r ≤ optimum d := by
  obtain ⟨S,hS,hD⟩ := h
  exact upper_profile (fun i => (hS i).profile) hD

/-- Any number of dual checks is allowed on the upper-bound side. -/
theorem exact_availability (d : ℕ) (j : Space d) :
    IsGreatest {r | Available (planeCode d) j r} (optimum d) :=
  ⟨available (planeCode d) (fun _ h => h) j, fun _ h => upper j h⟩

end FourierInference.Repair
