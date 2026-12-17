module

public import FourierInference.ColumnVolume

/-!
# From disjoint triples to cyclic weights

One oriented cycle gives three ordered triples of mass one. Singleton cycles
can serve a zero target when zero labels have been appended.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I J : Type*} [AddCommGroup G] {v : I → G} {x : I}

structure Cycles (v : I → G) (x : I) (J : Type*) where
  head : J ↪ I
  rot : J ≃ J
  cube : ∀ j, rot (rot (rot j)) = j
  eqn : ∀ j, v x = v (head j) + v (head (rot j)) + v (head (rot (rot j)))

namespace Cycles

variable (C : Cycles v x J) [Fintype I] [DecidableEq I] [Fintype J]

def weight (a b c : I) : ℝ := ∑ j : J,
  if C.head j = a then
    (if C.head (C.rot j) = b then (if C.head (C.rot (C.rot j)) = c then (1 : ℝ) else 0)
     else 0) else 0

omit [Fintype I] in
theorem cyclic (a b c : I) : C.weight a b c = C.weight b c a := by
  apply Fintype.sum_equiv C.rot
  intro j
  rw [C.cube]
  split_ifs <;> rfl

omit [Fintype I] in
theorem supports (a b c : I) (h : C.weight a b c ≠ 0) : v x = v a + v b + v c := by
  by_contra hn
  apply h
  apply sum_eq_zero
  intro j _
  by_cases ha : C.head j = a
  · by_cases hb : C.head (C.rot j) = b
    · by_cases hc : C.head (C.rot (C.rot j)) = c
      · exact (hn (by rw [← ha, ← hb, ← hc, ← C.eqn])).elim
      · simp [hc]
    · simp [hb]
  · simp [ha]

theorem row (a : I) :
    (∑ b, ∑ c, C.weight a b c) = ∑ j, if C.head j = a then (1 : ℝ) else 0 := by
  unfold weight
  conv_lhs => enter [2, b]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [sum_ite_irrel]

theorem capacity (a : I) : ∑ b, ∑ c, C.weight a b c ≤ 1 := by
  rw [C.row]
  by_cases h : ∃ j, C.head j = a
  · obtain ⟨j, rfl⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp
    · intro k _ h
      exact ite_eq_right_iff.mpr fun e => (h (C.head.injective e)).elim
  · have H (j : J) : C.head j ≠ a := fun e => h ⟨j, e⟩
    simp [H]

def triples : Triples v x where
  T := C.weight
  nonneg a b c := sum_nonneg fun j _ => by split_ifs <;> norm_num
  cyclic := C.cyclic
  supports := C.supports
  bound := C.capacity

theorem density :
    C.triples.density = (Fintype.card J : ℝ) / Fintype.card I := by
  rw [Triples.density, Fintype.expect_eq_sum_div_card]
  change (∑ a, ∑ b, ∑ c, C.weight a b c) / _ = _
  simp_rw [C.row]
  rw [sum_comm]
  simp

end Cycles

def rot3 (J : Type*) : (J × Fin 3) ≃ (J × Fin 3) :=
  (Equiv.refl J).prodCongr (Equiv.addRight 1)

theorem rot3_cube (j : J × Fin 3) : rot3 J (rot3 J (rot3 J j)) = j := by
  have H (t : Fin 3) : t + 1 + 1 + 1 = t := by revert t; decide
  exact Prod.ext rfl (H j.2)

/-- The three slots of each repair may be read starting at any slot. -/
def disjoint (idx : (J × Fin 3) ↪ I) (h : ∀ j, v x = ∑ t, v (idx (j, t))) :
    Cycles v x (J × Fin 3) where
  head := idx
  rot := rot3 J
  cube := rot3_cube
  eqn p := by
    rw [h p.1]
    have E := Equiv.sum_comp (Equiv.addLeft p.2) (fun t => v (idx (p.1, t)))
    rw [← E, Fin.sum_univ_three]
    change v (idx (p.1, p.2 + 0)) + v (idx (p.1, p.2 + 1)) + v (idx (p.1, p.2 + 2)) =
      v (idx p) + v (idx (p.1, p.2 + 1)) + v (idx (p.1, p.2 + 1 + 1))
    rw [add_zero, add_assoc p.2, show (1 : Fin 3) + 1 = 2 by decide]

def zeros (idx : J ↪ I) (hx : v x = 0) (h : ∀ j, v (idx j) = 0) : Cycles v x J where
  head := idx
  rot := Equiv.refl _
  cube _ := rfl
  eqn j := by simp [hx, h]

end FourierInference.Column
