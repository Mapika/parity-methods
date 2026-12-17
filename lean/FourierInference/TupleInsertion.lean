module

public import FourierInference.TupleVariance
public import FourierInference.ColumnLaw

/-!
# Inserting a prescribed tuple

An exact change of the law of a sum of labels in an additive group.
Each pool contributes one prescribed label after weighting.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

variable {G I : Type*} [AddCommGroup G] [Fintype I] (v : I → G)

def total {s : ℕ} (a : Fin s → I) : G := ∑ j, v (a j)

def mass {h l : ℕ} (W : Fin h → Fin l → I) : G := ∑ j, total v (W j)

omit [Fintype I] in
theorem total_cons {s : ℕ} (a : I) (w : Fin s → I) :
    total v (s := s+1) (Fin.cons a w) = v a + total v w := by
  simp only [total, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

omit [Fintype I] in
theorem mass_cons {h l : ℕ} (a : Fin l → I) (W : Fin h → Fin l → I) :
    mass v (h := h+1) (Fin.cons a W) = total v a + mass v W := by
  simp only [mass, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

variable [DecidableEq G]

theorem add_pool (r l : ℕ) (g : G) :
    (𝔼 w : Fin l → I, walk v r (g - total v w)) = walk v (r + l) g := by
  induction l generalizing g with
  | zero => simp [total]
  | succ l ih =>
    rw [avg_cons]
    simp only [total_cons, ← sub_sub, ih]
    rfl

theorem add_pools (r h l : ℕ) (g : G) :
    (𝔼 W : Fin h → Fin l → I, walk v r (g - mass v W)) =
      walk v (r + h*l) g := by
  induction h generalizing g with
  | zero => simp [mass]
  | succ h ih =>
    rw [avg_cons]
    simp only [mass_cons, ← sub_sub, ih, add_pool, Nat.succ_mul, Nat.add_assoc]

variable [Nonempty I] [DecidableEq I]

theorem add_marked (r s : ℕ) (a : I) (g : G) :
    (𝔼 w : Fin (s+1) → I, density a w * walk v r (g - total v w)) =
       walk v (r + s) (g - v a) := by
  rw [mark a (fun w => walk v r (g - total v w)) (fun w e => by
    change walk v r (g - ∑ j, v (w (e j))) = _
    rw [Equiv.sum_comp e (fun j => v (w j))]
    rfl)]
  simp only [total_cons, ← sub_sub, add_pool]

theorem add_tuple (r s : ℕ) {h : ℕ} (a : Fin h → I) (g : G) :
    (𝔼 W : Pools I h s, weight a W * walk v r (g - mass v W)) =
       walk v (r + h*s) (g - total v a) := by
  induction h generalizing g with
  | zero => simp [mass, total, weight]
  | succ h ih =>
    have hw (w : Fin (s+1) → I) (W : Pools I h s) :
        weight a (Fin.cons w W) =
        density (a 0) w * weight (fun i => a i.succ) W := by
      simp only [weight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [avg_cons]
    simp only [hw, mass_cons, ← sub_sub, mul_assoc, ← mul_expect,
      ih (fun i => a i.succ)]
    have rev (w : Fin (s+1) → I) : g - total v w - total v (fun i : Fin h => a i.succ) =
        g - total v (fun i : Fin h => a i.succ) - total v w := sub_right_comm _ _ _
    simp only [rev]
    rw [add_marked]
    simp only [total, Fin.sum_univ_succ, Nat.succ_mul, Nat.add_assoc]
    rw [sub_sub, add_comm _ (v _)]

end FourierInference.Tuple
