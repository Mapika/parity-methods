module

public import FourierInference.SpreadExterior
public import Mathlib.Algebra.Field.ZMod

/-!
# Polarization of the columns of a binary generator matrix

A quadratic vector-valued function is specified by additivity of its second
difference. Modulo the span of these differences and its value at the origin,
the function is linear.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open scoped Classical
variable {V Y I : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup Y] [Module (ZMod 2) Y] {F : V → Y}

theorem bit (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a

theorem twice (x : V) : x + x = 0 := by
  have H := congrArg (fun c : ZMod 2 => c • x) (CharTwo.add_self_eq_zero (1 : ZMod 2))
  simpa only [add_smul, one_smul, zero_smul] using H

def diff₂ (F : V → Y) (x y : V) : Y := F (x+y) - F x - F y + F 0

def Quadratic (F : V → Y) : Prop :=
  ∀ x y z, diff₂ F (x+y) z = diff₂ F x z + diff₂ F y z

omit [Module (ZMod 2) V] [Module (ZMod 2) Y] in
theorem diff₂_comm (F : V → Y) (x y : V) : diff₂ F x y = diff₂ F y x := by
  unfold diff₂
  rw [add_comm x y]
  abel

omit [Module (ZMod 2) V] [Module (ZMod 2) Y] in
theorem diff₂_add (H : Quadratic F) (x y z : V) :
    diff₂ F z (x+y) = diff₂ F z x + diff₂ F z y := by
  rw [diff₂_comm, H, diff₂_comm F x z, diff₂_comm F y z]

theorem diff₂_zero (F : V → Y) (x : V) : diff₂ F x x = 0 := by
  unfold diff₂
  rw [twice]
  calc
    _ = (F 0 + F 0) - (F x + F x) := by abel
    _ = 0 := by rw [twice, twice, sub_zero]

def Quadratic.alt (H : Quadratic F) : V [⋀^Fin 2]→ₗ[ZMod 2] Y where
  toFun f := diff₂ F (f 0) (f 1)
  map_update_add' := by
    intro _ f i a b
    fin_cases i <;> simp [H (x := a) (y := b), diff₂_add H]
  map_update_smul' := by
    intro _ f i a b
    rcases bit a with e|e <;> subst a <;> fin_cases i <;> simp [diff₂]
  map_eq_zero_of_eq' := by
    intro f i j h n
    have e : f 0 = f 1 := by
      fin_cases i <;> fin_cases j <;> first | exact h | exact h.symm | exact (n rfl).elim
    rw [e, diff₂_zero]

def Quadratic.polar (H : Quadratic F) : (⋀[ZMod 2]^2 V) →ₗ[ZMod 2] Y :=
  exteriorPower.alternatingMapLinearEquiv H.alt

theorem Quadratic.eval (H : Quadratic F) (x y : V) :
    H.polar (bivector (ZMod 2) x y) = diff₂ F x y := by
  unfold polar bivector
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

def base (H : Quadratic F) := H.polar.range ⊔ (ZMod 2) ∙ (F 0)

theorem base_add (H : Quadratic F) (x y : V) :
    (base H).mkQ (F (x+y)) = (base H).mkQ (F x) + (base H).mkQ (F y) := by
  have A : diff₂ F x y ∈ base H :=
    Submodule.mem_sup_left ⟨_,H.eval x y⟩
  have B : F 0 ∈ base H :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have L := (base H).sub_mem A B
  rw [diff₂, add_sub_cancel_right, sub_sub, ← Submodule.ker_mkQ (base H),
    LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at L
  exact L

def affinePart (H : Quadratic F) : V →ₗ[ZMod 2] Y ⧸ (base H) where
  toFun x := (base H).mkQ (F x)
  map_add' := base_add H
  map_smul' := by
    intro c x
    rcases bit c with rfl|rfl
    · simp only [zero_smul, map_zero]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · simp

theorem dimension_affine [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) Y]
    (H : Quadratic F) (spans : Submodule.span (ZMod 2) (Set.range F) = ⊤) :
    finrank (ZMod 2) Y ≤ finrank (ZMod 2) H.polar.range + finrank (ZMod 2) V + 1 := by
  have E : (base H).mkQ.range = ⊤ :=
    LinearMap.range_eq_top.mpr (base H).mkQ_surjective
  have L : (affinePart H).range = ⊤ := by
    apply top_unique
    rw [← E, ← Submodule.map_top, ← spans, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨x,rfl⟩, rfl⟩
    exact ⟨x,rfl⟩
  have D := LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.mp L)
  have B := (base H).finrank_quotient_add_finrank
  have C : finrank (ZMod 2) ((ZMod 2) ∙ F 0) ≤ 1 := by
    by_cases h : F 0 = 0
    · rw [h, Submodule.span_zero_singleton, finrank_bot]
      omega
    · rw [finrank_span_singleton h]
  have S := Submodule.finrank_sup_add_finrank_inf_eq H.polar.range ((ZMod 2) ∙ F 0)
  change finrank (ZMod 2) (base H) + _ = _ at S
  omega

end FourierInference.Spread
