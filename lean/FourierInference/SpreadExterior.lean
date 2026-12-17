module

public import FourierInference.SpreadPair
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Exterior squares and linear tests on lines

The abstract contraction model is a linear image of the second exterior power.
The rank estimate therefore applies to the actual exterior square and to the
kernel of any linear map vanishing on the selected lines.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open scoped Classical

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

def alternatingWedge (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    V [⋀^Fin 2]→ₗ[K] (Dual K V →ₗ[K] V) where
  toFun f := wedge K (f 0) (f 1)
  map_update_add' := by
    intro _ f i a b
    ext g
    fin_cases i <;> simp [wedge_apply, add_smul, smul_add] <;> abel
  map_update_smul' := by
    intro _ f i a b
    ext g
    fin_cases i <;> simp [wedge_apply, smul_sub, smul_smul, mul_comm]
  map_eq_zero_of_eq' := by
    intro f i j h n
    have H : f 0 = f 1 := by
      fin_cases i <;> fin_cases j <;> first | exact h | exact h.symm | exact (n rfl).elim
    simp [H, wedge]

variable {Y : Type*} [AddCommGroup Y] [Module K Y]
  {a b : I → V} {s : Finset I} {w : I → ℝ}

/-- Standard decomposable bivectors, in the exterior power of mathlib. -/
def bivector (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (x y : V) : ⋀[K]^2 V := exteriorPower.ιMulti K 2 ![x,y]

/-- Every linear map that vanishes on the selected exterior products has
a kernel of dimension at least the rank in the contraction model. -/
theorem exterior_kernel [FiniteDimensional K V]
    (dim : ∀ i, finrank K (Submodule.span K ({a i, b i} : Set V)) = 2)
    (L : (⋀[K]^2 V) →ₗ[K] Y)
    (zero : ∀ i ∈ s, L (bivector K (a i) (b i)) = 0) :
    finrank K (plucker (fun i => pair K (a i) (b i) (dim i)) s) ≤ finrank K L.ker := by
  let T := exteriorPower.alternatingMapLinearEquiv (alternatingWedge K V)
  apply le_trans _ (Submodule.finrank_map_le T L.ker)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨bivector K (a i) (b i), zero i hi, ?_⟩
  unfold T bivector
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The weighted formulation in ordinary subspace coordinates. -/
def Loads (K : Type*) [Field K] {V I : Type*} [AddCommGroup V] [Module K V]
    (a b : I → V) (w : I → ℝ) (s : Finset I) : Prop :=
  ∀ z : V, z ≠ 0 → ∑ i ∈ s,
    (if z ∈ Submodule.span K ({a i,b i} : Set V) then w i else 0) ≤ 1

theorem ofLoads (dim : ∀ i, finrank K (Submodule.span K ({a i, b i} : Set V)) = 2)
    (nn : ∀ i ∈ s, 0 ≤ w i) (loads : Loads K a b w s) :
    Packing (fun i => pair K (a i) (b i) (dim i)) w s := by
  refine ⟨nn, fun z hz => ?_⟩
  apply le_trans _ (loads z hz)
  apply sum_le_sum
  intro i _
  simp [pair, wedge_range (dim i)]

theorem exterior_rank [FiniteDimensional K V] [Fintype K] [Fintype V]
    (dim : ∀ i, finrank K (Submodule.span K ({a i, b i} : Set V)) = 2)
    (nn : ∀ i ∈ s, 0 ≤ w i) (loads : Loads K a b w s) :
    (Real.log (1 + ((order K)^2-1)*(∑ i ∈ s, w i)) / (2 * Real.log (order K)))^2 ≤
      (finrank K (Submodule.span K
        ((fun i => bivector K (a i) (b i)) '' (s : Set I))) : ℝ) := by
  let U := Submodule.span K ((fun i => bivector K (a i) (b i)) '' (s : Set I))
  have Z (i) (hi : i ∈ s) : U.mkQ (bivector K (a i) (b i)) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  have B := exterior_kernel dim U.mkQ Z
  rw [Submodule.ker_mkQ] at B
  exact (fractional_rank (ofLoads dim nn loads)).trans (Nat.cast_le.mpr B)

end FourierInference.Spread
