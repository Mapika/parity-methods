module

public import FourierInference.SpreadTheorem

/-!
# Plücker vectors from pairs of generators

Construct the alternating rank-two maps directly from a spanning pair. No
choice of a scalar normalization for the pair is needed.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open scoped Classical

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

def wedge (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (x y : V) : Dual K V →ₗ[K] V :=
  ((Dual.eval K V) x).smulRight y - ((Dual.eval K V) y).smulRight x

theorem wedge_apply (K : Type*) [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] (x y : V) (f : Dual K V) :
    wedge K x y f = f x • y - f y • x := rfl

theorem outside (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {x y : V} (h : finrank K (Submodule.span K ({x,y} : Set V)) = 2) :
    y ∉ K ∙ x := by
  intro hy
  have E : Submodule.span K ({x,y} : Set V) = K ∙ x := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (by simp))
    rintro z (rfl | e)
    · exact Submodule.mem_span_singleton_self _
    · rw [Set.mem_singleton_iff] at e
      exact e.symm ▸ hy
  rw [E] at h
  by_cases hx : x = 0
  · subst x
    rw [Submodule.span_zero_singleton, finrank_bot] at h
    omega
  · rw [finrank_span_singleton hx] at h
    omega

theorem wedge_member {x y : V} (h : y ∉ K ∙ x) :
    x ∈ (wedge K x y).range := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at h
  push Not at h
  obtain ⟨f,hf,H⟩ := h
  have Z := (Submodule.mem_dualAnnihilator f).mp hf x (Submodule.mem_span_singleton_self _)
  apply ((wedge K x y).range.smul_mem_iff H).mp
  have C := (wedge K x y).mem_range_self f
  simpa [wedge_apply, Z] using C

theorem wedge_range {x y : V} (h : finrank K (Submodule.span K ({x,y} : Set V)) = 2) :
    (wedge K x y).range = Submodule.span K ({x,y} : Set V) := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    rw [wedge_apply]
    apply Submodule.sub_mem <;> apply Submodule.smul_mem <;> apply Submodule.subset_span <;> simp
  · have hx := wedge_member (outside K h)
    have hy := wedge_member (outside K (x := y) (y := x) (by rwa [Set.pair_comm]))
    have E : wedge K y x = -wedge K x y := by unfold wedge; abel
    rw [E, LinearMap.range_neg] at hy
    apply Submodule.span_le.mpr
    simp [Set.insert_subset_iff, hx, hy]

/-- The projective line on two independent generators. -/
def pair (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (x y : V) (h : finrank K (Submodule.span K ({x,y} : Set V)) = 2) : Line K V where
  p := wedge K x y
  dim := by rw [wedge_range h]; exact h
  skew := by
    intro f g
    simp only [wedge_apply, map_sub, map_smul, smul_eq_mul]
    ring
  alt := by
    intro f
    simp only [wedge_apply, map_sub, map_smul, smul_eq_mul]
    ring

end FourierInference.Spread
