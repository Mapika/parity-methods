module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A cut of a family of projective lines

Plücker vectors are represented by contraction maps from the dual space.
The alternating rank-two formulation applies in characteristic two as well.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

/-- An alternating bivector of rank two. Its image is the projective line. -/
structure Line (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  p : Dual K V →ₗ[K] V
  dim : finrank K p.range = 2
  skew : ∀ h g : Dual K V, h (p g) = -g (p h)
  alt : ∀ h : Dual K V, h (p h) = 0

open scoped Classical

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]


theorem Line.annihilator (E : Line K V) (h : Dual K V) :
    h ∈ E.p.range.dualAnnihilator ↔ E.p h = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro H
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro g
    rw [E.skew, H _ (LinearMap.mem_range.mpr ⟨g, rfl⟩), neg_zero]
  · rintro e _ ⟨g,rfl⟩
    rw [E.skew, e, map_zero, neg_zero]

/-- Every plane cut by h is contained in a member of the pencil when g
annihilates the corresponding intersection direction. -/
theorem Line.pencil [FiniteDimensional K V] (E : Line K V) {g h : Dual K V} (hh : E.p h ≠ 0)
    (hg : g (E.p h) = 0) : ∃ c : K, E.p (g - c • h) = 0 := by
  let B := E.p.range ⊓ h.ker
  have H : B < E.p.range := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro L
    exact hh ((E.annihilator h).mp ((Submodule.mem_dualAnnihilator h).mpr
      (fun z hz => (L hz).2)))
  have S : K ∙ (E.p h) ≤ B := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨h, rfl⟩, E.alt h⟩
  have Bdim := Submodule.finrank_lt_finrank_of_lt H
  rw [E.dim] at Bdim
  have D := Submodule.finrank_mono S
  have F := finrank_span_singleton (K := K) hh
  have eq := Submodule.eq_of_le_of_finrank_eq S (by omega)
  have L : E.p g ∈ B := by
    refine ⟨⟨g,rfl⟩, ?_⟩
    change h (E.p g) = 0
    rw [E.skew, hg, neg_zero]
  rw [← eq, Submodule.mem_span_singleton] at L
  obtain ⟨c, hc⟩ := L
  exact ⟨c, by rw [map_sub, map_smul, hc, sub_self]⟩

/-- The subspace spanned by the underlying two-dimensional spaces. -/
def space (P : I → Line K V) (s : Finset I) : Subspace K V :=
  ⨆ i ∈ s, (P i).p.range

/-- Linear span of the Plücker vectors. -/
def plucker (P : I → Line K V) (s : Finset I) : Subspace K (Dual K V →ₗ[K] V) :=
  Submodule.span K ((fun i => (P i).p) '' (s : Set I))

def inner (P : I → Line K V) (s : Finset I) (h : Dual K V) : Finset I :=
  s.filter (fun i => (P i).p h = 0)

def contracted (P : I → Line K V) (s : Finset I) (h : Dual K V) :
    plucker P s →ₗ[K] V :=
  (LinearMap.applyₗ h).domRestrict (plucker P s)

variable {P : I → Line K V} {s : Finset I} {h : Dual K V} {i : I}

theorem line_le (P : I → Line K V) (hi : i ∈ s) : (P i).p.range ≤ space P s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem mem_plucker (P : I → Line K V) (hi : i ∈ s) : (P i).p ∈ plucker P s :=
  Submodule.subset_span ⟨i,hi,rfl⟩

theorem mem_contracted (h : Dual K V) (P : I → Line K V) (hi : i ∈ s) :
    (P i).p h ∈ (contracted P s h).range :=
  ⟨⟨(P i).p, mem_plucker P hi⟩, rfl⟩

theorem proper_iff : h ∈ (space P s).dualAnnihilator ↔ ∀ i ∈ s, (P i).p h = 0 := by
  have eq : h ∈ (space P s).dualAnnihilator ↔ space P s ≤ h.ker :=
    Submodule.mem_dualAnnihilator h
  rw [eq]
  simp only [space, iSup_le_iff]
  constructor
  · intro H j hj
    exact ((P j).annihilator h).mp ((Submodule.mem_dualAnnihilator h).mpr (H j hj))
  · intro H j hj
    exact (Submodule.mem_dualAnnihilator h).mp (((P j).annihilator h).mpr (H j hj))

variable [FiniteDimensional K V]

theorem cut_positive (h0 : h ∉ (space P s).dualAnnihilator) :
    1 ≤ finrank K (contracted P s h).range := by
  by_contra! h1
  have e := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp h1)
  apply h0
  rw [proper_iff]
  intro j hj
  have H := mem_contracted h P hj
  rwa [e, Submodule.mem_bot] at H

/-- The interior rank and the dimension of the directions fit in the
original rank by rank-nullity. -/
theorem cut_rank (P : I → Line K V) (s : Finset I) (h : Dual K V) :
    finrank K (plucker P (inner P s h)) + finrank K (contracted P s h).range ≤
      finrank K (plucker P s) := by
  have L : plucker P (inner P s h) ≤
      (contracted P s h).ker.map (plucker P s).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨a,b⟩ := mem_filter.mp hj
    exact ⟨⟨_,mem_plucker P a⟩,b,rfl⟩
  have G := Submodule.finrank_mono L
  rw [Submodule.finrank_map_subtype_eq] at G
  have := (contracted P s h).finrank_range_add_finrank_ker
  omega

/-- If the directions fail to span the hyperplane in the support, the pencil
can be chosen with every normal nonzero on the support. -/
theorem second_normal (h0 : h ∉ (space P s).dualAnnihilator)
    (lt : finrank K (contracted P s h).range + 1 < finrank K (space P s)) :
    ∃ g : Dual K V, (∀ i ∈ s, g ((P i).p h) = 0) ∧
      ∀ c : K, g - c • h ∉ (space P s).dualAnnihilator := by
  let D := (contracted P s h).range
  let N := (space P s).dualAnnihilator
  have hn : h ≠ 0 := by
    rintro rfl
    exact h0 (Submodule.zero_mem _)
  have L : ¬ D.dualAnnihilator ≤ N ⊔ K ∙ h := by
    intro e
    have H := Submodule.finrank_mono e
    have d := Subspace.finrank_add_finrank_dualAnnihilator_eq D
    have u := Subspace.finrank_add_finrank_dualAnnihilator_eq (space P s)
    have l := Submodule.finrank_sup_add_finrank_inf_eq N (K ∙ h)
    rw [finrank_span_singleton hn] at l
    change finrank K D + 1 < _ at lt
    change _ + finrank K N = _ at u
    omega
  obtain ⟨g,hg,e⟩ := IsConcreteLE.not_le_iff_exists.mp L
  refine ⟨g,fun j hj => (Submodule.mem_dualAnnihilator g).mp hg _
    (mem_contracted h P hj),fun c hc => e ?_⟩
  exact Submodule.mem_sup.mpr ⟨g-c • h, hc, c • h,
    Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩

end FourierInference.Spread
