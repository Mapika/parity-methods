module

public import FourierInference.ColumnBound
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Adaptive queries and linear observations

A fixed random seed determines the addresses read and the answer. If another
word agrees on the read addresses, it follows the same path. This property
suffices even when queries are repeated or the procedure stops early.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

structure Strategy (I K : Type*) (r : ℕ := 3) where
  reads : (I → K) → Finset I
  answer : (I → K) → K
  bound : ∀ y, (reads y).card ≤ r
  stable : ∀ y z, (∀ i ∈ reads y, z i = y i) → reads z = reads y ∧ answer z = answer y

variable {G K I : Type*} [Field K] [AddCommGroup G] [Module K G] {v : I → G} {x : I}

/-- At most r positions avoiding the overwritten set determine the target. -/
def Determines (K : Type*) [Field K] [Module K G] (v : I → G) (x : I) (U : Finset I)
    (r : ℕ := 3) : Prop :=
  ∃ S : Finset I, S.card ≤ r ∧ Disjoint S U ∧ v x ∈ Submodule.span K (v '' (S : Set I))

theorem separate (K : Type*) [Field K] [Module K G] (v : I → G) (x : I) (S : Finset I)
    (h : v x ∉ Submodule.span K (v '' (S : Set I))) :
    ∃ f : G →ₗ[K] K, f (v x) = 1 ∧ ∀ i ∈ S, f (v i) = 0 := by
  obtain ⟨f, hx, hp⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨(f (v x))⁻¹ • f, ?_, ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx]
  · intro i hi
    have H : f (v i) = 0 := hp (Submodule.subset_span ⟨i, hi, rfl⟩)
    rw [LinearMap.smul_apply, H, smul_zero]

variable [DecidableEq I]

def overwritten (v : I → G) (U : Finset I) (f : G →ₗ[K] K) (i : I) : K :=
  if i ∈ U then 0 else f (v i)

theorem ambiguity {r : ℕ} (v : I → G) (x : I) (U : Finset I)
    (hn : ¬ Determines K v x U r) (D : Strategy I K r) (z : K) :
    ∃ e : (G →ₗ[K] K) ≃ (G →ₗ[K] K), ∀ f,
      D.answer (overwritten v U (e f)) = D.answer (overwritten v U f) ∧
        e f (v x) = f (v x) + z := by
  classical
  have H (Q : Finset I) : ∃ f : G →ₗ[K] K, Q.card ≤ r →
      f (v x) = 1 ∧ ∀ i ∈ Q \ U, f (v i) = 0 := by
    by_cases h : Q.card ≤ r
    · obtain ⟨f, hf⟩ := separate K v x (Q \ U) (fun hg =>
        hn ⟨Q \ U, (card_le_card sdiff_subset).trans h, sdiff_disjoint, hg⟩)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  let L (Q : Finset I) := Classical.choose (H Q)
  let Y := overwritten (K := K) v U
  let Q (f : G →ₗ[K] K) := D.reads (Y f)
  let shift (a : K) (f : G →ₗ[K] K) := f + a • L (Q f)
  have he (f : G →ₗ[K] K) : L (Q f) (v x) = 1 ∧ ∀ i ∈ Q f \ U, L (Q f) (v i) = 0 :=
    Classical.choose_spec (H (Q f)) (D.bound _)
  have same (a : K) (f : G →ₗ[K] K) :
      Q (shift a f) = Q f ∧ D.answer (Y (shift a f)) = D.answer (Y f) := by
    apply D.stable
    intro i hi
    by_cases h : i ∈ U
    · simp [Y, overwritten, h]
    · have h₀ := (he f).2 i (mem_sdiff.mpr ⟨hi, h⟩)
      simp [Y, overwritten, h, shift, h₀]
  have rev (a : K) (f : G →ₗ[K] K) : shift (-a) (shift a f) = f := by
    change shift a f + (-a) • L (Q (shift a f)) = f
    rw [(same a f).1]
    unfold shift
    apply LinearMap.ext
    intro w
    simp [smul_eq_mul]
  let e : (G →ₗ[K] K) ≃ (G →ₗ[K] K) :=
    ⟨shift z, shift (-z), rev z, fun f => by simpa only [neg_neg] using rev (-z) f⟩
  refine ⟨e, fun f => ⟨(same z f).2, ?_⟩⟩
  change (f + z • L (Q f)) (v x) = _
  rw [LinearMap.add_apply, LinearMap.smul_apply, (he f).1, smul_eq_mul, mul_one]

end FourierInference.Column
