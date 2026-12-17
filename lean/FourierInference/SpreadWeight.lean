module

public import FourierInference.SpreadLine

/-!
# Fractional packings and capacity

Double counting nonzero vectors bounds both total weight and crossing weight.
No integral matching is required.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open scoped Classical

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The load of every nonzero vector is at most one. -/
structure Packing (P : I → Line K V) (w : I → ℝ) (s : Finset I) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ w i
  load : ∀ z : V, z ≠ 0 → ∑ i ∈ s, (if z ∈ (P i).p.range then w i else 0) ≤ 1

variable {P : I → Line K V} {w : I → ℝ} {s t : Finset I}

theorem Packing.subset (H : Packing P w s) (ht : t ⊆ s) : Packing P w t := by
  refine ⟨fun i hi => H.nonneg i (ht hi),fun z hz => ?_⟩
  apply le_trans _ (H.load z hz)
  exact sum_le_sum_of_subset_of_nonneg ht fun i hi _ => by
    split
    · exact H.nonneg i hi
    · exact le_rfl

/-- The order of the field as a real number. -/
def order (K : Type*) [Fintype K] : ℝ := Fintype.card K

variable [Fintype K]

theorem order_ge (K : Type*) [Field K] [Fintype K] : 2 ≤ order K := by
  have H := Fintype.one_lt_card (α := K)
  unfold order
  exact_mod_cast (show 2 ≤ Fintype.card K by omega)

theorem order_split (K : Type*) [Field K] [Fintype K] :
    order K = 2 ∨ 3 ≤ order K := by
  have H := Fintype.one_lt_card (α := K)
  unfold order
  rcases (show Fintype.card K = 2 ∨ 3 ≤ Fintype.card K by omega) with e | e
  · exact .inl (by exact_mod_cast e)
  · exact .inr (by exact_mod_cast e)

variable [Fintype V]

theorem mass_subspace (A : Subspace K V) (a : ℝ) :
    ∑ z : V, (if z ∈ A then a else 0) = (order K)^finrank K A * a := by
  have C : #{z | z ∈ A} = (Fintype.card K)^finrank K A := by
    rw [← Fintype.card_subtype]
    exact Module.card_eq_pow_finrank (K := K) (V := A)
  rw [← sum_filter, sum_const, C, nsmul_eq_mul, Nat.cast_pow]
  rfl

theorem mass_nonzero (A : Subspace K V) (a : ℝ) :
    ∑ z : V, (if z ≠ 0 ∧ z ∈ A then a else 0) =
      ((order K)^finrank K A - 1) * a := by
  rw [sub_mul, one_mul, ← mass_subspace]
  suffices H : (∑ z : V, (if z ≠ 0 ∧ z ∈ A then a else 0)) =
      (∑ z : V, (if z ∈ A then a else 0)) - ∑ z : V, (if z = 0 then a else 0) by
    simpa using H
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases e : z = 0
  · simp [e]
  · simp [e]

/-- Count a chosen subspace of each line inside an ambient subspace. -/
theorem capacity (H : Packing P w s) (A : I → Subspace K V) (B : Subspace K V)
    (hin : ∀ i ∈ s, A i ≤ (P i).p.range)
    (hout : ∀ i ∈ s, A i ≤ B) :
    ∑ i ∈ s, ((order K)^finrank K (A i) - 1)*w i ≤ (order K)^finrank K B - 1 := by
  conv_rhs => rw [← mul_one ((order K)^finrank K B - 1), ← mass_nonzero]
  simp_rw [← mass_nonzero]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  split
  · next h =>
      apply le_trans _ (H.load z h.1)
      apply sum_le_sum
      intro i hi
      split
      · next h => rw [ite_eq_left (hin i hi h.2)]
      · split
        · exact H.nonneg i hi
        · exact le_rfl
  · next h =>
      apply le_of_eq
      apply sum_eq_zero
      exact fun i hi => ite_eq_right fun e => h ⟨e.1,hout i hi e.2⟩

theorem total_capacity (H : Packing P w s) :
    1+((order K)^2-1)*(∑ i ∈ s, w i) ≤ (order K)^finrank K (space P s) := by
  have A := capacity H (fun i => (P i).p.range) (space P s)
    (fun _ _ => le_rfl) (fun _ hi => line_le P hi)
  simp_rw [Line.dim, ← mul_sum] at A
  linarith

theorem crossing_capacity (H : Packing P w s) (h : Dual K V) :
    (order K-1)*((∑ i ∈ s, w i) - ∑ i ∈ inner P s h, w i) ≤
      (order K)^finrank K (contracted P s h).range - 1 := by
  let t := s.filter (fun i => (P i).p h ≠ 0)
  have ht : t ⊆ s := filter_subset _ _
  have E : (∑ i ∈ s, w i) = (∑ i ∈ inner P s h, w i) + ∑ i ∈ t, w i :=
    (sum_filter_add_sum_filter_not s (fun i => (P i).p h = 0) w).symm
  have C := capacity (H.subset ht) (fun i => K ∙ (P i).p h) (contracted P s h).range
    (fun _ _ => by rw [Submodule.span_singleton_le_iff_mem]; exact ⟨h,rfl⟩)
    (fun _ hi => by rw [Submodule.span_singleton_le_iff_mem]; exact mem_contracted h P (ht hi))
  rw [E, add_sub_cancel_left, mul_sum]
  apply le_trans _ C
  apply sum_le_sum
  intro i hi
  rw [finrank_span_singleton (K := K) (show (P i).p h ≠ 0 from (mem_filter.mp hi).2),
    pow_one]

end FourierInference.Spread
