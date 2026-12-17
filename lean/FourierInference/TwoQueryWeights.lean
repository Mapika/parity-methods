module

public import FourierInference.TwoQueryPool

/-!
# Weighted events on a finite sample space

The same finite law can describe input words or conditional labels.
An observation can be absent, represented by an empty test set.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {Ω A H : Type*} [Fintype Ω]

structure Law (Ω : Type*) [Fintype Ω] where
  wt : Ω → ℝ
  nn : ∀ x, 0 ≤ wt x
  total : ∑ x, wt x = 1

namespace Law

variable (p : Law Ω)

def mass (E : Finset Ω) := ∑ x ∈ E, p.wt x

theorem mass_nn (E : Finset Ω) : 0 ≤ p.mass E :=
  sum_nonneg fun x _ => p.nn x

theorem mass_univ : p.mass univ = 1 := p.total

theorem mass_le {E B : Finset Ω} (h : E ⊆ B) : p.mass E ≤ p.mass B :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => p.nn x

theorem union_bound {ι : Type*} (I : Finset ι) (events : ι → Finset Ω)
    (E : Finset Ω) (h : ∀ x ∈ E, ∃ i ∈ I, x ∈ events i) :
    p.mass E ≤ ∑ i ∈ I, p.mass (events i) := by
  classical
  calc
    _ ≤ ∑ x ∈ E, ∑ i ∈ I, if x ∈ events i then p.wt x else 0 := by
      refine sum_le_sum ?_
      intro x hx
      obtain ⟨i, hi, he⟩ := h x hx
      calc
        _ = if x ∈ events i then p.wt x else 0 := by simp [he]
        _ ≤ _ := single_le_sum (f := fun j => if x ∈ events j then p.wt x else 0)
          (fun j _ => by split <;> simp [p.nn]) hi
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro i _
      rw [← sum_filter]
      exact p.mass_le fun _ h => (mem_filter.mp h).2

theorem cover_bound {ι : Type*} (I : Finset ι) (events : ι → Finset Ω)
    (E : Finset Ω) (h : ∀ x ∈ E, ∃ i ∈ I, x ∈ events i)
    {r : ℝ} (hr : ∀ i ∈ I, p.mass (events i) ≤ r) : p.mass E ≤ I.card * r := by
  refine (p.union_bound I events E h).trans ?_
  simpa using sum_le_sum hr

variable [DecidableEq H] [Fintype H] [DecidableEq A]

/-- Every sample point has a history known just before this test.
    If no such step exists, use a separate history with empty test set. -/
theorem conditional_test (key : Ω → H) (seen : Ω → A) (guess : H → Finset A)
    {E : Finset Ω} (past : ∀ x ∈ E, ∀ y, key y = key x → y ∈ E)
    {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (few : ∀ h, ((guess h).card : ℝ) ≤ c)
    (rare : ∀ h, ∀ a ∈ guess h,
      p.mass (univ.filter fun x => key x = h ∧ seen x = a) ≤
      s * p.mass (univ.filter fun x => key x = h)) :
    p.mass (E.filter fun x => seen x ∈ guess (key x)) ≤ c * s * p.mass E := by
  classical
  let B := E.filter fun x => seen x ∈ guess (key x)
  change p.mass B ≤ _
  unfold mass
  rw [← sum_fiberwise B key, ← sum_fiberwise E key, mul_sum]
  refine sum_le_sum ?_
  intro h _
  let D := E.filter fun x => key x = h
  by_cases hn : D.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨he,hkey⟩ := mem_filter.mp hx
    have same : univ.filter (fun y => key y = h) = D := by
      ext y
      simp only [D, mem_filter, mem_univ, true_and, iff_and_self]
      exact fun heq => past x he y (heq.trans hkey.symm)
    have hcov : ∀ y ∈ B.filter (fun y => key y = h),
        ∃ a ∈ guess h, y ∈ univ.filter fun z => key z = h ∧ seen z = a := by
      intro y hy
      obtain ⟨hb,hh⟩ := mem_filter.mp hy
      exact ⟨seen y, hh ▸ (mem_filter.mp hb).2, mem_filter.mpr ⟨mem_univ _,hh,rfl⟩⟩
    refine (p.cover_bound (guess h)
      (fun a => univ.filter fun z => key z = h ∧ seen z = a) _ hcov (rare h)).trans ?_
    rw [same, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (few h) hs) (p.mass_nn D)
  · have empty : B.filter (fun y => key y = h) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun y hy => hn
        ⟨y,mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩⟩
    rw [empty, sum_empty]
    exact mul_nonneg (mul_nonneg hc hs) (p.mass_nn D)

end Law
end FourierInference.TwoQuery
