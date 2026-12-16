module

public import FourierInference.Incidence
public import FourierInference.Rational
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.LinearCombination

/-!
# An obstruction for every presentation of the affine benchmark

Incidence labels are (slope, intercept, abscissa). All choices of the omitted
bit at each endpoint are allowed. No assumption about the random seed, row
order, or independence of the replacement checks is needed.
-/

open Finset

@[expose] public section

namespace FourierInference.Checks.Affine

section Geometry

variable {K : Type*} [Field K]

def point (e : K × K × K) : K × K := (e.2.2, e.1 * e.2.2 + e.2.1)

def line (e : K × K × K) : K × K := (e.1, e.2.1)

/-- Distinct affine lines cannot agree at two different abscissae. -/
theorem affine_noSquares : NoSquares (point (K := K)) line := by
  constructor
  · rintro ⟨s,b,x⟩ ⟨t,c,y⟩ hp hl
    simp only [point, line, Prod.mk.injEq] at hp hl ⊢
    exact ⟨hl.1, hl.2, hp.1⟩
  · rintro ⟨s,b,x⟩ ⟨t,c,y⟩ ⟨s',b',x'⟩ ⟨t',c',y'⟩ hab hcd hac hbd
    simp only [point, line, Prod.mk.injEq] at hab hcd hac hbd ⊢
    obtain ⟨rfl, rfl⟩ := hac
    obtain ⟨rfl, rfl⟩ := hbd
    obtain ⟨rfl, h₁⟩ := hab
    obtain ⟨rfl, h₂⟩ := hcd
    have he : (s - t) * (x - x') = 0 := by linear_combination h₁ - h₂
    rcases mul_eq_zero.mp he with h | h
    · have hst := sub_eq_zero.mp h
      rw [hst] at h₁
      exact .inr ⟨hst, add_left_cancel h₁⟩
    · simp [sub_eq_zero.mp h]

end Geometry

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev Vertex := (F × F) ⊕ (F × F)
abbrev Edge := F × F × F
abbrev Bit := Vertex × Fin 3

def ends : Edge → Finset Vertex := endpoints point line

/-- All but the omitted coordinate at each of the two ends of an incidence. -/
def shared (omitBit : Edge → Vertex → Fin 3) (e : Edge) : Finset Bit :=
  (ends e ×ˢ univ).filter (fun h => h.2 ≠ omitBit e h.1)

theorem ends_card (e : Edge) : (ends e).card = 2 := by
  unfold ends endpoints
  exact card_pair (by simp)

theorem uses_pairs (omitBit : Edge → Vertex → Fin 3) : UsesPairs ends (shared omitBit) := by
  constructor
  · intro e h hh
    exact (mem_product.mp (mem_filter.mp hh).1).1
  · intro e v hv
    have he : ((shared omitBit e).filter fun h => h.1 = v) =
        {v} ×ˢ (univ.erase (omitBit e v)) := by
      ext ⟨w, k⟩
      by_cases hw : w = v
      · simp [shared, hw, hv]
      · simp [shared, hw, Ne.symm hw]
    rw [he, card_product, card_singleton, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]

theorem four_unique (omitBit : Edge → Vertex → Fin 3) : FourUnique (shared omitBit) 6 := by
  exact (uses_pairs omitBit).fourUnique ends_card fun _ h h' =>
    (affine_noSquares (K := F)).expansion h h'

/-- For *every* binary system with this kernel on these coordinates, the
squared denominator in the comparison radius is at least 180. -/
theorem all_presentations {I : Type*} {B : Finset I} {P : I → Finset Bit}
    {T : I → Finset Edge} {r c : ℕ} (omitBit : Edge → Vertex → Fin 3)
    (h : Represents (shared omitBit) B P T)
    (hw : ∀ i ∈ B, (T i).card + (P i).card ≤ r)
    (hc : ∀ a, (B.filter fun i => a ∈ P i).card ≤ c)
    (hc' : ∀ e, (B.filter fun i => e ∈ T i).card ≤ c) :
    180 ≤ r ^ 2 * c := by
  apply h.affine_bound (four_unique omitBit) _ _ hw hc hc'
  · simp [Edge, F, Fintype.card_prod, ZMod.card]
  · simp [Bit, Vertex, F, Fintype.card_prod, Fintype.card_sum, ZMod.card]

/-- The comparison radius is below 0.034287 on every equivalent presentation. -/
theorem comparison_lt {r c : ℕ} (h : 180 ≤ r ^ 2 * c) :
    (46 : ℝ) / 100 / (r * Real.sqrt c) < 34287 / 1000000 := by
  have he : (180 : ℝ) ≤ ((r : ℝ) * Real.sqrt c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast h
  have hn : 0 ≤ (r : ℝ) * Real.sqrt c := by positivity
  have hl : 134163 / 10000 < (r : ℝ) * Real.sqrt c := by nlinarith
  rw [div_lt_iff₀ (by linarith : 0 < (r : ℝ) * Real.sqrt c)]
  linarith

/-- Transpose the original checks to the column format of the enumerator. -/
def columns (omitBit : Edge → Vertex → Fin 3) : Bit ⊕ Edge → Finset Edge
  | .inl h => univ.filter (fun e => h ∈ shared omitBit e)
  | .inr e => {e}

theorem width (omitBit : Edge → Vertex → Fin 3) (e : Edge) :
    rowWeight (columns omitBit) univ e = 5 := by
  have he : univ.filter (fun j => e ∈ columns omitBit j) =
      (shared omitBit e).disjSum {e} := by
    ext j
    rw [mem_filter]
    cases j <;> simp [columns, eq_comm]
  rw [rowWeight, he, card_disjSum, (uses_pairs omitBit).card (ends_card e), card_singleton]

/-- At scale q = 187/1000 every base activity is at most 37/187.
The rational recurrence certifies this common disk even at the upper endpoint. -/
theorem common_disk : (37 : ℝ) / 187 ≤ radius 5 := by
  have h : checkAngles (List.replicate (5 - 1) (37/187)) = some (232478400/234367439) :=
    by decide +kernel
  have hx := radius_of_check (by decide : 2 ≤ 5) (by norm_num) h
  push_cast at hx
  exact hx

theorem nonzero (omitBit : Edge → Vertex → Fin 3) {z : Bit ⊕ Edge → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ 37 / 187) :
    weightEnumerator (columns omitBit) z univ ≠ 0 :=
  weightEnumerator_closed (by decide : 3 ≤ 5) (fun e => (width omitBit e).le)
    fun j _ => (hz j).trans common_disk

end FourierInference.Checks.Affine
