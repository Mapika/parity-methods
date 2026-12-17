module

public import FourierInference.TwoQueryPrivate

/-!
# Local density and entropy bounds in the budgeted walk

A half-weight stay contribution is always present. The extra stay and
arrival intervals are disjoint. FullMass is the integral of the resulting
density on the part above the new deficit.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

namespace Geometry

def fullMass (D E F : ℝ) :=
  ((1-D) + min (1-D) F + max (1-E-F-D) 0) / 2

def fairInterval (D E : ℝ) := max (1-E-D) 0

theorem disjoint_ends {E F x : ℝ} (h : 0 ≤ E) (stay : 1 - F < x) :
    ¬ x ≤ 1 - E - F := by linarith

theorem full_loss {D E F : ℝ} (hE : 0 ≤ E) :
    0 ≤ 1 - D - fullMass D E F ∧ 1 - D - fullMass D E F ≤ E/2 := by
  unfold fullMass
  rcases le_total (1-D) F with h|h
  · rw [min_eq_left h,max_eq_right (by linarith : 1-E-F-D ≤ 0)]
    constructor <;> linarith
  · rw [min_eq_right h]
    rcases le_total (1-E-F-D) 0 with j|j
    · rw [max_eq_right j]
      constructor <;> linarith
    · rw [max_eq_left j]
      constructor <;> linarith

variable {V : Type*} (G : Geometry V)

theorem propagate {n : ℕ} {u v : V} (he : G.edge n u v)
    {ρ σ ρ' : ℝ} (hρ : ρ ≤ G.D n u / 2) (hσ : σ ≤ G.D n v / 2)
    (update : ρ' ≤ 1 - G.D (n+1) u -
      fullMass (G.D (n+1) u) (G.excess n u v) (G.excess n v u) + ρ + σ) :
    ρ' ≤ G.D (n+1) u / 2 := by
  have loss := (full_loss (D := G.D (n+1) u) (F := G.excess n v u)
    ((G.nonneg _ _ _).trans (G.high he))).2
  have eq : G.excess n u v = G.D (n+1) u - (G.D n u + G.D n v) := rfl
  linarith

/-- Count a terminal move that spends the last of the budget as a full
    binary choice. -/
theorem fair_charge {n : ℕ} {u v : V} (he : G.edge n u v)
    {ρ σ : ℝ} (hρ : ρ ≤ G.D n u / 2) (hσ : σ ≤ G.D n v / 2) :
    2 - 5/2 * G.charge n u v ≤
      fairInterval (G.D (n+1) v) (G.excess n v u) - ρ +
      (fairInterval (G.D (n+1) u) (G.excess n u v) - σ) := by
  have a : ∀ D E, 1-E-D ≤ fairInterval D E := fun D E => le_max_left _ _
  have b := a (G.D (n+1) v) (G.excess n v u)
  have c := a (G.D (n+1) u) (G.excess n u v)
  unfold excess at b c ⊢
  unfold charge
  linarith [G.pair_growth he,G.pair_growth (G.reverse _ _ _ he)]

end Geometry
end FourierInference.TwoQuery
