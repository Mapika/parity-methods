module

public import FourierInference.ColumnField

/-!
# Disjoint linear repairs of size at most three

The first slot of each repair is occupied. Every other slot whose
coefficient vanishes gets its own dummy label.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I K : Type*} [Field K] [AddCommGroup G] [Module K G] {m : ℕ}

abbrev Slot (m : ℕ) := Fin m × Fin 3

structure Repairs (K : Type*) [Field K] [Module K G] (v : I → G) (x : I) (m : ℕ) where
  pos : Slot m → I
  coef : Slot m → K
  first : ∀ j, coef (j, 0) ≠ 0
  distinct : ∀ i j, coef i ≠ 0 → coef j ≠ 0 → pos i = pos j → i = j
  equation : ∀ j, v x = ∑ t, coef (j, t) • v (pos (j, t))

namespace Repairs

variable {v : I → G} {x : I} (B : Repairs K v x m) (pad : (Fin m × Fin 2) ↪ I)

def spare (i : Slot m) : I :=
  if h : i.2 = 0 then B.pos i else pad (i.1, i.2.pred h)

theorem later {i : Slot m} (h : B.coef i = 0) : i.2 ≠ 0 := by
  intro hi
  exact B.first i.1 (by rwa [← hi])

theorem spare_inj {i j : Slot m} (hi : B.coef i = 0) (hj : B.coef j = 0)
    (h : B.spare pad i = B.spare pad j) : i = j := by
  rw [spare, spare, dite_eq_right (B.later hi), dite_eq_right (B.later hj)] at h
  have H := pad.injective h
  have h₁ := congrArg Prod.fst H
  have h₂ := congrArg Prod.snd H
  exact Prod.ext h₁ ((Fin.pred_inj (ha := B.later hi) (hb := B.later hj)).mp h₂)

variable [DecidableEq K] (a : Kˣ)

def label (i : Slot m) := put (B.pos i) (B.spare pad i) ((a : K) * B.coef i)

theorem label_inj : Function.Injective (B.label pad a) := by
  intro i j h
  by_cases hi : B.coef i = 0
  · by_cases hj : B.coef j = 0
    · simp [label, put, hi, hj, dummy] at h
      exact B.spare_inj pad hi hj h
    · simp [label, put, hi, hj, dummy] at h
  · by_cases hj : B.coef j = 0
    · simp [label, put, hi, hj, dummy] at h
    · have h' := congrArg Prod.fst h
      simp [label, put, hi, hj] at h'
      exact B.distinct i j hi hj h'

def cycles : Cycles (copies K v) (Sum.inl x, a) (Slot m) :=
  disjoint ⟨B.label pad a, B.label_inj pad a⟩ (by
    intro j
    change (a : K) • v x = ∑ t, copies K v (B.label pad a (j, t))
    rw [B.equation j, Finset.smul_sum]
    simp only [label, put_value, mul_smul])

end Repairs

end FourierInference.Column
