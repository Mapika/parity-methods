module

public import FourierInference.ColumnRepair

/-!
# The finite-field covering and size bounds

All numerical hypotheses are integer inequalities. The input is a spanning
family and disjoint linear repairs of at most three positions per nonzero column.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I K : Type*} [Field K] [AddCommGroup G] [Module K G] {m a b h : ℕ}
variable [Fintype I] [Fintype K] {v : I → G}

def alphabet (I K : Type*) [Fintype I] [Fintype K] :=
  2 * Fintype.card I * (Fintype.card K - 1)

section
variable [DecidableEq K] [DecidableEq I]

def dummyList (I K : Type*) [Field K] : I ↪ Labels I K where
  toFun := dummy K
  inj' := by intro i j h; simpa [dummy] using h

theorem repairs_for_label
    (rep : ∀ i, v i ≠ 0 → Nonempty (Repairs K v i m))
    (hm : 2 * m ≤ Fintype.card I) (hn : a ≤ Fintype.card I) (ha : a ≤ 3 * m)
    (x : Labels I K) :
    ∃ T : Triples (copies K v) x, a / (Fintype.card (Labels I K) : ℝ) ≤ T.density := by
  by_cases hx : copies K v x = 0
  · let C := zeros (dummyList I K) hx (dummy_zero K v)
    refine ⟨C.triples, ?_⟩
    rw [C.density]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  rcases x with ⟨i | i, c⟩
  · have hi : v i ≠ 0 := fun h => hx (by simp [copies, h])
    obtain ⟨B⟩ := rep i hi
    have hc : Fintype.card (Fin m × Fin 2) ≤ Fintype.card I := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
      exact hm
    obtain ⟨pad⟩ := Function.Embedding.nonempty_of_card_le hc
    let C := B.cycles pad c
    refine ⟨C.triples, ?_⟩
    rw [C.density]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H : a ≤ Fintype.card (Slot m) := by
      unfold Slot
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
      exact ha
    exact_mod_cast H
  · exact (hx (by simp [copies])).elim

end

variable [Fintype G] [Nonempty I]

/-- Every group element is a linear combination of at most 16 b (32 + h)
columns, and the same number gives a simultaneous binomial size bound. -/
theorem finite_field (hs : Spans K v)
    (rep : ∀ i, v i ≠ 0 → Nonempty (Repairs K v i m))
    (hm : 2 * m ≤ Fintype.card I) (hn : a ≤ Fintype.card I)
    (ha₀ : 0 < a) (ha : a ≤ 3 * m)
    (hb : 4 * alphabet I K ≤ a * b) (hh : a ≤ 2 ^ h) :
    (∀ g, Expression K v g (16 * (b * (32 + h)))) ∧
    Fintype.card G ≤ (alphabet I K + 16 * (b * (32 + h)) - 1).choose (16 * (b * (32 + h))) := by
  classical
  let N := Fintype.card (Labels I K)
  have he : N = alphabet I K := labels_card I K
  let δ : ℝ := a / (N : ℝ)
  have hp : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : 4 ≤ δ * b := by
    unfold δ
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    rw [← he] at hb
    exact_mod_cast hb
  have h₂ : δ * (N : ℝ) ≤ 2 ^ h := by
    unfold δ
    rw [div_mul_cancel₀ _ hp.ne']
    exact_mod_cast hh
  have H := repairs_for_label rep hm hn ha
  let T (x : Labels I K) := Classical.choose (H x)
  have hT (x : Labels I K) : δ ≤ (T x).density := Classical.choose_spec (H x)
  let i : I := Classical.arbitrary I
  have hz := dummy_zero K v i
  have gen := copies_generate hs
  have B := covering gen (reflection K v) T hd hT h₁ h₂ hz (closed_double K v)
  refine ⟨fun g => unpad gen (B g), ?_⟩
  rw [← he]
  exact volume gen hz B

end FourierInference.Column
