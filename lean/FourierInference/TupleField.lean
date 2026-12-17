module

public import FourierInference.TupleScale
public import FourierInference.ColumnTheorem

/-!
# Turning local spans into tuples

Use one dummy coordinate per seed. Repetition within a tuple is allowed.
For each slot, the map from seeds to labels is injective.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

variable {G K I E : Type*} [AddCommGroup G] {v : I → G} {x : I} {h m r : ℕ}

theorem divide [Fintype I] [DecidableEq I] [Fintype E] (R : Reflection v)
    (A : E → Fin (h+h+1) → I) (hi : ∀ j, Function.Injective fun e => A e j)
    (hs : ∀ e, v x = ∑ j, v (A e j)) :
    ∃ T : Batch v x h E, T.Balanced (Fintype.card I / (Fintype.card E : ℝ)) := by
  let L (e : E) (i : Fin h) := R.perm (A e (Fin.castAdd h i).succ)
  let U (e : E) (i : Fin h) := A e (Fin.natAdd h i).succ
  have H (e : E) : v x + total v (L e) = v (A e 0) + total v (U e) := by
    rw [hs e, Fin.sum_univ_succ, Fin.sum_univ_add]
    simp only [total, L, U, R.neg, sum_neg_distrib]
    abel
  refine ⟨⟨L, U, fun e => A e 0, H⟩, ?_, ?_, ?_⟩
  · exact inj_spread L fun i => R.perm.injective.comp (hi _)
  · exact inj_spread U fun i => hi _
  · exact inj_spread A hi 0

variable [Field K] [DecidableEq K] [Module K G] {a : ℕ}

theorem fill [NeZero r] (F : Family K v x m r) (pad : Fin m ↪ I)
    (c : Kˣ) (hx : v x ≠ 0) :
    ∃ A : Fin m → Fin r → Labels I K, (∀ j, Function.Injective fun e => A e j) ∧
      ∀ e, (c : K) • v x = ∑ j, copies K v (A e j) := by
  let Q (i : Fin m) : Row K v x (F.S i) r :=
    Classical.choice (slots hx (F.small i) (F.spans i))
  let A (i : Fin m) (j : Fin r) :=
    put ((Q i).pos j) (pad i) ((c : K) * (Q i).coef j)
  refine ⟨A, ?_, ?_⟩
  · intro j i l H
    change put _ _ _ = put _ _ _ at H
    by_cases h0 : (Q i).coef j = 0
    · by_cases h1 : (Q l).coef j = 0
      · simp [put, dummy, h0, h1] at H
        exact H
      · simp [put, dummy, h0, h1] at H
    · by_cases h1 : (Q l).coef j = 0
      · simp [put, dummy, h0, h1] at H
      · have he : (Q i).pos j = (Q l).pos j := by
          have hp := congrArg Prod.fst H
          simpa [put, h0, h1] using hp
        exact F.unique i l _ ((Q i).occupies j h0) (he.symm ▸ (Q l).occupies j h1)
  · intro e
    rw [(Q e).equation, Finset.smul_sum]
    simp only [A, put_value, mul_smul]

variable [Fintype K] [Fintype I] [DecidableEq I] [Fintype G]

theorem make_batch (H : Corrects K v a (h+h+1)) (hm : m ≤ Fintype.card I)
    (ha : (h+h+1) * m < a + (h+h+1)) (x : Labels I K) :
    ∃ T : Batch (copies K v) x h (Fin m), T.Balanced (alphabet I K / (m : ℝ)) := by
  have he : Fintype.card (Fin m) ≤ Fintype.card I := by simpa
  obtain ⟨pad⟩ := Function.Embedding.nonempty_of_card_le he
  unfold alphabet
  rw [← labels_card I K, show (m:ℝ) = ↑(Fintype.card (Fin m)) by simp]
  by_cases hx : copies K v x = 0
  · let A (e : Fin m) (_ : Fin (h+h+1)) := dummy K (pad e)
    refine divide (reflection K v) A ?_ ?_
    · intro j i l H
      simpa [dummy, A] using H
    · simp [hx, A, dummy_zero]
  · rcases x with ⟨i | i, c⟩
    · have h₀ : v i ≠ 0 := fun hz => hx (by simp [hz, copies])
      obtain ⟨F⟩ := extract_many H i m ha
      obtain ⟨A, hi, hs⟩ := fill F pad c h₀
      exact divide (reflection K v) A hi hs
    · exact (hx (by simp [copies])).elim

end FourierInference.Tuple
