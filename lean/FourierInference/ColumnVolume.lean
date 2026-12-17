module

public import FourierInference.ColumnWords
public import Mathlib.Data.Sym.Card

/-!
# Multisets bound the size of the syndrome group

Padding by a zero label is harmless and allows exact stars-and-bars counting,
including the case of a one-element group.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I] {v : I → G}

theorem volume (gen : Generates v) {o : I} (ho : v o = 0)
    {t : ℕ} (ht : ∀ g, length v g ≤ t) :
    Fintype.card G ≤ (Fintype.card I + t - 1).choose t := by
  classical
  let value : Sym I t → G := fun a => (a.val.map v).sum
  rw [← Sym.card_sym_eq_choose (α := I)]
  apply Fintype.card_le_of_surjective value
  intro g
  obtain ⟨u, hu⟩ := shortest gen g
  let a := (univ : Finset (Fin (length v g))).val.map u
  let z := Multiset.replicate (t - length v g) o
  have H : (a + z).card = t := by
    simp only [a, z, Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      card_val, card_univ, Fintype.card_fin, Nat.add_sub_of_le (ht g)]
  refine ⟨⟨a + z, H⟩, ?_⟩
  change ((a + z).map v).sum = g
  rw [Multiset.map_add, Multiset.sum_add]
  simp only [z, Multiset.map_replicate, Multiset.sum_replicate, ho, smul_zero, add_zero]
  unfold a
  rw [Multiset.map_map]
  exact hu

variable [DecidableEq G] [Nonempty I]

theorem volume_bound (gen : Generates v) (R : Reflection v) (A : ∀ x, Triples v x)
    {a : ℝ} (ha : 0 < a) (hA : ∀ i, a ≤ (A i).density)
    {b h : ℕ} (hb : 4 ≤ a * b) (hh : a * Fintype.card I ≤ (2 : ℝ) ^ h)
    {o : I} (ho : v o = 0) (dbl : ∀ i, ∃ j, v j = v i + v i) :
    Fintype.card G ≤ (Fintype.card I + 16 * (b * (32 + h)) - 1).choose (16 * (b * (32 + h))) :=
  volume gen ho (covering gen R A ha hA hb hh ho dbl)

end FourierInference.Column
