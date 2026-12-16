module

public import FourierInference.Parity

/-!
# A family whose check width cannot be reduced by a change of rows

Use the edges of a complete graph on an even number of vertices together
with one column supported on all vertices. A valid binary check meets
every triangle evenly. One edge then forces at least n-2 other edges.
The all-ones word supplies the last unit by parity.
-/

open Finset

@[expose] public section
namespace FourierInference.Dense

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def columns (ι : Type*) [DecidableEq ι] [Fintype ι] : Finset (Finset ι) :=
  insert univ (powersetCard 2 univ)

theorem edge_mem {a b : ι} (h : a ≠ b) : {a,b} ∈ columns ι :=
  mem_insert_of_mem (mem_powersetCard.mpr ⟨subset_univ _, card_pair h⟩)

theorem width (hn : 4 ≤ Fintype.card ι) (i : ι) :
    rowWeight id (columns ι) i = Fintype.card ι := by
  let f (j : ι) : Finset ι := {i,j}
  have hw : ((powersetCard 2 (univ : Finset ι)).filter (fun T => i ∈ T)) =
      (univ.erase i).image f := by
    ext T
    rw [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨_, hT⟩, hi⟩
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hT
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨b, by simp [Ne.symm hab], rfl⟩
      obtain rfl := mem_singleton.mp hi
      exact ⟨a, by simp [hab], pair_comm _ _⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨subset_univ _, card_pair (Ne.symm (mem_erase.mp hj).1)⟩, by simp [f]⟩
  have hf : Set.InjOn f ↑(univ.erase i) := by
    intro a ha b _ he
    have hh : a ∈ f b := he ▸ (show a ∈ f a by simp [f])
    exact mem_singleton.mp ((mem_insert.mp hh).resolve_left (mem_erase.mp ha).1)
  have hu : (univ : Finset ι) ∉ (univ.erase i).image f := by
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have hh := congrArg Finset.card he
    rw [show (f j).card = 2 from card_pair (Ne.symm (mem_erase.mp hj).1), card_univ] at hh
    omega
  unfold rowWeight columns
  simp only [id_eq, filter_insert, mem_univ, ite_true, hw]
  rw [card_insert_of_notMem hu, card_image_iff.mpr hf, card_erase_of_mem (mem_univ i), card_univ]
  omega

/-- Satisfied by every row in any binary checker with the same kernel,
even if it includes redundant rows. -/
def Valid (R : Finset (Finset ι)) : Prop :=
  R ⊆ columns ι ∧ ∀ T ⊆ columns ι, (∀ i, Even (rowWeight id T i)) → Even (R ∩ T).card

variable {R : Finset (Finset ι)} {a b c : ι}

theorem Valid.triangle (h : Valid R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : {a,b} ∈ R) : {a,c} ∈ R ∨ {b,c} ∈ R := by
  let T : Finset (Finset ι) := {{a,b}, {a,c}, {b,c}}
  have h₁ : ({a,b} : Finset ι) ≠ {a,c} := by
    intro h
    have : b ∈ ({a,c} : Finset ι) := h ▸ (show b ∈ ({a,b} : Finset ι) by simp)
    simp [Ne.symm hab, hbc] at this
  have h₂ : ({a,b} : Finset ι) ≠ {b,c} := by
    intro h
    have : a ∈ ({b,c} : Finset ι) := h ▸ (show a ∈ ({a,b} : Finset ι) by simp)
    simp [hab, hac] at this
  have h₃ : ({a,c} : Finset ι) ≠ {b,c} := by
    intro h
    have : a ∈ ({b,c} : Finset ι) := h ▸ (show a ∈ ({a,c} : Finset ι) by simp)
    simp [hab, hac] at this
  have hT : T ⊆ columns ι := by
    simp [T, insert_subset_iff, edge_mem hab, edge_mem hac, edge_mem hbc]
  have hw (i : ι) : Even (rowWeight id T i) := by
    by_cases ha : i = a
    · subst i
      simp [T, rowWeight, filter_insert, filter_singleton, hab, hac, card_pair h₁]
    by_cases hb : i = b
    · subst i
      simp [T, rowWeight, filter_insert, filter_singleton, ha, hbc, card_pair h₂]
    by_cases hc : i = c
    · subst i
      simp [T, rowWeight, filter_insert, filter_singleton, ha, hb, card_pair h₃]
    simp [T, rowWeight, filter_insert, filter_singleton, ha, hb, hc]
  have hh := h.2 T hT hw
  by_contra! hno
  have hr : R ∩ T = {{a,b}} := by
    ext U
    simp only [T, mem_inter, mem_insert, mem_singleton]
    grind
  simp [hr] at hh


theorem Valid.lower (h : Valid R) (hne : R.Nonempty)
    (hn : 4 ≤ Fintype.card ι) (hev : Even (Fintype.card ι)) :
    Fintype.card ι ≤ R.card := by
  have he : Even R.card := by
    have hh := h.2 _ (Subset.refl _) (fun i => (width hn i).symm ▸ hev)
    rwa [inter_eq_left.mpr h.1] at hh
  obtain ⟨a,b,hab,he'⟩ : ∃ a b : ι, a ≠ b ∧ ({a,b} : Finset ι) ∈ R := by
    by_contra! hno
    have hsub : R ⊆ {univ} := by
      intro U hU
      rcases mem_insert.mp (h.1 hU) with hh|hh
      · exact mem_singleton.mpr hh
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hh).2
      exact False.elim (hno a b hab hU)
    have h₁ := (card_le_card hsub).trans (card_singleton _).le
    have h₂ := card_pos.mpr hne
    obtain ⟨k,hk⟩ := he
    omega
  let S := (univ.erase a).erase b
  let f (c : ι) : Finset ι := if ({a,c} : Finset ι) ∈ R then {a,c} else {b,c}
  have fc (c : ι) : c ∈ f c := by unfold f; split <;> simp
  have hcard : S.card ≤ (R.erase {a,b}).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro c hc
      have hca := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcb := (mem_erase.mp hc).1
      refine mem_erase.mpr ⟨?_, ?_⟩
      · intro hh
        have := fc c
        simp [hh, hca, hcb] at this
      · unfold f
        split
        next ha => exact ha
        next ha => exact (h.triangle hab (Ne.symm hca) (Ne.symm hcb) he').resolve_left ha
    · intro c hc d _ hh
      have hca := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcb := (mem_erase.mp hc).1
      have hx := fc c
      rw [hh] at hx
      unfold f at hx
      split at hx <;> simpa [hca, hcb] using hx
  unfold S at hcard
  rw [card_erase_of_mem (by simp [Ne.symm hab] : b ∈ univ.erase a),
    card_erase_of_mem (mem_univ a), card_univ, card_erase_of_mem he'] at hcard
  obtain ⟨k,hk⟩ := he
  obtain ⟨l,hl⟩ := hev
  omega

end FourierInference.Dense
