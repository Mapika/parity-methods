module

public import FourierInference.TwoQueryWeights
public import FourierInference.TwoQueryWalk

/-!
# Rarity of marked times along an adaptive revelation tree

The observation numbered t can be absent, and the number of surviving
starts may depend on the input. Earlier marks must be observable at the
current history whenever the current test can succeed.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {Ω H A : Type*} [Fintype Ω] [DecidableEq H] [Fintype H] [DecidableEq A]

/-- At histories with empty tests one may refine the history by the full
    outcome to retain memories of earlier marks. -/
structure Trial (Ω H A : Type*) where
  key : ℕ → Ω → H
  seen : ℕ → Ω → A
  guess : ℕ → H → Finset A

namespace Trial

variable (T : Trial Ω H A)

def marks (x : Ω) (m : ℕ) :=
  (range m).filter fun t => T.seen t x ∈ T.guess t (T.key t x)

structure Adapted (p : Law Ω) (s c : ℝ) : Prop where
  memory : ∀ j t, j < t → ∀ x y, T.key t y = T.key t x →
    T.seen j x ∈ T.guess j (T.key j x) → T.seen j y ∈ T.guess j (T.key j y)
  few : ∀ t h, ((T.guess t h).card : ℝ) ≤ c
  rare : ∀ t h, ∀ a ∈ T.guess t h,
    p.mass (univ.filter fun x => T.key t x = h ∧ T.seen t x = a) ≤
    s * p.mass (univ.filter fun x => T.key t x = h)

variable {T} {p : Law Ω} {s c : ℝ}

theorem joint (ht : T.Adapted p s c) (hs : 0 ≤ s) (hc : 0 ≤ c)
    {m : ℕ} (I : Finset ℕ) (hI : I ⊆ range m) :
    p.mass (univ.filter fun x => I ⊆ T.marks x m) ≤ (c*s)^I.card := by
  induction I using induction_on_max with
  | empty => simp [p.mass_univ]
  | insert t I less ih =>
    let E := univ.filter fun x => I ⊆ T.marks x m
    have old := ih ((subset_insert t I).trans hI)
    have htlt : t ∈ range m := hI (mem_insert_self _ _)
    have past : ∀ x ∈ E, ∀ y, T.key t y = T.key t x → y ∈ E := by
      intro x hx y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro j hj
      obtain ⟨hr, h⟩ := mem_filter.mp ((mem_filter.mp hx).2 hj)
      exact mem_filter.mpr ⟨hr, ht.memory j t (less j hj) x y hy h⟩
    have same : (univ.filter fun x => insert t I ⊆ T.marks x m) =
        E.filter (fun x => T.seen t x ∈ T.guess t (T.key t x)) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, insert_subset_iff, E]
      conv => lhs; lhs; unfold marks; rw [mem_filter]
      simp only [htlt, true_and, and_comm]
    have hnot : t ∉ I := fun h => (lt_irrefl t) (less t h)
    rw [same,card_insert_of_notMem hnot, pow_succ']
    exact (p.conditional_test (T.key t) (T.seen t) (T.guess t) past hs hc
      (ht.few t) (ht.rare t)).trans (mul_le_mul_of_nonneg_left old (mul_nonneg hc hs))

theorem tail (ht : T.Adapted p s c) (hs : 0 ≤ s) (hc : 0 ≤ c) (m r : ℕ) :
    p.mass (univ.filter fun x => r ≤ (T.marks x m).card) ≤ (m*c*s)^r := by
  let I := powersetCard r (range m)
  let hit := fun J : Finset ℕ => univ.filter fun x => J ⊆ T.marks x m
  have hcov : ∀ x ∈ univ.filter (fun x => r ≤ (T.marks x m).card),
      ∃ J ∈ I, x ∈ hit J := by
    intro x hx
    obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq (mem_filter.mp hx).2
    exact ⟨J, mem_powersetCard.mpr ⟨hJ.trans (filter_subset _ _),hcard⟩,
      mem_filter.mpr ⟨mem_univ _,hJ⟩⟩
  have bound : ∀ J ∈ I, p.mass (hit J) ≤ (c*s)^r := by
    intro J hJ
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hJ
    simpa [hcard] using T.joint ht hs hc J hsub
  refine (p.cover_bound I hit _ hcov bound).trans ?_
  have hi : (I.card : ℝ) ≤ (m : ℝ)^r := by
    simp only [I,card_powersetCard,card_range]
    exact_mod_cast Nat.choose_le_pow m r
  rw [mul_assoc, mul_pow (m : ℝ) (c * s)]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

/-- Union over starts, including the ordinal and rank of the starting symbol. -/
theorem exceptional {ι : Type*} [Fintype ι] (family : ι → Trial Ω H A)
    (ht : ∀ i, (family i).Adapted p s c) (hs : 0 ≤ s) (hc : 0 ≤ c) (m r : ℕ) :
    p.mass (univ.filter fun x => ∃ i, r ≤ ((family i).marks x m).card) ≤
      Fintype.card ι * (m*c*s)^r := by
  classical
  simpa only [card_univ] using p.cover_bound univ
    (fun i => univ.filter fun x => r ≤ ((family i).marks x m).card)
    (univ.filter fun x => ∃ i, r ≤ ((family i).marks x m).card)
    (fun x hx => by
      obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
      exact ⟨i,mem_univ i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    (fun i _ => tail (ht i) hs hc m r)

end Trial
end FourierInference.TwoQuery
