module

public import FourierInference.Checks
public import Mathlib.Data.Finset.Sum

/-!
# Small edge sets and unique shared bits

For the incidence construction the needed consequence of girth is the strict
inequality between the number of touched vertices and the number of edges in
every small nonempty subgraph. We prove the two-leaf argument by double counting.
-/

open Finset

@[expose] public section

namespace FourierInference.Checks

variable {E V : Type*} [DecidableEq V] {ends : E → Finset V} {S : Finset E}

private theorem degree_sum (he : ∀ e, (ends e).card = 2) :
    ∑ v ∈ S.biUnion ends, (S.filter fun e => v ∈ ends e).card = 2 * S.card := by
  have hc (v : V) : (S.filter fun e => v ∈ ends e).card =
      ∑ e ∈ S, if v ∈ ends e then 1 else (0 : ℕ) := by simp [sum_boole]
  simp_rw [hc]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ S, 2 := by
      apply sum_congr rfl
      intro e h
      have hsub : ends e ⊆ S.biUnion ends :=
        fun _ hv => mem_biUnion.mpr ⟨e, h, hv⟩
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub, he, Nat.cast_id]
    _ = _ := by simp [Nat.mul_comm]

private theorem two_leaves (he : ∀ e, (ends e).card = 2)
    (hs : S.card < (S.biUnion ends).card) :
    ∃ a b : V, a ≠ b ∧ (S.filter fun e => a ∈ ends e).card = 1 ∧
      (S.filter fun e => b ∈ ends e).card = 1 := by
  let U := S.biUnion ends
  let d (v : V) := (S.filter fun e => v ∈ ends e).card
  have hd (v : V) (hv : v ∈ U) : 0 < d v := by
    obtain ⟨e, he', hv'⟩ := mem_biUnion.mp hv
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he', hv'⟩⟩
  have hcount : 2 * U.card ≤ 2 * S.card + (U.filter fun v => d v = 1).card := by
    have h : (∑ _ ∈ U, 2) ≤ ∑ v ∈ U, (d v + if d v = 1 then 1 else 0) := by
      apply sum_le_sum
      intro v hv
      have := hd v hv
      split <;> omega
    rw [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, Nat.mul_comm] at h
    exact h.trans_eq (congrArg (· + _) (degree_sum he))
  have hl : 1 < (U.filter fun v => d v = 1).card := by
    change S.card < U.card at hs
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hl
  exact ⟨a, b, hab, (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩

/-- Each interaction uses two coordinates from the triple at each endpoint. -/
def UsesPairs (ends : E → Finset V) (D : E → Finset (V × Fin 3)) : Prop :=
  (∀ e, ∀ h ∈ D e, h.1 ∈ ends e) ∧
  ∀ e, ∀ v ∈ ends e, ((D e).filter fun h => h.1 = v).card = 2

variable {D : E → Finset (V × Fin 3)}

/-- A check has exactly four shared coordinates, in addition to its private bit. -/
theorem UsesPairs.card (hp : UsesPairs ends D) {e : E} (he : (ends e).card = 2) :
    (D e).card = 4 := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp he
  have ha := hp.2 e a (by simp [he])
  have hb := hp.2 e b (by simp [he])
  have hf : (D e).filter (fun h => h.1 ≠ a) = (D e).filter (fun h => h.1 = b) := by
    apply filter_congr
    intro x hx
    have := hp.1 e x hx
    rw [he, mem_insert, mem_singleton] at this
    rcases this with h | h <;> simp [h, hab, Ne.symm hab]
  have hs := card_filter_add_card_filter_not (s := D e) (fun h => h.1 = a)
  rw [ha, hf, hb] at hs
  exact hs.symm

private theorem UsesPairs.leaf_bits (hp : UsesPairs ends D) {a : V}
    (ha : (S.filter fun e => a ∈ ends e).card = 1) :
    ∃ U : Finset (V × Fin 3), U.card = 2 ∧
      ∀ h ∈ U, h.1 = a ∧ (S.filter fun e => h ∈ D e).card = 1 := by
  obtain ⟨e, he⟩ := card_eq_one.mp ha
  have he' : e ∈ S ∧ a ∈ ends e := mem_filter.mp (show e ∈ S.filter (fun k => a ∈ ends k) by rw [he]; simp)
  refine ⟨_, hp.2 e a he'.2, ?_⟩
  intro b hb
  obtain ⟨hbe, hba⟩ := mem_filter.mp hb
  refine ⟨hba, card_eq_one.mpr ⟨e, ?_⟩⟩
  ext k
  constructor
  · intro hk
    obtain ⟨hks, hbk⟩ := mem_filter.mp hk
    rw [← he]
    exact mem_filter.mpr ⟨hks, hba ▸ hp.1 k b hbk⟩
  · intro hk
    rw [mem_singleton.mp hk]
    exact mem_filter.mpr ⟨he'.1, hbe⟩

/-- Two leaves force four distinct shared bits to appear exactly once. -/
theorem UsesPairs.fourUnique (hp : UsesPairs ends D) (he : ∀ e, (ends e).card = 2)
    {g : ℕ} (hg : ∀ F : Finset E, F.Nonempty → F.card < g → F.card < (F.biUnion ends).card) :
    FourUnique D g := by
  intro F hf hfg
  obtain ⟨a, b, hab, ha, hb⟩ := two_leaves he (hg F hf hfg)
  obtain ⟨U, hu, hU⟩ := hp.leaf_bits ha
  obtain ⟨W, hw, hW⟩ := hp.leaf_bits hb
  have hd : Disjoint U W := disjoint_left.mpr fun x hx hx' =>
    hab ((hU x hx).1.symm.trans (hW x hx').1)
  refine ⟨U ∪ W, ?_, ?_⟩
  · rw [card_union_of_disjoint hd, hu, hw]
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact (hU x h).2
    · exact (hW x h).2

section Bipartite

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] {l : E → X} {r : E → Y}

/-- Endpoint maps of a simple bipartite graph without a four-cycle. -/
structure NoSquares (l : E → X) (r : E → Y) : Prop where
  inj : ∀ a b, l a = l b → r a = r b → a = b
  thin : ∀ a b c d, l a = l b → l c = l d → r a = r c → r b = r d →
    l a = l c ∨ r a = r b

omit [DecidableEq X] [DecidableEq Y] in
theorem NoSquares.symm (h : NoSquares l r) : NoSquares r l :=
  ⟨fun a b hr hl => h.inj a b hl hr,
   fun a b c d hab hcd hac hbd => (h.thin a c b d hac hbd hab hcd).symm⟩

/-- If one side has at most two vertices, only one vertex on the other
side can be repeated. -/
private theorem NoSquares.small_side (h : NoSquares l r) (hs : S.Nonempty)
    (hl : (S.image l).card ≤ 2) : S.card < (S.image l).card + (S.image r).card := by
  classical
  by_cases he : (S.image l).card = 2
  · obtain ⟨x, y, hxy, him⟩ := card_eq_two.mp he
    let U := S.filter fun e => l e = x
    let W := S.filter fun e => l e ≠ x
    have hu (e : E) (he : e ∈ U) : l e = x := (mem_filter.mp he).2
    have hw (e : E) (he : e ∈ W) : l e = y := by
      obtain ⟨hes, hne⟩ := mem_filter.mp he
      have hh := mem_image_of_mem l hes
      rw [him, mem_insert, mem_singleton] at hh
      exact hh.resolve_left hne
    have hc : ((U.image r) ∩ (W.image r)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨hia, hic⟩ := mem_inter.mp hi
      obtain ⟨hjb, hjd⟩ := mem_inter.mp hj
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hia
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hjb
      obtain ⟨c, hc, hca⟩ := mem_image.mp hic
      obtain ⟨d, hd, hdb⟩ := mem_image.mp hjd
      apply (h.thin a b c d ((hu a ha).trans (hu b hb).symm)
        ((hw c hc).trans (hw d hd).symm) hca.symm hdb.symm).resolve_left
      rw [hu a ha, hw c hc]
      exact hxy
    have h₁ : Set.InjOn r U := fun a ha b hb =>
      h.inj a b ((hu a ha).trans (hu b hb).symm)
    have h₂ : Set.InjOn r W := fun a ha b hb =>
      h.inj a b ((hw a ha).trans (hw b hb).symm)
    have hu' : U ∪ W = S := filter_union_filter_not_eq _ _
    have ht := card_union_add_card_inter (U.image r) (W.image r)
    rw [← image_union, hu', card_image_of_injOn h₁, card_image_of_injOn h₂] at ht
    have hsum : U.card + W.card = S.card := card_filter_add_card_filter_not _
    omega
  · have hc : (S.image l).card ≤ 1 := by omega
    have h₁ : Set.InjOn r S := fun a ha b hb => h.inj a b
      (card_le_one.mp hc _ (mem_image_of_mem l ha) _ (mem_image_of_mem l hb))
    rw [card_image_of_injOn h₁]
    exact lt_add_of_pos_left _ (hs.image l).card_pos

/-- Bipartite incidence, with the two vertex types kept disjoint. -/
def endpoints (l : E → X) (r : E → Y) (e : E) : Finset (X ⊕ Y) :=
  {Sum.inl (l e), Sum.inr (r e)}

theorem NoSquares.expansion (h : NoSquares l r) (hs : S.Nonempty) (ht : S.card < 6) :
    S.card < (S.biUnion (endpoints l r)).card := by
  have he : S.biUnion (endpoints l r) = (S.image l).disjSum (S.image r) := by
    ext x
    cases x <;> simp [endpoints, eq_comm]
  rw [he, card_disjSum]
  by_cases hl : (S.image l).card ≤ 2
  · exact h.small_side hs hl
  by_cases hr : (S.image r).card ≤ 2
  · rw [Nat.add_comm]
    exact h.symm.small_side hs hr
  omega

end Bipartite
end FourierInference.Checks
