module

public import FourierInference.RepairMoments

/-!
# The ray obstruction to disjoint short repairs

A ray has seven nonzero points with sum zero. Two disjoint zero-sum triples
would leave a single zero-sum point. The same obstruction applies globally.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

open Finset

variable {V : Type} [AddCommGroup V] [Module K V] [DecidableEq V]

def outside (V : Type) [Zero V] [DecidableEq V] [Fintype V] := (univ : Finset V).erase 0

omit [Module K V] in
@[simp] theorem mem_outside [Fintype V] (x : V) : x ∈ outside V ↔ x ≠ 0 := by
  simp [outside]

omit [Module K V] in
@[simp] theorem card_outside [Fintype V] : (outside V).card = Fintype.card V - 1 :=
  card_erase_of_mem (mem_univ _)

theorem outside_sum [Fintype V] : ∑ x ∈ outside V, x = 0 := by
  rw [outside, sum_erase_eq_sub (mem_univ _), sub_zero]
  let a := lit 2
  have ha : a ≠ 0 := by decide +kernel
  have he : a ≠ 1 := by decide +kernel
  have hh : a • ∑ x : V, x = ∑ x : V, x := by
    rw [smul_sum]
    exact Fintype.sum_equiv (Equiv.smulRight ha) _ _ (fun x => rfl)
  by_contra hn
  exact he (smul_left_injective K hn (hh.trans (one_smul K _).symm))

omit [Module K V] in
theorem not_one_missing (S T : Finset V) (hs : S ⊆ T) (hz : 0 ∉ T)
    (hS : ∑ x ∈ S, x = 0) (hT : ∑ x ∈ T, x = 0) :
    S.card + 1 ≠ T.card := by
  intro hc
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (T \ S).card = 1 by
    rw [card_sdiff_of_subset hs]; omega)
  have he := sum_sdiff (f := fun x => x) hs
  rw [hx, sum_singleton, hS, hT, add_zero] at he
  subst x
  exact hz (mem_sdiff.mp (show (0 : V) ∈ T \ S by simp [hx])).1

def points (w : V) := (outside K).image (fun c => c • w)

theorem points_card {w : V} (h : w ≠ 0) : (points w).card = 7 := by
  rw [points, card_image_of_injective _ (smul_left_injective K h)]
  simp

theorem points_ne {w : V} (h : w ≠ 0) : 0 ∉ points w := by
  intro he
  obtain ⟨c,hc,he⟩ := mem_image.mp he
  exact (smul_ne_zero (mem_outside _ |>.mp hc) h) he

theorem points_sum {w : V} (h : w ≠ 0) : ∑ x ∈ points w, x = 0 := by
  rw [points, sum_image (smul_left_injective K h).injOn, ← sum_smul, outside_sum, zero_smul]

theorem points_sub {u v x : V} (hu : x ∈ points u) (hv : x ∈ points v) :
    points u ⊆ points v := by
  obtain ⟨a,ha,ha'⟩ := mem_image.mp hu
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hv
  have ha0 := (mem_outside _).mp ha
  have hb0 := (mem_outside _).mp hb
  intro y hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨c * (a⁻¹*b), (mem_outside _).mpr
    (mul_ne_zero ((mem_outside _).mp hc) (mul_ne_zero (inv_ne_zero ha0) hb0)), ?_⟩
  rw [mul_smul, mul_smul, hb', ← ha', inv_smul_smul₀ ha0]

variable {r d : ℕ} {S : Fin r → Finset (Space d)}

theorem Profile.row_bound {A : Finset (Space d)} (h : Profile A) :
    A.card = 3 ∨ 5 ≤ A.card := by
  have h1 : A.card ≠ 1 := by
    intro he
    obtain ⟨x,hx⟩ := card_eq_one.mp he
    have hz := h.zero
    rw [hx, sum_singleton] at hz
    exact h.nz (by simp [hx,hz])
  have := h.odd
  omega

theorem Profile.ray_cover {A : Finset (Space d)} (h : Profile A) (ht : A.card = 3) :
    ∃ w, w ≠ 0 ∧ A ⊆ points w := by
  obtain ⟨w,hw,hh⟩ := h.through ht
  refine ⟨w,hw,fun x hx => ?_⟩
  obtain ⟨c,hc⟩ := hh _ hx
  refine mem_image.mpr ⟨c, (mem_outside _).mpr ?_, hc⟩
  rintro rfl
  rw [zero_smul] at hc
  exact h.nz (hc.symm ▸ hx)

theorem triple_count (p : ∀ i, Profile (S i)) (hd : Set.univ.PairwiseDisjoint S) :
    7 * (univ.filter fun i => (S i).card = 3).card ≤ 8^d - 1 := by
  classical
  let T := univ.filter fun i => (S i).card = 3
  have ht (i : Fin r) (hi : i ∈ T) := (mem_filter.mp hi).2
  have h (i : Fin r) : ∃ w, i ∈ T → w ≠ 0 ∧ S i ⊆ points w := by
    by_cases hi : i ∈ T
    · obtain ⟨w,hw⟩ := (p i).ray_cover (ht i hi)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose w hw using h
  have hD : (T : Set (Fin r)).PairwiseDisjoint (fun i => points (w i)) := by
    intro i hi k hk hne
    refine disjoint_left.mpr fun x hx hx' => ?_
    have hU := hd (Set.mem_univ i) (Set.mem_univ k) hne
    have hs := union_subset (hw i hi).2 (Subset.trans (hw k hk).2 (points_sub hx' hx))
    have hn := not_one_missing _ _ hs (points_ne (hw i hi).1)
      (by rw [sum_union hU, (p i).zero, (p k).zero, add_zero]) (points_sum (hw i hi).1)
    rw [card_union_of_disjoint hU, points_card (hw i hi).1, ht i hi, ht k hk] at hn
    exact hn rfl
  have hs : T.biUnion (fun i => points (w i)) ⊆ outside (Space d) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact (mem_outside x).mpr fun h => points_ne (hw i hi).1 (h ▸ hx)
  have hb := card_le_card hs
  rw [card_biUnion hD, sum_const_nat (fun i hi => points_card (hw i hi).1),
    card_outside,card_space, mul_comm] at hb
  exact hb

end FourierInference.Repair
