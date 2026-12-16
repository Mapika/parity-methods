module

public import FourierInference.RepairExact

/-!
# The cost of restricting locality

Index the rays, choose one binary line on each, and show that allowing
four helpers cannot help. Five suffice for unrestricted availability.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

open Finset

variable {d r : ℕ}

def rays (d : ℕ) := (outside (Space d)).image points

theorem rays_pairwise (d : ℕ) : (rays d : Set (Finset (Space d))).PairwiseDisjoint id := by
  intro s hs t ht hn
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  obtain ⟨y,_,rfl⟩ := mem_image.mp ht
  exact disjoint_left.mpr fun _ hx hy => hn
    (Finset.Subset.antisymm (points_sub hx hy) (points_sub hy hx))

theorem rays_card (d : ℕ) : (rays d).card * 7 = 8^d - 1 := by
  have he : (rays d).biUnion id = outside (Space d) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
      exact (mem_outside _).mpr fun h => points_ne ((mem_outside _).mp hw) (h ▸ hx)
    · intro hx
      exact mem_biUnion.mpr ⟨points x,mem_image_of_mem points hx,
        mem_image.mpr ⟨1,by simp,one_smul _ _⟩⟩
  have hcard (s : Finset (Space d)) (hs : s ∈ rays d) : (id s).card = 7 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact points_card ((mem_outside _).mp hx)
  rw [← sum_const_nat hcard, ← card_biUnion (rays_pairwise d), he, card_outside,card_space]

def trio (x : Space d) : Finset (Space d) := {x,lit 2 • x,lit 3 • x}

theorem trio_sub (x : Space d) : trio x ⊆ points x := by
  intro y hy
  simp only [trio, mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact mem_image.mpr ⟨1, by simp, one_smul _ _⟩
  · exact mem_image.mpr ⟨lit 2, (mem_outside _).mpr (by decide +kernel), rfl⟩
  · exact mem_image.mpr ⟨lit 3, (mem_outside _).mpr (by decide +kernel), rfl⟩

theorem trio_valid (j : Space d) {x : Space d} (hx : x ≠ 0) :
    Repairs (planeCode d) j (trio x) ∧ (trio x).card = 3 := by
  have a : x ≠ lit 2 • x :=
    fun h => (show (1 : K) ≠ lit 2 by decide +kernel)
      (smul_left_injective K hx ((one_smul K x).trans h))
  have b : x ≠ lit 3 • x :=
    fun h => (show (1 : K) ≠ lit 3 by decide +kernel)
      (smul_left_injective K hx ((one_smul K x).trans h))
  have c : lit 2 • x ≠ lit 3 • x :=
    fun h => (show lit 2 ≠ lit 3 by decide +kernel) (smul_left_injective K hx h)
  refine ⟨⟨fun h => points_ne hx (trio_sub x h), fun f hf => ?_⟩,
    card_eq_three.mpr ⟨_,_,_,a,b,c,rfl⟩⟩
  have hal : Aligned x (lit 2 • x) (lit 3 • x) := by
    refine ⟨?_, lit 2,rfl⟩
    rw [show lit 3 = 1 + lit 2 by decide +kernel,add_smul,one_smul]
  rw [trio, sum_insert (by simp [a,b]), sum_pair c, ← add_assoc]
  exact hf _ _ _ _ hal

def Local (j : Space d) (k r : ℕ) :=
  ∃ S : Fin r → Finset (Space d),
    (∀ i, Repairs (planeCode d) j (S i) ∧ (S i).card ≤ k) ∧ Set.univ.PairwiseDisjoint S

theorem local_three (j : Space d) : Local j 3 ((8^d-1)/7) := by
  have hc : (rays d).card = (8^d-1)/7 := by have := rays_card d; omega
  let e := (Finset.equivFinOfCardEq hc).symm
  have h (i : Fin ((8^d-1)/7)) : ∃ w, w ≠ 0 ∧ points w = (e i).val := by
    obtain ⟨w,hw,he⟩ := mem_image.mp (e i).property
    exact ⟨w,(mem_outside _).mp hw,he⟩
  choose w hw using h
  refine ⟨fun i => trio (w i), fun i => ?_, ?_⟩
  · obtain ⟨ha,hb⟩ := trio_valid j (hw i).1
    exact ⟨ha,hb.le⟩
  · intro i _ k _ hne
    refine Disjoint.mono (trio_sub _) (trio_sub _) ?_
    rw [(hw i).2, (hw k).2]
    exact rays_pairwise d (e i).property (e k).property
      (fun he => hne (e.injective (Subtype.ext he)))

theorem local_short (j : Space d) {k : ℕ} (h3 : 3 ≤ k) (h4 : k ≤ 4) :
    IsGreatest {r | Local j k r} ((8^d-1)/7) := by
  refine ⟨?_,?_⟩
  · obtain ⟨S,hS,hD⟩ := local_three j
    exact ⟨S,fun i => ⟨(hS i).1,(hS i).2.trans h3⟩,hD⟩
  · rintro r ⟨S,hS,hD⟩
    have hp (i) := (hS i).1.profile
    have ha (i) : (S i).card = 3 :=
      (hp i).row_bound.resolve_right (by have := (hS i).2; omega)
    have ht := triple_count hp hD
    simp [ha] at ht
    omega

theorem local_long (j : Space d) {k : ℕ} (hk : 5 ≤ k) :
    IsGreatest {r | Local j k r} (optimum d) := by
  refine ⟨?_,?_⟩
  · obtain ⟨S,hS,hD⟩ := lower (planeCode d) (fun _ h => h) j
    exact ⟨S,fun i => ⟨(hS i).1,(hS i).2.trans hk⟩,hD⟩
  · rintro r ⟨S,hS,hD⟩
    exact upper j ⟨S,fun i => (hS i).1,hD⟩

end FourierInference.Repair
