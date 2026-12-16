module

public import FourierInference.RepairRows

/-!
# Lifting disjoint repairs by four dimensions

Use a separate linear functional on each row to stratify the vertical fibers.
The points on the zero fiber support a recursive packing.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

open Finset

/-- Add one coordinate functional with a suitably chosen coefficient.
Each of fewer than eight points rules out at most one coefficient. -/
theorem avoiding {d : ℕ} (S : Finset (Space d)) (h : S.card < 8)
    (hz : ∀ x ∈ S, x ≠ 0) : ∃ L : Space d →ₗ[K] K, ∀ x ∈ S, L x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert z S hZ ih =>
    obtain ⟨L,hL⟩ := ih (by rw [card_insert_of_notMem hZ] at h; omega)
      (fun x hx => hz x (mem_insert_of_mem hx))
    have hne := hz z (mem_insert_self _ _)
    have : ∃ i, z i ≠ 0 := by
      by_contra! h0
      exact hne (funext h0)
    obtain ⟨i,hi⟩ := this
    let bad := fun x : Space d => -L x / x i
    have hc : ((insert z S).image bad).card < (univ : Finset K).card :=
      lt_of_le_of_lt card_image_le (by simpa using h)
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hc
    refine ⟨L + a • (LinearMap.proj i), fun x hx he => ?_⟩
    change L x + a * x i = 0 at he
    by_cases hxi : x i = 0
    · rcases mem_insert.mp hx with rfl|hx
      · exact hi hxi
      · exact hL x hx (by simpa [hxi] using he)
    · apply ha
      exact mem_image.mpr ⟨x,hx, ((eq_div_iff hxi).mpr
        (neg_eq_iff_add_eq_zero.mpr he).symm).symm⟩

variable {V W ι κ : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def graph (L : V →ₗ[K] K) (t : W) : V →ₗ[K] V × W where
  toFun x := (x, L x • t)
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

theorem graph_inj (L : V →ₗ[K] K) (t : W) : Function.Injective (graph L t) :=
  fun _ _ he => congrArg Prod.fst he

def extend (B : Batch V ι) (D : Batch W κ)
    (L : ι → V →ₗ[K] K) (hL : ∀ i, ∀ x ∈ B.row i, L i x ≠ 0) :
    Batch (V × W) ((ι × W) ⊕ κ) := by
  let G (i : ι × W) := B.map (graph (L i.1) i.2) (graph_inj _ _)
  let A := D.map (LinearMap.inr K V W) (fun _ _ he => congrArg Prod.snd he)
  have he (i : ι × W) (k : κ) (x : V × W)
      (hx : x ∈ (G i).row i.1) (hx' : x ∈ A.row k) : False := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,he⟩ := List.mem_map.mp hx'
    exact B.nz _ _ hu (congrArg Prod.fst he.symm)
  refine ⟨Sum.elim (fun i => (G i).row i.1) A.row, ?_, ?_, ?_, ?_⟩
  · rintro (i|k)
    · exact (G i).shape _
    · exact A.shape _
  · rintro (i|k)
    · exact (G i).simple _
    · exact A.simple _
  · rintro (i|k)
    · exact (G i).nz _
    · exact A.nz _
  · rintro (⟨i,t⟩|k) (⟨j,s⟩|l) x hx hx'
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,heq⟩ := List.mem_map.mp hx'
      have hev : v = u := congrArg Prod.fst heq
      subst v
      have hej := B.separate _ _ _ hu hv
      change i = j at hej
      subst j
      have het : s = t := smul_right_injective W (hL i u hu) (congrArg Prod.snd heq)
      subst s
      rfl
    · exact (he _ _ x hx hx').elim
    · exact (he _ _ x hx' hx).elim
    · exact congrArg Sum.inr (A.separate _ _ x hx hx')

def lift {d e : ℕ} (B : Batch (Space d) ι) (D : Batch (Space e) κ) :
    Batch (Space (d+e)) ((ι × Space e) ⊕ κ) := by
  have H (i : ι) : ∃ L : Space d →ₗ[K] K, ∀ x ∈ B.row i, L x ≠ 0 := by
    obtain ⟨L,hL⟩ := avoiding (B.row i).toFinset
      ((List.toFinset_card_le _).trans_lt ((B.shape i).length_le.trans_lt (by decide)))
      (fun x hx => B.nz _ x (List.mem_toFinset.mp hx))
    exact ⟨L,fun x hx => hL x (List.mem_toFinset.mpr hx)⟩
  choose L hL using H
  let E := LinearEquiv.ofFinrankEq (R := K) (Space d × Space e) (Space (d+e))
    (by simp [Space, Module.finrank_prod])
  exact (extend B D L hL).map E.toLinearMap E.injective

end FourierInference.Repair
