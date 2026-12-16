module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Basic fractional matchings

The edge labels may repeat a support. An extreme optimum is sparse,
because the tight vertex constraints are injective on its positive support.
-/

open Finset Filter Topology

@[expose] public section

noncomputable section
namespace FourierInference.Hypergraph

variable {V J : Type*} [Fintype V] [Fintype J] [DecidableEq V] [DecidableEq J]

/-- Edges use one unit of capacity at each of their vertices. -/
def load (A : J → Finset V) (x : J → ℝ) (v : V) :=
  ∑ e, if v ∈ A e then x e else 0

def fractional (A : J → Finset V) (B : Finset J) (x : J → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ e ∉ B, x e = 0) ∧ (∀ v, load A x v ≤ 1)

def feasible (A : J → Finset V) (B : Finset J) : Set (J → ℝ) :=
  {x | fractional A B x}

variable {A : J → Finset V} {B : Finset J} {x : J → ℝ}

omit [Fintype V] [DecidableEq J] in
theorem fractional.unit (hx : fractional A B x) (hA : ∀ e, (A e).Nonempty)
    (e : J) : x e ≤ 1 := by
  obtain ⟨v,hv⟩ := hA e
  apply le_trans _ (hx.2.2 v)
  unfold load
  apply le_trans _ (single_le_sum (f := fun j => if v ∈ A j then x j else (0 : ℝ))
    (fun j _ => by split <;> simp [hx.1 j]) (mem_univ e))
  simp [hv]

omit [Fintype V] [DecidableEq J] in
theorem closed (A : J → Finset V) (B : Finset J) : IsClosed (feasible A B) := by
  have hc : ∀ v, Continuous (fun x => load A x v) := by
    intro v
    unfold load
    apply continuous_finsetSum
    intro j _
    by_cases h : v ∈ A j <;> simp [h, continuous_apply, continuous_const]
  unfold feasible fractional
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))
  · exact isClosed_iInter (fun j => isClosed_iInter
      (fun _ => isClosed_eq (continuous_apply j) continuous_const))
  · exact isClosed_iInter (fun v => isClosed_le (hc v) continuous_const)

omit [Fintype V] [DecidableEq J] in
theorem compact (hA : ∀ e, (A e).Nonempty) (B : Finset J) :
    IsCompact (feasible A B) := by
  apply (isCompact_Icc (a := (0 : J → ℝ)) (b := 1)).of_isClosed_subset (closed _ _)
  intro x hx
  exact ⟨hx.1,fun j => fractional.unit hx hA j⟩

omit [Fintype V] [DecidableEq J] in
theorem zero_feasible (A : J → Finset V) (B : Finset J) :
    (0 : J → ℝ) ∈ feasible A B := by simp [feasible, fractional, load]

def obj (w x : J → ℝ) := ∑ e, w e * x e

def support (x : J → ℝ) : Finset J := univ.filter (fun j => 0 < x j)

def tight (A : J → Finset V) (x : J → ℝ) : Finset V :=
  univ.filter (fun v => load A x v = 1)

/-- A perturbation supported on the positive entries and vanishing
at tight vertex constraints preserves feasibility near the origin. -/
theorem move (hx : fractional A B x) {d : J → ℝ}
    (hs : ∀ e ∉ support x, d e = 0) (ht : ∀ v ∈ tight A x, load A d v = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, fractional A B (x + r • d) := by
  have hl (r : ℝ) (v : V) : load A (x + r • d) v = load A x v + r * load A d v := by
    unfold load
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : v ∈ A j <;> simp [h]
  have hnon : ∀ᶠ r : ℝ in 𝓝 0, ∀ e, 0 ≤ (x+r • d) e := by
    rw [eventually_all]
    intro e
    by_cases h : e ∈ support x
    · have hpos : 0 < x e := (mem_filter.mp h).2
      have hh : ∀ᶠ r : ℝ in 𝓝 0, 0 < x e + r * d e :=
        continuousAt_const.eventually_lt
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simpa using hpos)
      exact hh.mono fun _ hr => hr.le
    · exact Eventually.of_forall (by intro r; simp [hs e h, hx.1 e])
  have hload : ∀ᶠ r : ℝ in 𝓝 0, ∀ v, load A (x+r • d) v ≤ 1 := by
    rw [eventually_all]
    intro v
    by_cases h : v ∈ tight A x
    · exact Eventually.of_forall (by intro r; simp [hl, ht v h, hx.2.2 v])
    · have ht' : load A x v < 1 := lt_of_le_of_ne (hx.2.2 v)
        (by simpa [tight] using h)
      have hh : ∀ᶠ r : ℝ in 𝓝 0, load A x v + r * load A d v < 1 :=
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually_lt
          continuousAt_const (by simpa using ht')
      exact hh.mono fun r hr => (hl r v).trans_le hr.le
  filter_upwards [hnon,hload] with r hr hrr
  refine ⟨hr, ?_,hrr⟩
  intro e he
  have hh : e ∉ support x := by simp [support,hx.2.1 e he]
  simp [hx.2.1 e he,hs e hh]

theorem basic (hA : ∀ e, (A e).Nonempty) (B : Finset J) (w : J → ℝ) :
    ∃ x, fractional A B x ∧ (∀ y, fractional A B y → obj w y ≤ obj w x) ∧
      ∀ d : J → ℝ, (∀ e ∉ support x, d e = 0) →
        (∀ v ∈ tight A x, load A d v = 0) → d = 0 := by
  have hc : Continuous (obj w) := by
    exact continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
  obtain ⟨y,hy,hopt⟩ := (compact hA B).exists_isMaxOn
    ⟨0,zero_feasible A B⟩ hc.continuousOn
  have hK := (compact hA B).inter_right
    (isClosed_eq hc (continuous_const (y := obj w y)))
  obtain ⟨x,hx⟩ := hK.extremePoints_nonempty ⟨y,hy,rfl⟩
  rw [mem_extremePoints] at hx
  have xf : fractional A B x := hx.1.1
  have xval : obj w x = obj w y := hx.1.2
  refine ⟨x, xf, fun z hz => (hopt hz).trans_eq xval.symm, ?_⟩
  intro d hs ht
  have ht' : ∀ v ∈ tight A x, load A (-d) v = 0 := by
    intro v hv
    suffices h : load A (-d) v = -load A d v by simpa [ht v hv] using h
    unfold load
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : v ∈ A j <;> simp [h]
  obtain ⟨r, hr, hp, hn⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    ((move xf hs ht).and (move xf (fun e he => by simp [hs e he]) ht'))).exists
  have hsum : obj w (x+r • d) + obj w (x+r • -d) = obj w x + obj w x := by
    unfold obj
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp
    ring
  have hpv : obj w (x+r • d) = obj w y :=
    by linarith [show obj w (x+r • d) ≤ obj w y from hopt hp,
      show obj w (x+r • -d) ≤ obj w y from hopt hn]
  have hnv : obj w (x+r • -d) = obj w y := by linarith
  have hseg : x ∈ openSegment ℝ (x+r • d) (x+r • -d) := by
    rw [mem_openSegment_iff_div]
    refine ⟨1,1,one_pos,one_pos,?_⟩
    funext j
    simp
    ring
  have heq := (hx.2 _ ⟨hp,hpv⟩ _ ⟨hn,hnv⟩ hseg).1
  funext j
  have hj := congrFun heq j
  simp [hr.ne'] at hj
  exact hj
/-- Only the coordinates on the positive support need be perturbed. -/
def stretch (x : J → ℝ) (u : ↥(support x) → ℝ) (e : J) : ℝ :=
  if h : e ∈ support x then u ⟨e,h⟩ else 0

def restricted (A : J → Finset V) (x : J → ℝ) :
    (↥(support x) → ℝ) →ₗ[ℝ] (↥(tight A x) → ℝ) where
  toFun u v := load A (stretch x u) v
  map_add' u w := by
    funext v
    simp only [Pi.add_apply, load]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ support x <;> by_cases he : (v : V) ∈ A e <;> simp [stretch,h,he]
  map_smul' c u := by
    funext v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, load]
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ support x <;> by_cases he : (v : V) ∈ A e <;> simp [stretch,h,he]

theorem sparse
    (hinj : ∀ d : J → ℝ, (∀ e ∉ support x, d e = 0) →
        (∀ v ∈ tight A x, load A d v = 0) → d = 0) :
    (support x).card ≤ (tight A x).card := by
  by_contra! h
  have hk : LinearMap.ker (restricted A x) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_pi] using h)
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hz : restricted A x u = 0 := LinearMap.mem_ker.mp hu
  have hs : stretch x u = 0 :=
    hinj _ (fun j hj => by simp [stretch,hj]) (fun v hv => congrFun hz ⟨v,hv⟩)
  apply hne
  funext e
  simpa [stretch,e.prop] using congrFun hs e.val
omit [DecidableEq J] in
theorem incidence (A : J → Finset V) (x : J → ℝ) :
    ∑ v, load A x v = ∑ e, ((A e).card : ℝ) * x e := by
  unfold load
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  simp

omit [Fintype V] [DecidableEq J] in
theorem fractional.load_nonneg (hx : fractional A B x) (v : V) : 0 ≤ load A x v :=
  sum_nonneg fun e _ => by split <;> simp [hx.1]

omit [DecidableEq J] in
theorem fractional.budget (hx : fractional A B x) :
    ∑ e, ((A e).card : ℝ) * x e ≤ Fintype.card V := by
  rw [← incidence]
  simpa using sum_le_sum (s := univ) (fun v _ => hx.2.2 v)

/-- An optimal solution with at most as many positive entries as its
total incidence mass. This works also for signed objective weights. -/
theorem optimal (hA : ∀ e, (A e).Nonempty) (B : Finset J) (w : J → ℝ) :
    ∃ x, fractional A B x ∧ (∀ y, fractional A B y → obj w y ≤ obj w x) ∧
        ((support x).card : ℝ) ≤ ∑ e, ((A e).card : ℝ) * x e := by
  obtain ⟨x,hx,hmax,hinj⟩ := basic hA B w
  refine ⟨x,hx,hmax,?_⟩
  rw [← incidence]
  calc
    _ ≤ ((tight A x).card : ℝ) := Nat.cast_le.mpr (sparse hinj)
    _ = ∑ v ∈ tight A x, load A x v := by
      have h : ∑ v ∈ tight A x, load A x v = ∑ _v ∈ tight A x, (1:ℝ) :=
        sum_congr rfl (fun _ hv => (mem_filter.mp hv).2)
      simp [h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hx.load_nonneg v)
end FourierInference.Hypergraph
