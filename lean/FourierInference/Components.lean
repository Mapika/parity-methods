module

public import FourierInference.Core
public import FourierInference.SharpTail

/-!
# A dichotomy for a single marked column

Columns which occur together in every word have the same marked series.
If the common class meets a check of width other than two, a singleton
packing has small mass. Otherwise that class is itself a word, and the
marked response after deletion is exactly one monomial.
-/

open Filter Finset Real
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι] [Fintype ι]
variable {A : J → Finset ι} {B C T : Finset J} {j k : J} {i : ι}

/-- The satisfying subsets of the current list of columns. -/
def kernelSets (A : J → Finset ι) (B : Finset J) :=
  B.powerset.filter fun T => ∀ i, Even (rowWeight A T i)

@[simp] theorem mem_kernelSets :
    T ∈ kernelSets A B ↔ T ⊆ B ∧ ∀ i, Even (rowWeight A T i) := by
  simp [kernelSets]

theorem enumerator_by_words (A : J → Finset ι) (z : J → ℂ) (B : Finset J) :
    weightEnumerator A z B = ∑ T ∈ kernelSets A B, ∏ k ∈ T, z k := by
  rw [kernelSets, sum_filter, weightEnumerator]

variable [DecidableEq J]

theorem kernelSets_erase (A : J → Finset ι) (B : Finset J) (j : J) :
    kernelSets A (B.erase j) = (kernelSets A B).filter (j ∉ ·) := by
  ext T
  simp only [mem_kernelSets, mem_filter, subset_erase]
  tauto

/-- All columns which have the same bit as j on every satisfying assignment. -/
def equalBits (A : J → Finset ι) (B : Finset J) (j : J) :=
  B.filter fun k => ∀ T ∈ kernelSets A B, j ∈ T ↔ k ∈ T

@[simp] theorem mem_equalBits :
    k ∈ equalBits A B j ↔ k ∈ B ∧ ∀ T ∈ kernelSets A B, j ∈ T ↔ k ∈ T := by
  simp [equalBits]

theorem erase_equal (hk : k ∈ equalBits A B j) (z : J → ℂ) :
    weightEnumerator A z (B.erase j) = weightEnumerator A z (B.erase k) := by
  rw [enumerator_by_words, enumerator_by_words, kernelSets_erase, kernelSets_erase,
    filter_congr (fun T hT => not_congr ((mem_equalBits.mp hk).2 T hT))]

omit [DecidableEq J] in
theorem pair_bits (hr : rowWeight A B i = 2) (hk : i ∈ A k)
    (ht : T ∈ kernelSets A B) (hkt : k ∈ T) :
    B.filter (fun l => i ∈ A l) = T.filter (fun l => i ∈ A l) := by
  obtain ⟨hb,he⟩ := mem_kernelSets.mp ht
  have hp := card_pos.mpr (show (T.filter (fun l => i ∈ A l)).Nonempty from
    ⟨k, mem_filter.mpr ⟨hkt,hk⟩⟩)
  have he' := (Nat.even_iff.mp (he i))
  unfold rowWeight at hr he'
  exact (eq_of_subset_of_card_le (filter_subset_filter _ hb) (by omega)).symm

theorem equalBits_word
    (hp : ∀ k ∈ equalBits A B j, ∀ i ∈ A k, rowWeight A B i = 2) :
    equalBits A B j ∈ kernelSets A B := by
  have hs : equalBits A B j ⊆ B := filter_subset _ _
  refine mem_kernelSets.mpr ⟨hs, fun i => ?_⟩
  let R := (equalBits A B j).filter fun l => i ∈ A l
  rcases R.eq_empty_or_nonempty with h|⟨k,hk⟩
  · change Even R.card
    simp [h]
  obtain ⟨hk, hi⟩ := mem_filter.mp hk
  have hr := hp k hk i hi
  obtain ⟨hb,he⟩ := mem_equalBits.mp hk
  have h : R = B.filter fun l => i ∈ A l := by
    refine Subset.antisymm (filter_subset_filter _ hs) ?_
    intro l hl
    obtain ⟨hl,hil⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨mem_equalBits.mpr ⟨hl, fun T ht => (he T ht).trans ?_⟩,hil⟩
    constructor
    · intro h
      have hh := pair_bits hr hi ht h
      exact (mem_filter.mp (hh ▸ mem_filter.mpr ⟨hl,hil⟩ : l ∈ T.filter fun a => i ∈ A a)).1
    · intro h
      have hh := pair_bits hr hil ht h
      exact (mem_filter.mp (hh ▸ mem_filter.mpr ⟨hb,hi⟩ : k ∈ T.filter fun a => i ∈ A a)).1
  change Even R.card
  rw [h, show (B.filter (fun k => i ∈ A k)).card = 2 from hr]
  exact even_two

omit [Fintype ι] in
theorem rowWeight_union (A : J → Finset ι) (i : ι) (hd : Disjoint T C) :
    rowWeight A (T ∪ C) i = rowWeight A T i + rowWeight A C i := by
  rw [rowWeight, filter_union, card_union_of_disjoint
    (hd.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

theorem equalBits_factor (hj : j ∈ B) (hc : equalBits A B j ∈ kernelSets A B)
    (z : J → ℂ) :
    weightEnumerator A z B = weightEnumerator A z (B.erase j) *
      (1 + ∏ k ∈ equalBits A B j, z k) := by
  let D := equalBits A B j
  have hjd : j ∈ D := mem_equalBits.mpr ⟨hj,fun _ _ => Iff.rfl⟩
  have hdis (T : Finset J) (ht : T ∈ kernelSets A (B.erase j)) : Disjoint T D := by
    rw [kernelSets_erase] at ht
    obtain ⟨ht, hn⟩ := mem_filter.mp ht
    exact disjoint_left.mpr fun k hkt hkd => hn (((mem_equalBits.mp hkd).2 T ht).mpr hkt)
  have hpart : (∑ T ∈ kernelSets A B with j ∈ T, ∏ k ∈ T, z k) =
      (∑ T ∈ kernelSets A (B.erase j), ∏ k ∈ T, z k) * ∏ k ∈ D, z k := by
    rw [sum_mul]
    symm
    apply sum_bij (fun T _ => T ∪ D)
    · intro T ht
      obtain ⟨ht',he⟩ := mem_kernelSets.mp ht
      obtain ⟨hd,hde⟩ := mem_kernelSets.mp hc
      refine mem_filter.mpr ⟨mem_kernelSets.mpr ⟨union_subset
        (ht'.trans (erase_subset _ _)) hd, fun i => ?_⟩, mem_union_right _ hjd⟩
      rw [rowWeight_union A i (hdis T ht)]
      exact (he i).add (hde i)
    · intro T ht V hv he
      simpa only [union_sdiff_cancel_right (hdis T ht),union_sdiff_cancel_right (hdis V hv)]
        using congrArg (· \ D) he
    · intro T ht
      obtain ⟨ht,hjt⟩ := mem_filter.mp ht
      have hd : D ⊆ T := fun k hk => ((mem_equalBits.mp hk).2 T ht).mp hjt
      refine ⟨T \ D, mem_kernelSets.mpr ⟨subset_erase.mpr
        ⟨sdiff_subset.trans (mem_kernelSets.mp ht).1,
          fun h => (mem_sdiff.mp h).2 hjd⟩, fun i => ?_⟩, sdiff_union_of_subset hd⟩
      have he := (mem_kernelSets.mp ht).2 i
      have hh := rowWeight_union A i (show Disjoint (T \ D) D from sdiff_disjoint)
      rw [sdiff_union_of_subset hd] at hh
      have hde : Even (rowWeight A D i) := (mem_kernelSets.mp hc).2 i
      rw [Nat.even_iff] at he hde ⊢
      omega
    · intro T ht
      exact (prod_union (hdis T ht)).symm
  rw [enumerator_by_words, ← sum_filter_add_sum_filter_not (kernelSets A B) (j ∈ ·),
    hpart, ← kernelSets_erase, ← enumerator_by_words]
  dsimp only [D]
  ring

variable {z : J → ℂ}

/-- The deleted ratio H, before taking H/(1+H). -/
def markedRatio (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (j : J) (t : ℂ) :=
  t * z j * response A (fun k a => a * z k) (B.erase j) (A j) t

theorem markedRatio_eq (z : J → ℂ) (hj : j ∈ B) (t : ℂ) :
    markedRatio A z B j t =
      (radial A z B t - radial A z (B.erase j) t) / radial A z (B.erase j) t := by
  rw [markedRatio, response, ratio, radial_eq, radial_eq, partition_erase hj,
    add_sub_cancel_left, mul_div_assoc]

theorem markedRatio_analytic (A : J → Finset ι) (z : J → ℂ) (B : Finset J) (j : J) :
    AnalyticAt ℂ (markedRatio A z B j) 0 :=
  (analyticAt_id.fun_mul analyticAt_const).fun_mul
    (analytic_response _ _ _ (fun k => analyticAt_id.fun_mul analyticAt_const) (by simp))

theorem markedRatio_mass {p : J → ι → ℝ} (ht : Trimmed A z B) (hj : j ∈ B)
    (hp : IsPacking A (B.erase j) (A j) (p j)) (K : ℕ) :
    mass K (markedRatio A z B j) ≤ columnBudget A z B p j := by
  let w (k : J) (t : ℂ) := t * z k
  have hw (k : J) : AnalyticAt ℂ (w k) 0 := analyticAt_id.fun_mul analyticAt_const
  have hw₀ (k : J) : w k 0 = 0 := by simp [w]
  exact (mass_mul K (hw j) (analytic_response _ _ _ hw hw₀)).trans
    (mul_le_mul (mass_linear _ _)
      (response_mass (ht.subset (erase_subset j B)) (ht j hj) hp hw hw₀
        (fun k => mass_linear K _)) (mass_nonneg _ _) (norm_nonneg _))

theorem markedRatio_equal (hj : j ∈ B) (hk : k ∈ equalBits A B j) :
    markedRatio A z B j = markedRatio A z B k := by
  funext t
  rw [markedRatio_eq z hj, markedRatio_eq z (mem_equalBits.mp hk).1]
  simp only [radial, erase_equal hk]

theorem markedRatio_monomial (hj : j ∈ B) (hc : equalBits A B j ∈ kernelSets A B) :
    markedRatio A z B j =ᶠ[𝓝 0]
      fun t => t ^ (equalBits A B j).card * ∏ k ∈ equalBits A B j, z k := by
  have hh : ∀ᶠ t in 𝓝 (0 : ℂ), radial A z (B.erase j) t ≠ 0 :=
    (differentiable_radial A z (B.erase j)).continuous.continuousAt.eventually_ne (by simp)
  filter_upwards [hh] with t hn
  rw [markedRatio_eq z hj, div_eq_iff hn]
  unfold radial
  rw [equalBits_factor hj hc, prod_mul_distrib, prod_const]
  ring

theorem markedRatio_small (ht : Trimmed A z B) (hj : j ∈ B)
    (hi : i ∈ A j) (hr : rowWeight A B i ≠ 2) (K : ℕ) :
    mass K (markedRatio A z B j) ≤ √2 - 1 := by
  let U (_ : J) : Finset ι := {i}
  have hu : U j ⊆ A j := singleton_subset_iff.mpr hi
  have hp : IsPacking A (B.erase j) (A j) (fun l => if l ∈ U j then 1 else 0) :=
    packing_of_disjoint hu (fun _ _ => (card_le_card inter_subset_left).trans
      (card_singleton i).le)
  refine (markedRatio_mass (p := fun k l => if l ∈ U k then 1 else 0) ht hj hp K).trans ?_
  rw [columnBudget_indicator U hu, show U j = {i} from rfl, prod_singleton]
  by_cases hw : 3 ≤ rowWeight A B i
  · exact trimmed_triple ht hj hi hw
  have h₀ : angle A z (B.erase j) i = 0 := by
    refine sum_eq_zero fun k hk => ite_eq_right fun hk' => ?_
    have h : 1 < (B.filter fun a => i ∈ A a).card := one_lt_card.mpr ⟨k, mem_filter.mpr ⟨mem_of_mem_erase hk, hk'⟩,
      j, mem_filter.mpr ⟨hj,hi⟩, (mem_erase.mp hk).1⟩
    unfold rowWeight at hw hr
    omega
  rw [h₀, tan_zero, mul_zero]
  nlinarith [sqrt_nonneg (2 : ℝ), sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Either a small mass bound or a single monomial, even without reducing
the matrix. This concerns the original radial parameter and all its powers. -/
theorem markedRatio_cases (ht : Trimmed A z B) (hj : j ∈ B) :
    (∀ K, mass K (markedRatio A z B j) ≤ √2 - 1) ∨
    ∃ (d : ℕ) (c : ℂ), 0 < d ∧
      markedRatio A z B j =ᶠ[𝓝 0] fun t => t ^ d * c := by
  by_cases hp : ∀ k ∈ equalBits A B j, ∀ i ∈ A k, rowWeight A B i = 2
  · have hh : j ∈ equalBits A B j := mem_equalBits.mpr ⟨hj, fun _ _ => Iff.rfl⟩
    exact .inr ⟨_, _, card_pos.mpr ⟨j,hh⟩, markedRatio_monomial hj (equalBits_word hp)⟩
  push Not at hp
  obtain ⟨k,hk,i,hi,hr⟩ := hp
  rw [markedRatio_equal hj hk]
  exact .inl (markedRatio_small ht (mem_equalBits.mp hk).1 hi hr)

end FourierInference
