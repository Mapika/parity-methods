module

public import FourierInference.Deletion
public import Mathlib.Analysis.MeanInequalities

/-!
# Fractional packings of a query

An upper bound complementary to the fractional cover lower bound. If a
nonnegative weight vector on queried sites puts mass at most one on every
support, the tangent bounds can be multiplied with these weights as exponents.
-/

open Finset Real
open scoped symmDiff

@[expose] public section

noncomputable section
namespace FourierInference

variable {ι J : Type*} [DecidableEq ι]
variable {A : J → Finset ι} {B : Finset J} {T S : Finset ι} {p : ι → ℝ}

/-- The constraints only charge the selected subset T of the query. -/
def IsPacking (A : J → Finset ι) (B : Finset J) (T : Finset ι) (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ j ∈ B, ∑ i ∈ T ∩ A j, p i ≤ 1

theorem IsPacking.subset (hp : IsPacking A B T p) {C : Finset J} {U : Finset ι}
    (hC : C ⊆ B) (hU : U ⊆ T) : IsPacking A C U p := by
  refine ⟨hp.1, ?_⟩
  intro j hj
  exact (sum_le_sum_of_subset_of_nonneg (inter_subset_inter hU (Subset.refl (A j)))
    (fun i _ _ => hp.1 i)).trans (hp.2 j (hC hj))

/-- Increase one weight until some incident constraint is tight. -/
theorem IsPacking.saturate (hp : IsPacking A B T p) {i : ι} (hi : i ∈ T)
    (ht : ∃ j ∈ B, i ∈ A j) :
    ∃ (q : ι → ℝ) (j : J), IsPacking A B T q ∧ (∀ l, p l ≤ q l) ∧
      j ∈ B ∧ i ∈ A j ∧ ∑ l ∈ T ∩ A j, q l = 1 := by
  have hn : (B.filter (fun j => i ∈ A j)).Nonempty := by
    obtain ⟨j, hj, hij⟩ := ht
    exact ⟨j, mem_filter.mpr ⟨hj, hij⟩⟩
  obtain ⟨j, hj, hm⟩ := exists_max_image _ (fun j => ∑ l ∈ T ∩ A j, p l) hn
  obtain ⟨hj, hij⟩ := mem_filter.mp hj
  let δ := 1 - ∑ l ∈ T ∩ A j, p l
  have hd : 0 ≤ δ := sub_nonneg.mpr (hp.2 j hj)
  let q (l : ι) := p l + if l = i then δ else 0
  have hq (l : ι) : p l ≤ q l := le_add_of_nonneg_right (by split <;> first | exact hd | exact le_rfl)
  have he (k : J) : ∑ l ∈ T ∩ A k, q l = (∑ l ∈ T ∩ A k, p l) +
      (if i ∈ A k then δ else 0) := by
    unfold q
    rw [sum_add_distrib, sum_ite_eq']
    simp [hi]
  refine ⟨q, j, ⟨fun l => (hp.1 l).trans (hq l), ?_⟩, hq, hj, hij, ?_⟩
  · intro k hk
    rw [he]
    split
    next hik =>
      have h := hm k (mem_filter.mpr ⟨hk, hik⟩)
      unfold δ
      linarith
    next => rw [add_zero]; exact hp.2 k hk
  · rw [he, ite_eq_left hij]
    unfold δ
    ring

omit [DecidableEq ι] in
/-- Concavity of the weighted geometric mean in the one direction we need.
Normalise each coordinate by u i + s and apply weighted AM-GM twice. -/
theorem geom_shift {s : ℝ} {u : ι → ℝ} (hs : 0 ≤ s)
    (hu : ∀ i ∈ T, 0 ≤ u i) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i ∈ T, p i = 1) :
    (∏ i ∈ T, u i ^ p i) + s ≤ ∏ i ∈ T, (u i + s) ^ p i := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hd (i : ι) (hi : i ∈ T) := add_pos_of_nonneg_of_pos (hu i hi) hs
  have h₁ := geom_mean_le_arith_mean_weighted T p (fun i => u i / (u i + s))
    (fun i _ => hp i) ht fun i hi => div_nonneg (hu i hi) (hd i hi).le
  have h₂ := geom_mean_le_arith_mean_weighted T p (fun i => s / (u i + s))
    (fun i _ => hp i) ht fun i hi => div_nonneg hs.le (hd i hi).le
  have h := add_le_add h₁ h₂
  rw [← sum_add_distrib] at h
  have he : ∑ i ∈ T, (p i * (u i / (u i + s)) + p i * (s / (u i + s))) = 1 := by
    refine (sum_congr rfl ?_).trans ht
    intro i hi
    rw [← mul_add, ← add_div, div_self (hd i hi).ne', mul_one]
  rw [he] at h
  have h₃ (f : ι → ℝ) (hf : ∀ i ∈ T, 0 ≤ f i) :
      ∏ i ∈ T, (f i / (u i + s)) ^ p i =
        (∏ i ∈ T, f i ^ p i) / ∏ i ∈ T, (u i + s) ^ p i := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun i hi => Real.div_rpow (hf i hi) (hd i hi).le _
  rw [h₃ u hu, h₃ (fun _ => s) (fun _ _ => hs.le), ← rpow_sum_of_pos hs, ht, rpow_one,
    ← add_div] at h
  exact (div_le_one (prod_pos fun i hi => rpow_pos_of_pos (hd i hi) _)).mp h

/-- Reassemble the sites inside and outside the deleted support. -/
private theorem packing_step {s d : ℝ} {u v : ι → ℝ} {D : Finset ι}
    (hs : 0 ≤ s) (hd : 0 < d) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i ∈ T ∩ D, p i = 1)
    (hu : ∀ i ∈ T, 0 ≤ u i) (hv : ∀ i ∈ T, 0 ≤ v i)
    (hin : ∀ i ∈ T ∩ D, u i + s ≤ d * v i) (hout : ∀ i ∈ T \ D, u i = v i) :
    (∏ i ∈ T, u i ^ p i) + s * (∏ i ∈ T \ D, u i ^ p i) ≤
      d * ∏ i ∈ T, v i ^ p i := by
  have he : ∏ i ∈ T \ D, u i ^ p i = ∏ i ∈ T \ D, v i ^ p i := by
    exact prod_congr rfl fun i hi => by rw [hout i hi]
  have h : (∏ i ∈ T ∩ D, u i ^ p i) + s ≤ d * ∏ i ∈ T ∩ D, v i ^ p i := by
    have hu' (i : ι) (hi : i ∈ T ∩ D) := hu i (mem_inter.mp hi).1
    calc
      _ ≤ ∏ i ∈ T ∩ D, (u i + s) ^ p i := geom_shift hs hu' hp ht
      _ ≤ ∏ i ∈ T ∩ D, d ^ p i * v i ^ p i := by
        apply prod_le_prod₀ (fun i hi => rpow_nonneg (add_nonneg (hu' i hi) hs) _)
        intro i hi
        rw [← Real.mul_rpow hd.le (hv i (mem_inter.mp hi).1)]
        exact rpow_le_rpow (add_nonneg (hu' i hi) hs) (hin i hi) (hp i)
      _ = _ := by rw [prod_mul_distrib, ← rpow_sum_of_pos hd, ht, rpow_one]
  rw [← prod_inter_mul_prod_sdiff T D (fun i => u i ^ p i),
    ← prod_inter_mul_prod_sdiff T D (fun i => v i ^ p i), ← add_mul, he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h
    (prod_nonneg fun i hi => rpow_nonneg (hv i (mem_sdiff.mp hi).1) _)

variable [DecidableEq J] {z : J → ℂ}

/-- Fractional packing for any quantity obeying the deletion inequalities. -/
theorem DeletionRule.packing {R : Finset J → Finset ι → ℝ → Prop}
    (hN : DeletionRule A z R) (ht : Trimmed A z B)
    (hS : ∀ i ∈ S, angle A z B i ≤ π / 4) (hT : T ⊆ S) (hp : IsPacking A B T p) :
    R B S (∏ i ∈ T, tan (angle A z B i) ^ p i) := by
  induction B using Finset.strongInductionOn generalizing S T p with
  | _ B ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simpa only [prod_empty] using hN.coarse ht hS
    let v (i : ι) := tan (angle A z B i)
    have hv (i : ι) (hi : i ∈ T) : 0 ≤ v i :=
      tan_budget_nonneg (angle_nonneg _ _ _ _) (hS i (hT hi))
    by_cases h : ∃ j ∈ B, a ∈ A j
    case neg =>
      push Not at h
      exact hN.untouched (hT ha) h (prod_nonneg fun i hi => rpow_nonneg (hv i hi) _)
    obtain ⟨q, j, hq, hpq, hj, haj, hjq⟩ := hp.saturate ha h
    have hprod : ∏ i ∈ T, v i ^ q i ≤ ∏ i ∈ T, v i ^ p i := by
      apply prod_le_prod₀ (fun i hi => rpow_nonneg (hv i hi) _)
      intro i hi
      exact rpow_le_rpow_of_exponent_ge' (hv i hi)
        (tan_budget_le_one (angle_nonneg _ _ _ _) (hS i (hT hi))) (hp.1 i) (hpq i)
    apply hN.weaken (prod_nonneg fun i hi => rpow_nonneg (hv i hi) _) hprod
    let u (i : ι) := tan (angle A z (B.erase j) i)
    have ht' := ht.subset (erase_subset j B)
    have hS' : ∀ i ∈ S, angle A z (B.erase j) i ≤ π / 4 :=
      fun i hi => (angle_mono z i (erase_subset j B)).trans (hS i hi)
    have hd' : ∀ i ∈ S ∆ A j, angle A z (B.erase j) i ≤ π / 4 := by
      intro i hi
      rcases mem_symmDiff.mp hi with h | h
      · exact hS' i h.1
      · exact ht j hj i h.1
    have hsd : T \ A j ⊆ S ∆ A j := by
      intro i hi
      obtain ⟨hi, ha'⟩ := mem_sdiff.mp hi
      exact mem_symmDiff.mpr (.inl ⟨hT hi, ha'⟩)
    have h₁ := ih _ (erase_ssubset hj) ht' hS' hT
      (hq.subset (erase_subset j B) (Subset.refl T))
    have h₂ := ih _ (erase_ssubset hj) ht' hd' hsd
      (hq.subset (erase_subset j B) sdiff_subset)
    have hu (i : ι) (hi : i ∈ T) : 0 ≤ u i :=
      tan_budget_nonneg (angle_nonneg _ _ _ _) (hS' i (hT hi))
    obtain ⟨l, hl, hmin⟩ := exists_min_image (T ∩ A j) u ⟨a, mem_inter.mpr ⟨ha, haj⟩⟩
    let d := 1 - ‖z j‖ * u l
    have hstep (i : ι) (hi : i ∈ T ∩ A j) :=
      angle_step (angle_nonneg _ _ _ _) (norm_nonneg _)
        (angle_erase hj (mem_inter.mp hi).2) (hS i (hT (mem_inter.mp hi).1))
    have hd : 0 < d := (hstep l hl).1
    have hden := hN.single ht' (A j) (ht j hj) l (mem_inter.mp hl).2
    have hin (i : ι) (hi : i ∈ T ∩ A j) : u i + ‖z j‖ ≤ d * v i := by
      change tan (angle A z (B.erase j) i) + _ ≤ _
      rw [← (hstep i hi).2.1, mul_comm d]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left (hmin i hi) (norm_nonneg _)) _)
        (hv i (mem_inter.mp hi).1)
    have hout (i : ι) (hi : i ∈ T \ A j) : u i = v i := by
      unfold v u
      rw [angle_erase_of_notMem hj (mem_sdiff.mp hi).2]
    have hbound := packing_step (norm_nonneg _) hd hq.1 hjq hu hv hin hout
    have hqtr := feedback_le_quarter (norm_nonneg _) (hu l (mem_inter.mp hl).1)
      (tan_budget_le_one (angle_nonneg _ _ _ _) (hS l (hT (mem_inter.mp hl).1)))
      hd (hstep l hl).2.1
    exact hN.step hj (hu l (mem_inter.mp hl).1)
      (prod_nonneg fun i hi => rpow_nonneg (hv i hi) _)
      (prod_nonneg fun i hi => rpow_nonneg (hu i hi) _)
      (prod_nonneg fun i hi => rpow_nonneg (hu i (mem_sdiff.mp hi).1) _)
      hd (hqtr.trans (by norm_num)) hden h₁ h₂ hbound

variable [Fintype ι]

/-- Fractional packing bound, without any division by the partition function.
The hypotheses on sites outside T matter for the coarse moments in the induction. -/
theorem Trimmed.packing (ht : Trimmed A z B) (hS : ∀ i ∈ S, angle A z B i ≤ π / 4)
    (hT : T ⊆ S) (hp : IsPacking A B T p) :
    ‖moment A z B S‖ ≤ (∏ i ∈ T, tan (angle A z B i) ^ p i) * ‖moment A z B ∅‖ :=

  moment_hasDeletion.rule.packing ht hS hT hp

end FourierInference
