module

public import FourierInference.ActiveRow

/-!
# Delaying the start of each column's log remainder

A packing for the residual query bounds the modulus. Its total weight also
bounds the first possible degree. The two packings can be chosen independently.
-/

open Finset Metric Real

@[expose] public section

noncomputable section
namespace FourierInference

/-- A factor of t^(d+1) kills every coefficient through degree d. -/
theorem coeff_zero_of_factor {f g : ℂ → ℂ} {n d : ℕ} (h : n ≤ d)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hg : DifferentiableOn ℂ g (closedBall 0 1))
    (he : ∀ t, f t = t ^ (d + 1) * g t) : coeff f n = 0 := by
  let k := d + 1 - n
  have hk : 0 < k := by unfold k; omega
  have ha : k + n = d + 1 := by unfold k; omega
  let G (t : ℂ) := t ^ k * g t
  have hc : DiffContOnCl ℂ G (ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact (((differentiableOn_id.pow k).mul hg).mono closure_ball_subset_closedBall).diffContOnCl
  rw [coeff_eq_circleAverage hf, circleAverage_congr_sphere (f₂ := G) ?_, hc.circleAverage]
  · simp [G, zero_pow hk.ne']
  · intro t ht
    have hn : ‖t‖ = 1 := by simpa [mem_sphere] using ht
    have ht' : t ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    change f t / t ^ n = t ^ k * g t
    rw [he, ← ha, pow_add, div_eq_iff (pow_ne_zero _ ht')]
    ring

variable {ι J : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
variable {A : J → Finset ι} {B : Finset J} {z : J → ℂ} {j : J}

/-- The extra factor from differentiation makes the first possible
degree one greater than the rounded-up packing mass after deletion. -/
theorem contribution_coeff_zero (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    {p : ι → ℝ} (hp : IsPacking A (B.erase j) (A j) p) {n : ℕ}
    (hn : n ≤ ⌈∑ i ∈ A j, p i⌉₊) : coeff (contribution A z B j) n = 0 := by
  let d := ⌈∑ i ∈ A j, p i⌉₊
  let g (t : ℂ) := z j * shiftedPoly A z (B.erase j) (A j) d t / radial A z B t
  refine coeff_zero_of_factor (g := g) hn (differentiableOn_contribution ht hz j) ?_ ?_
  · refine DifferentiableOn.div ?_ (differentiable_radial A z B).differentiableOn ?_
    · exact (Differentiable.const_mul (differentiable_shiftedPoly z d) (z j)).differentiableOn
    · exact fun _ h => ht.radial_ne_zero hz (by simpa [mem_closedBall] using h)
  · intro t
    unfold contribution g d
    rw [hp.moment_factor z le_rfl t, pow_succ]
    ring

/-- Majorant for a Taylor series tail, zero through degree d. Index zero
corresponds to degree K+1, the first degree omitted from the approximation. -/
def delayedTerm (C q : ℝ) (K d i : ℕ) : ℝ :=
  if d < i + (K + 1) then C / ((max K d : ℕ) + 1 : ℝ) * q ^ (i + (K + 1)) else 0

theorem delayedTerm_sum (C : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (K d : ℕ) :
    HasSum (delayedTerm C q K d) (tailBound C q (max K d)) := by
  let m := max K d
  let l := m - K
  have he : l + (K + 1) = m + 1 := by unfold l m; omega
  rw [← hasSum_nat_add_iff' l, sum_eq_zero, sub_zero]
  · have hg := (hasSum_geometric_of_lt_one hq hq').mul_right
      (C / ((m : ℝ) + 1) * q ^ (m + 1))
    have hb : tailBound C q m = (1 - q)⁻¹ * (C / ((m : ℝ) + 1) * q ^ (m + 1)) := by
      unfold tailBound
      rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
      ring
    rw [hb]
    refine hg.congr_fun ?_
    intro i
    have hh : d < i + (m + 1) := by unfold m; omega
    rw [delayedTerm, Nat.add_assoc, he, ite_eq_left hh, pow_add]
    unfold m
    ring
  · intro i hi
    have := mem_range.mp hi
    exact ite_eq_right (by unfold l m at *; omega)

theorem delayed_bound {f : ℂ → ℂ} {C : ℝ} {d : ℕ}
    (hc : ∀ n : ℕ, 0 < n → ‖coeff f n‖ ≤ C)
    (hz : ∀ n ≤ d, coeff f n = 0) (q : ℂ) (K i : ℕ) :
    ‖coeff f (i + (K + 1)) / ((i + (K + 1) : ℕ) : ℂ) * q ^ (i + (K + 1))‖ ≤
      delayedTerm C ‖q‖ K d i := by
  let n := i + (K + 1)
  have hn : 0 < n := by unfold n; omega
  rw [delayedTerm]
  split
  next h =>
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hle : (max K d : ℕ) + 1 ≤ n := by unfold n; omega
    have hle' : ((max K d : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hle
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hle').trans
      (div_le_div_of_nonneg_right (hc n hn) (by positivity))
  next h => simp [hz _ (le_of_not_gt h)]

/-- Sum the bounds from each column only from its first possible omitted
degree. The weight systems p and w may coincide or be optimised separately. -/
theorem delayed_log_certificate (ht : Trimmed A z B) (hz : ∀ j ∈ B, ‖z j‖ < 1)
    {p w : J → ι → ℝ} (hp : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (p j))
    (hw : ∀ j ∈ B, IsPacking A (B.erase j) (A j) (w j)) :
    ∃ L, IsLogBranch (radial A z B) L ∧ ∀ q : ℂ, ‖q‖ < 1 → ∀ K : ℕ,
      ‖L q - truncation L K q‖ ≤ ∑ j ∈ B,
        tailBound (columnBudget A z B p j) ‖q‖ (max K ⌈∑ i ∈ A j, w j i⌉₊) := by
  let f := contribution A z B
  let C := columnBudget A z B p
  let d (j : J) := ⌈∑ i ∈ A j, w j i⌉₊
  have hn (t : ℂ) (h : t ∈ ball (0 : ℂ) 1) : radial A z B t ≠ 0 :=
    ht.radial_ne_zero hz (by simpa [mem_closedBall] using ball_subset_closedBall h)
  obtain ⟨L, hL⟩ := exists_logBranch (differentiable_radial A z B) (radial_zero _ _ _) hn
  have hf (j : J) (_ : j ∈ B) : DifferentiableOn ℂ (f j) (closedBall 0 1) :=
    differentiableOn_contribution ht hz j
  have hc (j : J) (hj : j ∈ B) (n : ℕ) (hn' : 0 < n) : ‖coeff (f j) n‖ ≤ C j := by
    obtain ⟨h₁, h₂⟩ := columnBudget_bounds ht hj (hp j hj)
    refine norm_coeff_le (hf j hj) (by simp [f, contribution]) h₁
      (h₂.trans (hz j hj).le) ?_ hn'
    intro t h
    exact contribution_disk ht hz hj (hp j hj) (by simpa [mem_sphere] using h)
  refine ⟨L, hL, ?_⟩
  intro q hq K
  have hs := (hasSum_nat_add_iff' (K + 1)).mpr (taylor_sum hL.differentiableOn hq)
  have hg := hasSum_sum (s := B) (f := fun j => delayedTerm (C j) ‖q‖ K (d j))
    (fun j _ => delayedTerm_sum (C j) (norm_nonneg q) hq K (d j))
  refine hs.norm_le_of_bounded hg ?_
  intro i
  let n := i + (K + 1)
  have hn' : 0 < n := by unfold n; omega
  have he : coeff L n = (∑ j ∈ B, coeff (f j) n) / (n : ℂ) := by
    rw [eq_div_iff (by exact_mod_cast hn'.ne' : (n : ℂ) ≠ 0), mul_comm,
      ← coeff_mul_deriv hL.differentiableOn hn']
    exact hL.coeff_sum (fun t _ => sum_contribution A z B t) hf n
  rw [he, Finset.sum_div, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j hj
  exact delayed_bound (hc j hj) (fun _ h => contribution_coeff_zero ht hz (hw j hj) h) q K i

/-- Real specialization when both packings use the same disjoint rows. -/
theorem delayed_real_certificate {y : J → ℝ} (ht : Trimmed A (fun j => y j) B)
    (hz : ∀ j ∈ B, ‖(y j : ℂ)‖ < 1)
    (U : J → Finset ι) (hU : ∀ j ∈ B, U j ⊆ A j)
    (hd : ∀ j ∈ B, ∀ k ∈ B.erase j, (U j ∩ A k).card ≤ 1) :
    ∃ L, IsLogBranch (radial A (fun j => y j) B) L ∧
      ∀ q : ℝ, 0 ≤ q → q < 1 → ∀ K : ℕ,
        |Real.log (radial A (fun j => y j) B q).re - (truncation L K q).re| ≤
          ∑ j ∈ B, tailBound (|y j| * ∏ i ∈ U j,
            tan (angle A (fun k => y k) (B.erase j) i)) q (max K (U j).card) := by
  let p (j : J) (i : ι) : ℝ := if i ∈ U j then 1 else 0
  have hp (j : J) (hj : j ∈ B) : IsPacking A (B.erase j) (A j) (p j) :=
    packing_of_disjoint (hU j hj) (hd j hj)
  obtain ⟨L, hL, h⟩ := delayed_log_certificate ht hz hp hp
  refine ⟨L, hL, ?_⟩
  intro q hq hq' K
  have he : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
  have hn := he.trans_lt hq'
  have hb := hL.real_error hn (h q hn K)
  rw [(radial_real_pos ht hz hq hq'.le).2, he] at hb
  refine hb.trans_eq (sum_congr rfl ?_)
  intro j hj
  have hf : (A j).filter (fun i => i ∈ U j) = U j := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hU j hj)]
  unfold p
  rw [columnBudget_indicator U (hU j hj), Complex.norm_real, Real.norm_eq_abs, sum_boole,
    hf, Nat.ceil_natCast]

end FourierInference
