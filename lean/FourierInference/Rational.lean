module

public import FourierInference.LogCertificate

/-!
# Rational angle checks and integral packings

A small executable specification for residual tangents. All comparisons take
place in ℚ. The bridge to the analytic bound includes the exact endpoint 1.
-/

open Finset Real Metric

@[expose] public section

namespace FourierInference

/-- Success returns the tangent of the sum of arctangents. The test rejects
before a pole can be crossed, even if a later tangent would return below one. -/
def checkAngles : List ℚ → Option ℚ
  | [] => some 0
  | x :: xs =>
    match checkAngles xs with
    | none => none
    | some u =>
      if 0 ≤ x ∧ x * u < 1 ∧ x + u ≤ 1 - x * u then
        some ((x + u) / (1 - x * u))
      else none

theorem checkAngles_spec {xs : List ℚ} {t : ℚ} (h : checkAngles xs = some t) :
    0 ≤ t ∧ t ≤ 1 ∧ (xs.map (fun x : ℚ => arctan (x : ℝ))).sum = arctan (t : ℝ) := by
  induction xs generalizing t with
  | nil => simp [checkAngles] at h; simp [← h]
  | cons x xs ih =>
    rw [checkAngles] at h
    cases hu : checkAngles xs with
    | none => simp [hu] at h
    | some u =>
      simp only [hu] at h
      obtain ⟨hu₀, _, he⟩ := ih hu
      split at h
      next hx =>
        obtain ⟨hx₀, hp, hq⟩ := hx
        cases h
        have hpos := sub_pos.mpr hp
        refine ⟨div_nonneg (add_nonneg hx₀ hu₀) hpos.le, (div_le_one hpos).mpr hq, ?_⟩
        rw [List.map_cons, List.sum_cons, he, arctan_add (by exact_mod_cast hp)]
        push_cast
        rfl
      next => contradiction

theorem checkAngles_bound {xs : List ℚ} {t : ℚ} (h : checkAngles xs = some t) :
    (xs.map (fun x : ℚ => arctan (x : ℝ))).sum ≤ π / 4 ∧
      tan (xs.map (fun x : ℚ => arctan (x : ℝ))).sum = (t : ℝ) := by
  obtain ⟨_, ht, he⟩ := checkAngles_spec h
  rw [he, tan_arctan]
  exact ⟨(arctan_mono (by exact_mod_cast ht : (t : ℝ) ≤ 1)).trans_eq arctan_one, rfl⟩

example : checkAngles [1/2, 1/3] = some 1 := by norm_num [checkAngles]
example : checkAngles [1/2, 1/3, 1/1000] = none := by norm_num [checkAngles]

noncomputable section

variable {ι J : Type*} [DecidableEq ι] {A : J → Finset ι} {z : J → ℂ}
  {B : Finset J} {S T : Finset ι}

theorem angle_of_check {v : J → ℚ} (hv : ∀ j ∈ B, ‖z j‖ = (v j : ℝ))
    {i : ι} {t : ℚ}
    (h : checkAngles ((B.filter fun j => i ∈ A j).toList.map v) = some t) :
    angle A z B i ≤ π / 4 ∧ tan (angle A z B i) = (t : ℝ) := by
  classical
  have he : angle A z B i =
      (((B.filter fun j => i ∈ A j).toList.map v).map fun x : ℚ => arctan (x : ℝ)).sum := by
    rw [angle, ← sum_filter, List.map_map, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
    exact sum_congr rfl fun j hj => by rw [hv j (mem_filter.mp hj).1]; rfl
  rw [he]
  exact checkAngles_bound h

/-- A rational lower bound on the sharp uniform radius can be certified by
one list of the length of a maximally trimmed row. -/
theorem radius_of_check {r : ℕ} (hr : 2 ≤ r) {x t : ℚ} (hx : 0 ≤ x)
    (h : checkAngles (List.replicate (r - 1) x) = some t) : (x : ℝ) ≤ radius r := by
  have ha := (checkAngles_bound h).1
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at ha
  have hm : 0 < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : arctan (x : ℝ) ≤ π / (4 * ((r - 1 : ℕ) : ℝ)) := by
    rw [← div_div, le_div_iff₀ hm, mul_comm]
    exact ha
  have hy : 0 ≤ arctan (x : ℝ) := arctan_nonneg.mpr (by exact_mod_cast hx)
  have hz := radius_angle hr
  simpa only [tan_arctan, radius] using strictMonoOn_tan.monotoneOn
    (mem_tan_interval hy (he.trans hz.2)) (mem_tan_interval hz.1.le hz.2) he

/-- Uniform weight 1/c on rows with residual column multiplicities at most c.
The two scans used by the counting command have c = 1 and c = 2. -/
theorem packing_of_capacity {c : ℕ} (hc : 0 < c) (hs : S ⊆ T)
    (h : ∀ j ∈ B, (S ∩ A j).card ≤ c) :
    IsPacking A B T (fun i => if i ∈ S then (c : ℝ)⁻¹ else 0) := by
  refine ⟨fun i => by dsimp; split <;> positivity, ?_⟩
  intro j hj
  have he : (T ∩ A j).filter (fun i => i ∈ S) = S ∩ A j := by
    ext i
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs h.1, h.2⟩, h.1⟩⟩
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact_mod_cast h j hj

/-- A selected set of rows with pairwise disjoint residual supports gives
a 0-1 fractional packing. -/
theorem packing_of_disjoint (hs : S ⊆ T) (h : ∀ j ∈ B, (S ∩ A j).card ≤ 1) :
    IsPacking A B T (fun i => if i ∈ S then 1 else 0) := by
  simpa only [Nat.cast_one, inv_one] using
    (packing_of_capacity (by decide : 0 < 1) hs h)

variable [DecidableEq J]

/-- At each row, checking the deletion of a smallest incident activity suffices. -/
theorem trimmed_of_min (h : ∀ i, (∃ j ∈ B, i ∈ A j) →
    ∃ k ∈ B, i ∈ A k ∧ (∀ j ∈ B, i ∈ A j → ‖z k‖ ≤ ‖z j‖) ∧
      angle A z (B.erase k) i ≤ π / 4) : Trimmed A z B := by
  intro j hj i hi
  obtain ⟨k, hk, hik, hmin, hle⟩ := h i ⟨j, hj, hi⟩
  have he := (angle_erase (z := z) hj hi).symm.trans (angle_erase hk hik)
  linarith [arctan_mono (hmin j hj hi)]

/-- The selected sites are precisely the factors appearing in the product. -/
theorem columnBudget_indicator (U : J → Finset ι) {j : J} (h : U j ⊆ A j) :
    columnBudget A z B (fun k i => if i ∈ U k then 1 else 0) j =
    ‖z j‖ * ∏ i ∈ U j, tan (angle A z (B.erase j) i) := by
  unfold columnBudget
  have he : (A j).filter (fun i => i ∈ U j) = U j := by
    ext i
    exact mem_filter.trans ⟨And.right, fun hi => ⟨h hi, hi⟩⟩
  congr 1
  conv_rhs => rw [← he, prod_filter]
  apply prod_congr rfl
  intro i _
  split <;> simp_all only [↓reduceIte, Real.rpow_zero, Real.rpow_one]

/-- The real part controls log modulus without choosing a principal branch. -/
theorem IsLogBranch.real_error {W L : ℂ → ℂ} (hL : IsLogBranch W L)
    {q : ℂ} (hq : ‖q‖ < 1) {T : ℂ} {E : ℝ} (h : ‖L q - T‖ ≤ E) :
    |Real.log ‖W q‖ - T.re| ≤ E := by
  have hq' : q ∈ ball (0 : ℂ) 1 := by simpa [mem_ball] using hq
  rw [← hL.exp_eq q hq', Complex.norm_exp, Real.log_exp, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

variable [Fintype ι]

/-- With real (possibly signed) activities, continuation from zero fixes the sign. -/
theorem radial_real_pos {w : J → ℝ} (ht : Trimmed A (fun j => w j) B)
    (hz : ∀ j ∈ B, ‖(w j : ℂ)‖ < 1) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 < (radial A (fun j => w j) B q).re ∧
    ‖radial A (fun j => w j) B q‖ = (radial A (fun j => w j) B q).re := by
  let W := radial A (fun j => w j) B
  have hr (t : ℝ) : ((W t).re : ℂ) = W t := by
    apply Complex.conj_eq_iff_re.mp
    unfold W radial weightEnumerator
    rw [map_sum]
    apply sum_congr rfl
    intro T _
    split <;> simp [map_prod]
  have hc : Continuous (fun t : ℝ => (W t).re) :=
    Complex.continuous_re.comp
      ((differentiable_radial A (fun j => w j) B).continuous.comp Complex.continuous_ofReal)
  have hp : 0 < (W q).re := by
    by_contra! h
    have h₀ : 0 ≤ (W (0 : ℝ)).re := by simp [W]
    obtain ⟨t, hti, htz⟩ := intermediate_value_Icc' hq hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (W q).re (W (0 : ℝ)).re from ⟨h, h₀⟩)
    have ht' : ‖(t : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hti.1] using hti.2.trans hq'
    apply ht.radial_ne_zero hz ht'
    change W t = 0
    change (W t).re = 0 at htz
    rw [← hr t, htz, Complex.ofReal_zero]
  refine ⟨hp, ?_⟩
  change ‖W q‖ = (W q).re
  calc
    ‖W q‖ = ‖((W q).re : ℂ)‖ := congrArg norm (hr q).symm
    _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]

/-- A real log interval under the discrete packing condition used by the CLI. -/
theorem real_log_certificate {w : J → ℝ} (ht : Trimmed A (fun j => w j) B)
    (hz : ∀ j ∈ B, ‖(w j : ℂ)‖ < 1)
    (U : J → Finset ι) (hU : ∀ j ∈ B, U j ⊆ A j)
    (hd : ∀ j ∈ B, ∀ k ∈ B.erase j, (U j ∩ A k).card ≤ 1) :
    ∃ L, IsLogBranch (radial A (fun j => w j) B) L ∧
      ∀ q : ℝ, 0 ≤ q → q < 1 → ∀ K : ℕ,
        |Real.log (radial A (fun j => w j) B q).re - (truncation L K q).re| ≤
          tailBound (∑ j ∈ B, |w j| * ∏ i ∈ U j,
            tan (angle A (fun k => w k) (B.erase j) i)) q K := by
  obtain ⟨L, hL, h⟩ := log_certificate ht hz (p := fun j i => if i ∈ U j then 1 else 0)
    (fun j hj => packing_of_disjoint (hU j hj) (hd j hj))
  refine ⟨L, hL, ?_⟩
  intro q hq hq' K
  have he : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
  have hn := he.trans_lt hq'
  have hb := hL.real_error hn (h q hn K)
  rw [(radial_real_pos ht hz hq hq'.le).2, he] at hb
  refine hb.trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [columnBudget_indicator U (hU j hj), Complex.norm_real, Real.norm_eq_abs]

end
end FourierInference
