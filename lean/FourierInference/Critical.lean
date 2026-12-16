module

public import FourierInference.Discount

/-!
# Sharp discount threshold from the second power

At the largest admissible mass D, the comparison for the second
power has a double zero at x = y / D, with D = 1 - y + y^2.
-/

open Real Set

@[expose] public section

noncomputable section
namespace FourierInference

theorem exists_discount_root :
    ∃ y : ℝ, 1/2 < y ∧ y < 2/3 ∧ (1-y)*(1-y+y^2)*exp (2*y) = 1 := by
  let f (y : ℝ) := (1-y)*(1-y+y^2)*exp (2*y)
  have hlo : 1 < f (1/2) := by
    norm_num [f]
    linarith [exp_one_gt_d9]
  have hhi : f (2/3) < 1 := by
    have hu : exp (4/3) < 27/7 := by
      apply (pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num) (by decide : 3 ≠ 0)).mp
      rw [← exp_nat_mul, show (↑(3:ℕ) : ℝ)*(4/3) = ↑(4:ℕ)*1 by norm_num, exp_nat_mul]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4)
        (by norm_num)
    unfold f
    rw [show (2 : ℝ)*(2/3) = 4/3 by ring]
    linarith
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/2 ≤ 2/3)
    (show ContinuousOn f _ by unfold f; fun_prop) (show (1:ℝ) ∈ Icc _ _ from ⟨hhi.le,hlo.le⟩)
  refine ⟨y,lt_of_le_of_ne hy.1 ?_,lt_of_le_of_ne hy.2 ?_,he⟩
  · intro h
    rw [← h] at he
    linarith
  · intro h
    rw [h] at he
    linarith

def discountRoot : ℝ := exists_discount_root.choose

def discountLimit := 1 - discountRoot + discountRoot^2

theorem discountRoot_spec :
    1/2 < discountRoot ∧ discountRoot < 2/3 ∧
      (1-discountRoot)*discountLimit*exp (2*discountRoot) = 1 :=
  exists_discount_root.choose_spec

theorem discountLimit_bounds :
    0 < discountRoot ∧ discountRoot < discountLimit ∧ discountLimit ≤ 7/9 := by
  obtain ⟨hl,hu,_⟩ := discountRoot_spec
  unfold discountLimit
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

theorem discount_touch :
    discountGap discountLimit 1 (discountRoot / discountLimit) = 0 := by
  obtain ⟨hl,hu,he⟩ := discountRoot_spec
  obtain ⟨h,h',_⟩ := discountLimit_bounds
  have hd := h.trans h'
  have hv : 0 < 1-discountRoot := by linarith
  have hh : log (1-discountRoot) + log discountLimit + 2*discountRoot = 0 := by
    rw [← log_mul hv.ne' hd.ne', ← log_exp (2*discountRoot),
      ← log_mul (mul_pos hv hd).ne' (exp_pos _).ne', he, log_one]
  have hs : 1 - discountLimit * (discountRoot / discountLimit)^2 =
      (1-discountRoot)/discountLimit := by
    field_simp
    unfold discountLimit
    ring
  unfold discountGap
  rw [scalarTail_succ, scalarTail_zero, mul_div_cancel₀ _ hd.ne', hs,
    log_div hv.ne' hd.ne']
  norm_num
  linarith

theorem discount_nonneg (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ discountGap discountLimit 1 x := by
  obtain ⟨hl,hu,_⟩ := discountRoot_spec
  obtain ⟨hy,hyl,hd⟩ := discountLimit_bounds
  have hp := hy.trans hyl
  have hp' : discountLimit < 1 := by linarith
  let a := (1-discountRoot)/discountLimit
  let b := discountRoot/discountLimit
  have ha : 0 ≤ a := div_nonneg (by linarith) hp.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hp.le
  have hb : b ≤ 1 := (div_le_one hp).mpr hyl.le
  have he (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ∃ v : ℝ, 0 ≤ v ∧
      HasDerivAt (discountGap discountLimit 1) (v * ((z-a)*(z-b))) z := by
    have hu : 0 < 1 - discountLimit * z^2 :=
      sub_pos.mpr ((mul_le_of_le_one_right hp.le (pow_le_one₀ hz.1 hz.2)).trans_lt hp')
    have hv := sub_pos.mpr ((mul_le_of_le_one_right hp.le hz.2).trans_lt hp')
    have hz' := hz.1
    refine ⟨(2*discountLimit*z)/((1-discountLimit*z^2)*(1-discountLimit*z)) *
      discountLimit^2, by positivity, ?_⟩
    convert discountGap_deriv hp.le hp' 1 hz using 1
    norm_num
    rw [mul_assoc]
    have hf : discountLimit^2*((z-a)*(z-b)) =
        1-discountLimit*z+(discountLimit*z)^2-discountLimit := by
      unfold a b
      field_simp
      unfold discountLimit
      ring
    rw [hf]
  have hc : ContinuousOn (discountGap discountLimit 1) (Icc 0 1) :=
    fun z hz => (discountGap_deriv hp.le hp' _ hz).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ (discountGap discountLimit 1) (Icc 0 1) :=
    fun z hz => (discountGap_deriv hp.le hp' _ hz).differentiableAt.differentiableWithinAt
  rcases le_total x a with h|h
  · have hs : Icc (0 : ℝ) a ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl (hab.trans hb)
    have hm : MonotoneOn (discountGap discountLimit 1) (Icc 0 a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) (hc.mono hs)
        (hf.mono (interior_subset.trans hs)) ?_
      intro z hz
      have hh := interior_subset hz
      obtain ⟨v,hv,hdv⟩ := he z (hs hh)
      rw [hdv.deriv]
      exact mul_nonneg hv (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh.2)
        (sub_nonpos.mpr (hh.2.trans hab)))
    simpa only [discountGap_zero] using hm (left_mem_Icc.mpr ha) ⟨hx.1,h⟩ hx.1
  rcases le_total x b with h'|h'
  · have hs : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
    have hm : AntitoneOn (discountGap discountLimit 1) (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (hc.mono hs)
        (hf.mono (interior_subset.trans hs)) ?_
      intro z hz
      have hh := interior_subset hz
      obtain ⟨v,hv,hdv⟩ := he z (hs hh)
      rw [hdv.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hv
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh.1) (sub_nonpos.mpr hh.2))
    exact discount_touch.ge.trans (hm ⟨h,h'⟩ (right_mem_Icc.mpr hab) h')
  · have hs : Icc b 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (ha.trans hab) le_rfl
    have hm : MonotoneOn (discountGap discountLimit 1) (Icc b 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc b 1) (hc.mono hs)
        (hf.mono (interior_subset.trans hs)) ?_
      intro z hz
      have hh := interior_subset hz
      obtain ⟨v,hv,hdv⟩ := he z (hs hh)
      rw [hdv.deriv]
      exact mul_nonneg hv (mul_nonneg (sub_nonneg.mpr (hab.trans hh.1))
        (sub_nonneg.mpr hh.1))
    exact discount_touch.ge.trans (hm (left_mem_Icc.mpr hb) ⟨h',hx.2⟩ h')


variable {δ x : ℝ}

theorem discount_two (hd : 0 ≤ δ) (hd' : δ ≤ discountLimit)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ discountGap δ 1 x := by
  obtain ⟨hl,hu,h⟩ := discountLimit_bounds
  have hp := hl.trans hu
  have hy : δ*x / discountLimit ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hd hx.1) hp.le,
      (div_le_one hp).mpr ((mul_le_of_le_one_right hd hx.2).trans hd')⟩
  have hh := discount_nonneg _ hy
  unfold discountGap at hh ⊢
  rw [mul_div_cancel₀ _ hp.ne'] at hh
  refine hh.trans (sub_le_sub (neg_le_neg (log_le_log ?_ (sub_le_sub_left ?_ 1))) le_rfl)
  · exact sub_pos.mpr ((mul_le_of_le_one_right hd (pow_le_one₀ hx.1 hx.2)).trans_lt
      (by linarith))
  · norm_num
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ δ*x^2 by positivity) (sub_nonneg.mpr hd')]

theorem discount_strict (hd : discountLimit < δ) :
    discountGap δ 1 (discountRoot / δ) < 0 := by
  obtain ⟨hl,hu,h⟩ := discountLimit_bounds
  have hp := hl.trans hu
  have hp' := hp.trans hd
  have hh := discount_touch
  unfold discountGap at hh ⊢
  rw [mul_div_cancel₀ _ hp.ne'] at hh
  rw [mul_div_cancel₀ _ hp'.ne', ← hh]
  rw [sub_lt_sub_iff_right, neg_lt_neg_iff]
  refine log_lt_log ?_ (sub_lt_sub_left ?_ 1)
  · have hh' : discountRoot/discountLimit ≤ 1 := (div_le_one hp).mpr hu.le
    exact sub_pos.mpr ((mul_le_of_le_one_right hp.le (pow_le_one₀ (by positivity) hh')).trans_lt
      (by linarith))
  · norm_num
    field_simp
    all_goals nlinarith [mul_pos (sq_pos_of_pos hl) (sub_pos.mpr hd)]

/-- This constant works simultaneously for every order and discount.
Above it, a truncation of order one and a single free bit suffice. -/
theorem uniform_threshold (hd : 0 ≤ δ) (hd' : δ < 1) :
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ K b, codeEnvelope δ q K b =
      logMajorant δ (max K b + 1) q) ↔ δ ≤ discountLimit := by
  constructor
  · intro h
    by_contra! h'
    have h₀ := discount_strict h'
    obtain ⟨hl,hu,_⟩ := discountLimit_bounds
    have hu' := hu.trans h'
    have hp := hl.trans hu'
    have hh := length_one_test (h (discountRoot/δ) (by positivity)
      ((div_le_one hp).mpr hu'.le) 1 0).le
    unfold discountGap at h₀
    norm_num at h₀ hh
    linarith
  · intro h q hq hq'
    apply envelope_of_scaled hd hd' hq hq'
    intro d n _
    have hx : q^d ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hq d, pow_le_one₀ hq hq'⟩
    match n with
    | 0 => simp
    | 1 => exact sub_nonneg.mp (discount_two hd h hx)
    | n+2 =>
      exact sub_nonneg.mp (discountGap_high hd (h.trans discountLimit_bounds.2.2)
        (by omega : 2 ≤ n+2) hx)

end FourierInference
