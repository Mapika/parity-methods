module

public import FourierInference.SharpTail

/-!
# An exact example for the packing certificate

The repetition code is presented by all pair equations. With one direction of
each pair chosen after deletion, the packing budget is attained by the first
nonzero coefficient of the logarithmic derivative.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference.Repetition

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Row (a,b) checks equality of the two bits. Diagonal rows are empty. -/
def columns (j : J) : Finset (J × J) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ (j = p.1 ∨ j = p.2)

/-- After deleting j, choose one orientation of each pair containing j. -/
def selected (j : J) : Finset (J × J) :=
  univ.filter fun p => p.1 = j ∧ p.2 ≠ j

@[simp] theorem mem_columns {a b j : J} :
    (a, b) ∈ columns j ↔ a ≠ b ∧ (j = a ∨ j = b) := by simp [columns]

@[simp] theorem mem_selected {a b j : J} :
    (a, b) ∈ selected j ↔ a = j ∧ b ≠ j := by simp [selected]

theorem selected_subset (j : J) : selected j ⊆ columns j := by
  rintro ⟨a, b⟩ h
  obtain ⟨rfl, hb⟩ := mem_selected.mp h
  exact mem_columns.mpr ⟨hb.symm, .inl rfl⟩

theorem selected_inter {j k : J} (h : k ≠ j) : selected j ∩ columns k = {(j, k)} := by
  ext ⟨a,b⟩
  simp only [mem_inter, mem_selected, mem_columns, mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨⟨ha, _⟩, _, hk⟩ => ⟨ha, (hk.resolve_left (by rw [ha]; exact h)).symm⟩,
    by rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, h⟩, h.symm, .inr rfl⟩⟩

theorem row_pair {a b : J} (h : a ≠ b) :
    (univ.filter fun j => (a, b) ∈ columns j) = {a, b} := by
  ext j
  simp [h]

theorem width (p : J × J) : rowWeight columns univ p ≤ 2 := by
  rcases p with ⟨a, b⟩
  by_cases h : a = b
  · simp [rowWeight, h]
  · rw [rowWeight, row_pair h, card_pair h]

theorem words (S : Finset J) :
    (∀ i, Even (rowWeight columns S i)) ↔ S = ∅ ∨ S = univ := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · exact .inl hS
    right
    apply eq_univ_of_forall
    intro b
    by_contra hb
    have hab : a ≠ b := by rintro rfl; contradiction
    have he : (S.filter fun j => (a, b) ∈ columns j) = {a} := by
      ext j
      simp only [mem_filter, mem_columns, mem_singleton]
      constructor
      · exact fun ⟨hj, _, hor⟩ => hor.resolve_right (by rintro rfl; contradiction)
      · rintro rfl
        exact ⟨ha, hab, .inl rfl⟩
    have hh := h (a, b)
    rw [rowWeight, he, card_singleton] at hh
    exact (by decide : ¬ Even 1) hh
  · rintro (rfl | rfl) ⟨a,b⟩
    · simp [rowWeight]
    · by_cases h : a = b
      · simp [rowWeight, h]
      · rw [rowWeight, row_pair h, card_pair h]
        exact even_two

theorem enumerator [Nonempty J] (z : J → ℂ) :
    weightEnumerator columns z univ = 1 + ∏ j, z j := by
  have h : ({∅, univ} : Finset (Finset J)) ⊆ (univ : Finset J).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  have he : (∅ : Finset J) ≠ univ := univ_nonempty.ne_empty.symm
  rw [weightEnumerator, ← sum_subset h, sum_pair he]
  · rw [ite_eq_left ((words _).mpr (.inl rfl)), ite_eq_left ((words _).mpr (.inr rfl))]
    simp
  · intro T _ ht
    exact ite_eq_right fun h => ht (by simpa only [mem_insert, mem_singleton] using (words T).mp h)

theorem packing (j : J) : IsPacking columns (univ.erase j) (columns j)
    (fun p => if p ∈ selected j then 1 else 0) := by
  apply packing_of_disjoint (selected_subset j)
  intro k hk
  rw [selected_inter (mem_erase.mp hk).1, card_singleton]

theorem budget (z : J → ℂ) (j : J) :
    columnBudget columns z univ (fun j i => if i ∈ selected j then 1 else 0) j =
      ∏ k, ‖z k‖ := by
  rw [columnBudget_indicator selected (selected_subset j),
    ← mul_prod_erase univ (fun k => ‖z k‖) (mem_univ j)]
  congr 1
  refine prod_bij' (fun p _ => p.2) (fun k _ => (j, k)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    exact mem_erase.mpr ⟨(mem_selected.mp h).2, mem_univ _⟩
  · intro k hk
    exact mem_selected.mpr ⟨rfl, (mem_erase.mp hk).1⟩
  · rintro ⟨a,b⟩ h
    exact Prod.ext (mem_selected.mp h).1.symm rfl
  · intro k _
    rfl
  · rintro ⟨a,b⟩ h
    obtain ⟨rfl, hb⟩ := mem_selected.mp h
    have he : ((univ.erase a).filter fun k => (a, b) ∈ columns k) = {b} := by
      ext k
      simp only [mem_filter, mem_erase, mem_univ, mem_columns, mem_singleton]
      exact ⟨fun ⟨⟨ha, _⟩, _, hor⟩ => hor.resolve_left ha,
        fun h => ⟨⟨h ▸ hb, trivial⟩, hb.symm, .inr h⟩⟩
    rw [angle, ← sum_filter, he, sum_singleton, tan_arctan]

theorem budget_sum (z : J → ℂ) :
    ∑ j, columnBudget columns z univ (fun j i => if i ∈ selected j then 1 else 0) j =
      Fintype.card J * ∏ k, ‖z k‖ := by
  simp_rw [budget z]
  simp

theorem radial_formula [Nonempty J] (z : J → ℂ) (t : ℂ) :
    radial columns z univ t = 1 + t ^ Fintype.card J * ∏ j, z j := by
  rw [radial, enumerator, prod_mul_distrib, prod_const, card_univ]

/-- At the first possible positive degree, the bound is attained exactly. -/
theorem budget_attained [Nonempty J] (z : J → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    ‖coeff (fun t => t * (deriv (radial columns z univ) t / radial columns z univ t))
      (Fintype.card J)‖ =
      ∑ j, columnBudget columns z univ (fun j i => if i ∈ selected j then 1 else 0) j := by
  let W := radial columns z univ
  let m := Fintype.card J
  let c : ℂ := m * ∏ j, z j
  have ht := trimmed_of_rowWeight (r := 2) le_rfl (A := columns) (B := univ) (z := z) width
    (fun j _ => (hz j).le.trans_eq radius_two.symm)
  have hn (t : ℂ) (h : t ∈ Metric.closedBall (0 : ℂ) 1) : W t ≠ 0 :=
    ht.radial_ne_zero (fun j _ => hz j) (by simpa [Metric.mem_closedBall] using h)
  have hw : Differentiable ℂ W := differentiable_radial _ _ _
  have hf : DifferentiableOn ℂ (fun t => t * (deriv W t / W t)) (Metric.closedBall 0 1) :=
    differentiableOn_id.mul (hw.deriv.differentiableOn.div hw.differentiableOn hn)
  have hg : DifferentiableOn ℂ (fun t => c / W t) (Metric.closedBall 0 1) :=
    (differentiableOn_const c).div hw.differentiableOn hn
  have he (t : ℂ) : t * deriv W t = c * t ^ m := by
    have hm : 0 < m := Fintype.card_pos
    have hd := (((hasDerivAt_id' t).fun_pow m).mul_const (∏ j, z j)).const_add 1
    have hW : W = (fun t : ℂ => 1 + t ^ m * ∏ j, z j) := funext (radial_formula z)
    rw [hW, hd.deriv]
    unfold c
    conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ, Nat.sub_add_cancel hm]
    ring
  have hca : circleAverage (fun t => c / W t) 0 1 = c := by
    have hc : DiffContOnCl ℂ (fun t => c / W t) (Metric.ball 0 |(1 : ℝ)|) := by
      rw [abs_one]
      exact (hg.mono Metric.closure_ball_subset_closedBall).diffContOnCl
    rw [hc.circleAverage]
    simp [W]
  rw [coeff_eq_circleAverage hf, circleAverage_congr_sphere (f₂ := fun t => c / W t) ?_,
    hca, budget_sum]
  · unfold c m
    rw [norm_mul, Complex.norm_natCast, norm_prod]
  · intro t h
    have hne : t ≠ 0 := by
      have hh : ‖t‖ = 1 := by simpa [Metric.mem_sphere] using h
      exact norm_ne_zero_iff.mp (by rw [hh]; exact one_ne_zero)
    change t * (deriv W t / W t) / t ^ m = _
    rw [← mul_div_assoc, he, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]

theorem selected_card (j : J) : (selected j).card = Fintype.card J - 1 := by
  have he : selected j = {j} ×ˢ (univ.erase j) := by
    ext ⟨a,b⟩
    by_cases h : a = j <;> simp [h, Ne.symm]
  rw [he, card_product, card_singleton, one_mul, card_erase_of_mem (mem_univ _), card_univ]

/-- At order zero the refined bound is the product of the target
activities divided by 1 - q. The proof uses the packing, without evaluating
the 2^m candidate words. -/
theorem order_zero [Nonempty J] (y : J → ℝ) (hy : ∀ j, |y j| < 1)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    |Real.log (radial columns (fun j => (y j : ℂ)) univ q).re| ≤
      (∏ j, |q * y j|) / (1 - q) := by
  let z (j : J) : ℂ := y j
  let p (j : J) (i : J × J) : ℝ := if i ∈ selected j then 1 else 0
  have hz (j : J) (_ : j ∈ (univ : Finset J)) : ‖z j‖ < 1 := by
    simpa [z] using hy j
  have ht := trimmed_of_rowWeight (r := 2) le_rfl (A := columns) (B := univ) (z := z) width
    (fun j hj => (hz j hj).le.trans_eq radius_two.symm)
  have hp (j : J) (_ : j ∈ (univ : Finset J)) :
      IsPacking columns (univ.erase j) (columns j) (p j) := packing j
  obtain ⟨L, hL, h⟩ := delayed_log_certificate ht hz hp hp
  have he : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
  have hn := he.trans_lt hq'
  have hb := hL.real_error hn (h q hn 0)
  have hv : ‖radial columns z univ q‖ = (radial columns z univ q).re :=
    (radial_real_pos (w := y) ht hz hq hq'.le).2
  have hh (j : J) : ⌈∑ i ∈ columns j, p j i⌉₊ = Fintype.card J - 1 := by
    unfold p
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (selected_subset j),
      Nat.ceil_natCast, selected_card]
  have he' : truncation L 0 q = 0 := by simp [truncation, coeff, hL.zero]
  rw [hv, he', Complex.zero_re, sub_zero, he] at hb
  refine hb.trans_eq ?_
  simp_rw [hh, Nat.max_eq_right (Nat.zero_le _)]
  unfold p
  simp_rw [budget, z, Complex.norm_real, Real.norm_eq_abs]
  rw [sum_const, card_univ, nsmul_eq_mul, tailBound, Nat.sub_add_cancel Fintype.card_pos]
  simp_rw [abs_mul, abs_of_nonneg hq, prod_mul_distrib, prod_const, card_univ]
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one, sub_add_cancel]
  have hpos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  field_simp

/-- Concrete order-zero certificate at the scale chosen by the planner. -/
theorem sixty_four : |Real.log (1 + (1 / 4 : ℝ) ^ 64)| < 4 / 10 ^ 39 := by
  let q : ℝ := 250001 / 1000000
  let y : ℝ := 250000 / 250001
  have hq : 0 ≤ q := by unfold q; norm_num
  have hq' : q < 1 := by unfold q; norm_num
  have hy : |y| < 1 := by unfold y; norm_num
  have h := order_zero (fun _ : Fin 64 => y) (fun _ => hy) hq hq'
  rw [radial_formula, prod_const, prod_const, card_univ, Fintype.card_fin,
    ← mul_pow, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.ofReal_re] at h
  have he : q * y = 1 / 4 := by unfold q y; norm_num
  rw [he] at h
  exact h.trans_lt (by unfold q; norm_num)


/-- If the product is nonpositive the logarithmic bound is sharp for
every order below the word length, including at the boundary q = 1. -/
theorem sharp_attained [Nonempty J] (y : J → ℝ) (hy : ∀ j, |y j| < 1)
    (hs : ∏ j, y j ≤ 0) (hd : ∏ j, |y j| ≤ 1/2)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {K : ℕ} (hK : K < Fintype.card J) :
    let z := fun j => (y j : ℂ)
    let p := fun (j : J) (i : J × J) => if i ∈ selected j then (1 : ℝ) else 0
    ∃ L, IsLogBranch (radial columns z univ) L ∧ truncation L K q = 0 ∧
      |Real.log (radial columns z univ q).re - (truncation L K q).re| =
        ∑ j, sharpTail (columnBudget columns z univ p j) q K ⌈∑ i ∈ columns j, p j i⌉₊ := by
  intro z p
  have hz (j : J) (_ : j ∈ (univ : Finset J)) : ‖z j‖ < 1 := by
    simpa [z] using hy j
  have ht := trimmed_of_rowWeight (r := 2) le_rfl (A := columns) (B := univ) (z := z) width
    (fun j hj => (hz j hj).le.trans_eq radius_two.symm)
  have hp (j : J) (_ : j ∈ (univ : Finset J)) :
      IsPacking columns (univ.erase j) (columns j) (p j) := packing j
  obtain ⟨L, hL, _⟩ := sharp_log_certificate ht hz hp hp
  have hh (j : J) : ⌈∑ i ∈ columns j, p j i⌉₊ = Fintype.card J - 1 := by
    unfold p
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (selected_subset j),
      Nat.ceil_natCast, selected_card]
  have he : truncation L K q = 0 := by
    refine sum_eq_zero fun n hn => ?_
    have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
    by_cases h : 0 < n
    · have h₀ : (n : ℂ) * coeff L n = 0 := by
        rw [hL.weighted_coeff ht hz n h]
        exact sum_eq_zero fun j hj => contribution_coeff_zero ht hz (hp j hj)
          (by rw [hh]; omega)
      rw [(mul_eq_zero.mp h₀).resolve_left (by exact_mod_cast h.ne'), zero_mul]
    · simp [Nat.eq_zero_of_not_pos h, coeff, hL.zero]
  refine ⟨L, hL, he, ?_⟩
  have hpos := (radial_real_pos (w := y) ht hz hq hq').1
  have hrad : (radial columns z univ q).re =
      1 - (∏ j, |y j|) * q ^ Fintype.card J := by
    rw [radial_formula]
    unfold z
    rw [← Complex.ofReal_prod, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re, ← abs_prod,
      abs_of_nonpos hs]
    ring
  change 0 < (radial columns z univ q).re at hpos
  rw [hrad] at hpos
  have hneg : log (1 - (∏ j, |y j|) * q ^ Fintype.card J) ≤ 0 :=
    log_nonpos hpos.le (sub_le_self _ (by positivity))
  rw [he, Complex.zero_re, sub_zero, hrad, abs_of_nonpos hneg]
  simp_rw [hh]
  unfold p z
  simp_rw [budget, Complex.norm_real, Real.norm_eq_abs, sharpTail, ite_eq_left hd,
    max_eq_right (by omega : K ≤ Fintype.card J - 1), Nat.sub_add_cancel Fintype.card_pos]
  rw [sum_const, card_univ, nsmul_eq_mul, logMajorant, mul_div_cancel₀ _ (by
    exact_mod_cast (Fintype.card_pos (α := J)).ne')]

end FourierInference.Repetition
