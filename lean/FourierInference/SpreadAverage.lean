module

public import FourierInference.SpreadWeight

/-!
# Averaging and the pencil inequality

Choose a hyperplane maximizing the retained weight among proper cuts of the
support. The two estimates count all dual vectors or just one pencil.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open scoped Classical

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K]

def kept (P : I → Line K V) (w : I → ℝ) (s : Finset I) (h : Dual K V) : ℝ :=
  ∑ i ∈ inner P s h, w i

def Best (P : I → Line K V) (w : I → ℝ) (s : Finset I) (h : Dual K V) : Prop :=
  ∀ g : Dual K V, g ∉ (space P s).dualAnnihilator → kept P w s g ≤ kept P w s h

variable {P : I → Line K V} {w : I → ℝ} {s : Finset I} {h : Dual K V}

theorem best_exists (P : I → Line K V) (w : I → ℝ) (a : s.Nonempty) :
    ∃ h : Dual K V, h ∉ (space P s).dualAnnihilator ∧ Best P w s h := by
  let : Finite (Dual K V) := Module.finite_of_finite K
  let := Fintype.ofFinite (Dual K V)
  let N := (space P s).dualAnnihilator
  have n : ¬ (⊤ : Subspace K (Dual K V)) ≤ N := by
    intro e
    have H := Submodule.dualAnnihilator_eq_top_iff.mp (top_unique e)
    obtain ⟨i,hi⟩ := a
    have M := Submodule.finrank_mono (line_le P hi)
    rw [H, Line.dim] at M
    simp at M
  obtain ⟨g,-,ng⟩ := IsConcreteLE.not_le_iff_exists.mp n
  obtain ⟨f,hf,H⟩ := exists_max_image (univ.filter (fun z => z ∉ N))
    (kept P w s) ⟨g,mem_filter.mpr ⟨mem_univ _,ng⟩⟩
  exact ⟨f,(mem_filter.mp hf).2,fun z hz => H z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩

omit [FiniteDimensional K V] [Fintype K] in
theorem kept_sum (P : I → Line K V) (w : I → ℝ) (s : Finset I) (h : Dual K V) :
    kept P w s h = ∑ i ∈ s, if (P i).p h = 0 then w i else 0 :=
  sum_filter _ _

/-- Count a line by its annihilating functionals. -/
theorem annihilating [Fintype (Dual K V)] (E : Line K V) (a : ℝ) :
    (order K)^2 * (∑ g : Dual K V, if E.p g = 0 then a else 0) =
      (order K)^finrank K V * a := by
  simp_rw [← E.annihilator, mass_subspace]
  have C := Subspace.finrank_add_finrank_dualAnnihilator_eq E.p.range
  rw [E.dim] at C
  rw [← mul_assoc, ← pow_add, C]

theorem average (b : Best P w s h) :
    (order K)^finrank K (space P s) * (∑ i ∈ s, w i) ≤
      (order K)^2 * (((order K)^finrank K (space P s)-1) * kept P w s h +
        ∑ i ∈ s, w i) := by
  let : Finite (Dual K V) := Module.finite_of_finite K
  let := Fintype.ofFinite (Dual K V)
  let N := (space P s).dualAnnihilator
  let x := kept P w s h
  let t := ∑ i ∈ s, w i
  have H (g : Dual K V) : kept P w s g ≤ x + if g ∈ N then t-x else 0 := by
    split
    · next hg =>
        have m := proper_iff.mp (show g ∈ (space P s).dualAnnihilator from hg)
        have u : inner P s g = s := filter_true_of_mem m
        rw [kept, u, add_sub_cancel]
    · next hg => simpa using b g hg
  have A := sum_le_sum (s := univ) (fun g _ => H g)
  rw [sum_add_distrib, mass_subspace, sum_const, card_univ,
    Module.card_eq_pow_finrank (K := K), nsmul_eq_mul, Nat.cast_pow, Subspace.dual_finrank_eq] at A
  have B := mul_le_mul_of_nonneg_left A (sq_nonneg (order K))
  simp_rw [kept_sum] at B
  rw [sum_comm, mul_sum] at B
  simp_rw [annihilating, ← mul_sum] at B
  have R : (order K)^finrank K V =
      (order K)^finrank K (space P s) * (order K)^finrank K N := by
    rw [← pow_add, Subspace.finrank_add_finrank_dualAnnihilator_eq]
  have q0 : 0 < order K := lt_of_lt_of_le (by norm_num) (order_ge K)
  apply le_of_mul_le_mul_left _ (pow_pos q0 (finrank K N))
  change (order K)^finrank K V * t ≤
    (order K)^2 * ((order K)^finrank K V * x + (order K)^finrank K N * (t-x)) at B
  rw [R] at B
  change _ * (_ * t) ≤ _ * (_ * ((_ - 1) * x + t))
  linarith

/-- Weighted pencil counting. Every cut by a proper normal has weight
at most that retained by h, and their union contains every line. -/
theorem pencil_mass (H : Packing P w s) (h0 : h ∉ (space P s).dualAnnihilator)
    (b : Best P w s h)
    (lt : finrank K (contracted P s h).range + 1 < finrank K (space P s)) :
    (∑ i ∈ s, w i) ≤ (order K + 1) * kept P w s h := by
  obtain ⟨g,G,J⟩ := second_normal h0 lt
  have C : (∑ c : K, kept P w s (g - c • h)) ≤ order K * kept P w s h := by
    simpa [order] using
      sum_le_sum (s := univ) (fun c _ => b (g - c • h) (J c))
  rw [add_mul, one_mul, add_comm]
  apply le_trans _ (add_le_add_right C (kept P w s h))
  simp_rw [kept_sum]
  rw [sum_comm (s := univ), ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have pos (c : K) (_ : c ∈ (univ : Finset K)) :
      0 ≤ if (P i).p (g - c • h) = 0 then w i else 0 := by
    split
    · exact H.nonneg i hi
    · exact le_rfl
  by_cases e : (P i).p h = 0
  · rw [ite_eq_left e]
    exact le_add_of_nonneg_right (sum_nonneg pos)
  · rw [ite_eq_right e, zero_add]
    obtain ⟨c,hc⟩ := (P i).pencil e (G i hi)
    have S := single_le_sum pos (mem_univ c)
    rwa [ite_eq_left hc] at S

end FourierInference.Spread
