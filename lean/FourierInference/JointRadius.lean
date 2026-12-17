module

public import FourierInference.JointMetric

/-!
# Covering from overlap bounds on both inserted tuples

A finite statement for abelian groups. The generating family must be
closed under doubling and have a zero label and a reflection.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

variable {G I J X : Type*} [AddCommGroup G] [Fintype I] [Nonempty I]
  [DecidableEq G] [Fintype G] {v : I → G} {ι : X → I}
  [Fintype J] [DecidableEq J] {d : ℕ}

theorem core_short_at (C : Cost (v ∘ ι) d) {t : ℕ} (ht : ∀ i, divergence v t (ι i) ≤ 1 / 4) {o : X}
    (ho : v (ι o) = 0) {M : ℕ} (hm : ∀ i, C.w (v i) ≤ M)
    (u : J → X) (hu : C.w (∑ i, v (ι (u i))) = Fintype.card J) :
    d * Fintype.card J ≤ 16 * (t*M) := by
  let P (b : J → Bool) (s : G) := walk v t (s - subsetSum (v ∘ ι ∘ u) b)
  have mass (b : J → Bool) : ∑ s, P b s = 1 :=
    (sum_shift (walk v t) _).trans (walk_mass v t)
  obtain ⟨guess, report⟩ := C.decode u hu (t*M)
  have hl := cube_test P mass (core_edge ht ho u) guess
  let E (b : J → Bool) := moment (P b) fun s => (errors b (guess s) : ℝ)
  have h (b : J → Bool) : (d : ℝ) * E b ≤ 4 * ((t*M : ℕ) : ℝ) := by
    calc
      _ = moment (P b) (fun s => (d : ℝ) * errors b (guess s)) :=
        (moment_scale _ _ _).symm
      _ ≤ moment (P b) (fun _ => 4 * ((t*M : ℕ) : ℝ)) := by
        apply sum_le_sum
        intro s _
        by_cases h0 : P b s = 0
        · simp [h0]
        · apply mul_le_mul_of_nonneg_left _ (walk_nonneg v t _)
          change (d : ℝ) * errors b (guess s) ≤ 4 * ((t*M : ℕ) : ℝ)
          exact_mod_cast report b s (walk_expense C hm t h0)
      _ = _ := moment_const (mass b) _
  have hh : (d : ℝ) * (𝔼 b, E b) ≤ 4 * ((t*M : ℕ) : ℝ) := by
    rw [mul_expect]
    exact expect_le univ_nonempty fun b _ => h b
  have H : (d : ℝ) * Fintype.card J ≤ 16 * ((t*M : ℕ) : ℝ) := by
    change (Fintype.card J : ℝ) / 4 ≤ 𝔼 b, E b at hl
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) d), hh]
  exact_mod_cast H

variable {E : Type*} [DecidableEq I] [Fintype E] [Nonempty E]
    {h s j M : ℕ} {B L : ℝ}

/-- The list v indexes all draws, while ι selects the smaller family
of indices for which the recursive identities are supplied. -/
theorem covering (gen : Generates (v ∘ ι)) (R : Reflection (v ∘ ι))
    (T : ∀ i, Batch v (ι i) h E) (ok : Closed T B L)
    (ready : Size (Fintype.card I) h s j B L)
    {o : X} (ho : v (ι o) = 0)
    (dbl : ∀ i, ∃ l, v (ι l) = v (ι i) + v (ι i))
    (hm : ∀ i, length (v ∘ ι) (v i) ≤ M) (g : G) :
    length (v ∘ ι) g ≤ 16 * (steps h s j * M) := by
  let w := v ∘ ι
  have H (i : X) : length w (w i + w i) + 1 ≤ 2 := by
    obtain ⟨l, hl⟩ := dbl i
    change w l = w i + w i at hl
    rw [← hl]
    exact Nat.succ_le_succ (length_one w l)
  obtain ⟨u, hu⟩ := shortest gen g
  let C := wordCost gen R 1 H
  have hC : C.w (∑ i, w (u i)) = Fintype.card (Fin (length w g)) := by
    change length (v ∘ ι) (∑ i, (v ∘ ι) (u i)) = _
    rw [hu, Fintype.card_fin]
  simpa only [one_mul, Fintype.card_fin] using
    core_short_at C (core_tiny T ok ready) ho hm u hC
end FourierInference.Joint
