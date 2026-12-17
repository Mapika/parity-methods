module

public import FourierInference.TupleShift

/-!
# Second moment contraction for a repair batch

Control the two insertions independently. The final summand uses the variance
of a posterior statistic, so it only needs a bound on the marginal.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple
variable {G I E : Type*} [AddCommGroup G] [Fintype I] [DecidableEq G] [Nonempty I]
  [DecidableEq I] [Fintype E] [Fintype G] [Nonempty E]
  {h s : ℕ} {v : I → G} {x : I} {B : ℝ}

namespace Batch

variable (T : Batch v x h E)

def Balanced (B : ℝ) : Prop :=
  Spread T.left B ∧ Spread T.right B ∧ ∀ i, (𝔼 e, atom (T.last e) i) ≤ B

theorem center_bound (hb : T.Balanced B) (t : ℕ) :
    energy (walk v (t+1)) (T.center t) ≤ B / (t+1 : ℝ) := by
  let f (i : I) := 𝔼 e, atom (T.last e) i
  have hn (i : I) : 0 ≤ f i := by
    exact expect_nonneg fun e _ => by unfold atom; split <;> positivity
  have he : T.center t = statistic v t f := by
    funext z
    simp only [statistic, f, expect_mul, center]
    rw [expect_comm (s := (univ : Finset I))]
    exact avg_ext fun e => (avg_atom (T.last e) (fun i => score v t i z)).symm
  have hm : (𝔼 i, f i) = 1 := by
    unfold f
    rw [expect_comm]
    simp only [avg_atom_one, Fintype.expect_const]
  rw [he]
  apply (posterior_bound v t f).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hlo : (𝔼 i, f i^2) ≤ 𝔼 i, B * f i :=
    avg_mono fun i => by rw [sq]; exact mul_le_mul_of_nonneg_right (hb.2.2 i) (hn i)
  rwa [← mul_expect, hm, mul_one] at hlo

end Batch

omit [DecidableEq I] in
theorem ratio_energy (v : I → G) (t : ℕ) (x : I) :
    energy (walk v (t+1)) (ratio v t x) = 1 + divergence v t x := by
  change energy _ (fun z => 1 + score v t x z) = _
  simpa only [one_mul, one_pow, divergence] using
    energy_plus (walk_mass v (t+1)) (score_mean v t x) 1 1

theorem weighted_estimate {A : E → Fin h → I} (hp : 0 ≤ B) (ha : Spread A B)
    (y : E → I) (t s : ℕ) {u : ℝ} (hu : ∀ i, divergence v t i ≤ u) :
    (𝔼 W : Pools I h s, energy (walk v (t+1))
      (fun z => diff A (fun e => ratio v t (y e) z) W)) ≤
      variance (Fintype.card I) h s B * (1+u) := by
  let R (e : E) := ratio v t (y e)
  simp only [energy]
  rw [← moment_avg _ (fun W z => diff A (fun e => ratio v t (y e) z) W ^ 2)]
  have he := moment_mono (walk_nonneg v (t+1))
    (fun z => estimate hp ha (fun e => R e z) s)
  apply he.trans
  rw [moment_scale, moment_avg _ (fun e z => R e z ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (variance_nonneg hp _ _ _)
  have H (e : E) : moment (walk v (t+1)) (fun z => R e z ^ 2) ≤ 1 + u := by
    change energy _ (ratio v t (y e)) ≤ _
    rw [ratio_energy]
    exact add_le_add_right (hu _) _
  simpa only [Fintype.expect_const] using avg_mono H

omit [AddCommGroup G] [DecidableEq G] in
theorem three_terms {p : G → ℝ} (hp : ∀ i, 0 ≤ p i) (f g k : G → ℝ) :
    energy p (fun z => f z + g z - k z) ≤
      3 * (energy p f + energy p g + energy p k) := by
  simp only [energy, ← moment_add, ← moment_scale]
  apply moment_mono hp
  intro z
  linarith only [sq_nonneg (f z - g z), sq_nonneg (g z + k z), sq_nonneg (k z + f z)]

theorem Batch.contract (T : Batch v x h E) (hp : 0 ≤ B) (hb : T.Balanced B)
    {t : ℕ} (s : ℕ) {u : ℝ} (hu : ∀ i, divergence v t i ≤ u) :
    divergence v (t + h*(s+1)) x ≤
      3 * (B / (t+1 : ℝ) + 2 * variance (Fintype.card I) h s B * (1+u)) := by
  have H (W : Pools I h s) := three_terms (walk_nonneg v (t+1)) (T.center t)
      (fun z => diff T.right (fun e => ratio v t (T.last e) z) W)
      (fun z => diff T.left (fun _ => ratio v t x z) W)
  apply (T.blend t s).trans
  apply (avg_mono H).trans
  rw [← mul_expect, expect_add_distrib, expect_add_distrib, Fintype.expect_const]
  linarith only [T.center_bound hb t, weighted_estimate hp hb.1 (fun _ => x) t s hu,
    weighted_estimate hp hb.2.1 T.last t s hu]

end FourierInference.Tuple
