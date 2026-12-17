module

public import FourierInference.JointVariance
public import FourierInference.TupleTime

/-!
# A single step with joint atom bounds

The next address must have a bounded marginal. The two sides of the
identity may include grouped labels, so those slots use subset bounds.
Only the shifts at the target and possible children have to be small.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint
variable {G I E : Type*} [AddCommGroup G] [Fintype I] [DecidableEq G] [Nonempty I]
  [DecidableEq I] [Fintype E] [Fintype G] [Nonempty E]
  {h s : ℕ} {v : I → G} {x : I} {B L : ℝ}

theorem pivot_bound (T : Batch v x h E) (hb : ∀ i, (𝔼 e, atom (T.last e) i) ≤ B) (t : ℕ) :
    energy (walk v (t+1)) (T.center t) ≤ B / (t+1 : ℝ) := by
  let f (i : I) := 𝔼 e, atom (T.last e) i
  have hn (i : I) : 0 ≤ f i := by
    exact expect_nonneg fun e _ => by unfold atom; split <;> positivity
  have he : T.center t = statistic v t f := by
    funext z
    simp only [statistic, f, expect_mul, Batch.center]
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
    avg_mono fun i => by rw [sq]; exact mul_le_mul_of_nonneg_right (hb i) (hn i)
  rwa [← mul_expect, hm, mul_one] at hlo

theorem estimate_on {A : E → Fin h → I} (hp : 0 ≤ L) (ha : Subsets A L)
    (y : E → I) (t s : ℕ) {u : ℝ} (hu : ∀ e, divergence v t (y e) ≤ u) :
    (𝔼 W : Pools I h s, energy (walk v (t+1))
      (fun z => diff A (fun e => ratio v t (y e) z) W)) ≤
      price h s L * (1+u) := by
  let R (e : E) := ratio v t (y e)
  simp only [energy]
  rw [← moment_avg _ (fun W z => diff A (fun e => ratio v t (y e) z) W ^ 2)]
  have he := moment_mono (walk_nonneg v (t+1))
    (fun z => subset_variance ha (fun e => R e z) s)
  apply he.trans
  rw [moment_scale, moment_avg _ (fun e z => R e z ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (price_nonneg _ _ hp)
  have H (e : E) : moment (walk v (t+1)) (fun z => R e z ^ 2) ≤ 1 + u := by
    change energy _ (ratio v t (y e)) ≤ _
    rw [ratio_energy]
    exact add_le_add_right (hu _) _
  simpa only [Fintype.expect_const] using avg_mono H

theorem contract (T : Batch v x h E) (hp : 0 ≤ L)
    (ha : Subsets T.left L) (he : Subsets T.right L)
    (hb : ∀ i, (𝔼 e, atom (T.last e) i) ≤ B)
    {t : ℕ} (s : ℕ) {u : ℝ} (hx : divergence v t x ≤ u)
    (hu : ∀ e, divergence v t (T.last e) ≤ u) :
    divergence v (t + h*(s+1)) x ≤
      3 * (B / (t+1 : ℝ) + 2 * price h s L * (1+u)) := by
  have H (W : Pools I h s) := three_terms (walk_nonneg v (t+1)) (T.center t)
      (fun z => diff T.right (fun e => ratio v t (T.last e) z) W)
      (fun z => diff T.left (fun _ => ratio v t x z) W)
  apply (T.blend t s).trans
  apply (avg_mono H).trans
  rw [← mul_expect, expect_add_distrib, expect_add_distrib, Fintype.expect_const]
  linarith only [pivot_bound T hb t,
    estimate_on (v := v) hp ha (fun _ => x) t s (fun _ => hx),
    estimate_on (v := v) hp he T.last t s hu]
end FourierInference.Joint
