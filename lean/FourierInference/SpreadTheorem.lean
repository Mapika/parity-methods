module

public import FourierInference.SpreadNumbers
public import FourierInference.SpreadAverage

/-!
# The fractional Plücker rank inequality

The theorem applies to any packing of projective lines parameterized by
alternating rank-two contraction maps and arbitrary nonnegative real weights.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open Real

/-- Nonzero vectors covered with multiplicity, plus the origin. -/
def covered (q t : ℝ) : ℝ := 1 + (q^2-1)*t

theorem covered_ge {t q : ℝ} (hq : 2 ≤ q) (ht : 0 ≤ t) :
    1 ≤ covered q t := by
  unfold covered
  exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) ht)

/-- Average over all hyperplanes in the span, including the zero normal
with multiplicity corresponding to its annihilator. -/
theorem kept_volume {q t x N : ℝ} (hq : 2 ≤ q) (hn : 1 < N)
    (cap : covered q t ≤ N) (av : N*t ≤ q^2 * ((N-1)*x + t)) :
    covered q t ≤ q^2 * covered q x := by
  unfold covered at *
  have E : t - q^2*x ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    linarith
  linarith [mul_le_mul_of_nonneg_left E (by nlinarith : 0 ≤ q^2-1)]

theorem combine {u v q : ℝ} {a r : ℕ} (hq : q = 2 ∨ 3 ≤ q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hr : 1 ≤ r)
    (b : (v ≤ q^(r+1) ∧ v ≤ q^2 * u) ∨
      (v-u ≤ (q+1)*(q^r-1) ∧ v-1 ≤ (u-1)*(q+1)))
    (hs : Budget q a u ∧ Start q a u) :
    Budget q (a+r) v ∧ Start q (a+r) v := by
  refine ⟨?_,startStep hr b hs.2⟩
  rcases b with ⟨c,m⟩ | ⟨c,m⟩
  · exact fullStep (by rcases hq with e|e <;> linarith) hu hv hr c m hs.1
  · exact deficientStep hq hu hv hr c m hs.1 hs.2

open scoped Classical

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V]
variable {P : I → Line K V} {w : I → ℝ} {s : Finset I} {h : Dual K V}

theorem alternatives (H : Packing P w s) (h0 : h ∉ (space P s).dualAnnihilator)
    (b : Best P w s h) :
    let q := order K
    let r := finrank K (contracted P s h).range
    let v := covered q (∑ i ∈ s, w i)
    let u := covered q (kept P w s h)
    (v ≤ q^(r+1) ∧ v ≤ q^2*u) ∨
      (v-u ≤ (q+1)*(q^r-1) ∧ v-1 ≤ (u-1)*(q+1)) := by
  have q2 := order_ge K
  have cap := total_capacity H
  dsimp only
  by_cases e : finrank K (space P s) ≤ finrank K (contracted P s h).range + 1
  · left
    refine ⟨cap.trans (pow_le_pow_right₀ (by linarith) e), ?_⟩
    have d : 0 < finrank K (space P s) := by
      by_contra! h1
      have E := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h1)
      exact h0 (by rw [Submodule.dualAnnihilator_eq_top_iff.mpr E]; exact Submodule.mem_top)
    exact kept_volume q2 (one_lt_pow₀ (by linarith) d.ne') cap (average b)
  · right
    have A := crossing_capacity H h
    have B := pencil_mass H h0 b (lt_of_not_ge e)
    change (order K-1)*(_ - kept P w s h) ≤ _ at A
    unfold covered
    constructor
    · linarith [mul_le_mul_of_nonneg_left A (by linarith : 0 ≤ order K+1)]
    · linarith [mul_le_mul_of_nonneg_left B (by nlinarith : 0 ≤ (order K)^2-1)]

theorem fractional_aux (H : Packing P w s) :
    let q := order K
    let k := finrank K (plucker P s)
    let t := ∑ i ∈ s, w i
    Budget q k (covered q t) ∧ Start q k (covered q t) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | a
    · subst s
      have e : plucker P ∅ = ⊥ := by
        unfold plucker
        rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
      dsimp only
      rw [e, finrank_bot, sum_empty]
      norm_num [covered, Budget, Start, first]
    obtain ⟨g,G,B⟩ := best_exists P w a
    have small : inner P s g ⊂ s := by
      refine ⟨filter_subset _ _,fun f => G (proper_iff.mpr fun i hi => ?_)⟩
      exact (mem_filter.mp (f hi)).2
    have L := H.subset small.1
    have R := cut_rank P s g
    have u := covered_ge (order_ge K) (sum_nonneg L.nonneg)
    have v := covered_ge (order_ge K) (sum_nonneg H.nonneg)
    have C := combine (order_split K) u v (cut_positive G) (alternatives H G B)
      (ih _ small L)
    exact ⟨C.1.mono v le_rfl R,C.2.mono le_rfl R⟩

/-- The Plücker rank of a fractional packing of lines over a finite field
is at least the square of the base-q² logarithm of its covered volume. -/
theorem fractional_rank (H : Packing P w s) :
    (log (1 + ((order K)^2-1)*(∑ i ∈ s, w i)) / (2 * log (order K)))^2 ≤
      (finrank K (plucker P s) : ℝ) := by
  have D : 0 < log (order K) := log_pos (by linarith [order_ge K])
  rw [div_pow, div_le_iff₀ (by positivity)]
  have C := (fractional_aux H).1
  unfold Budget covered at C
  linarith

/-- At the volume of a complete d-dimensional spread over the quadratic
extension, every fractional packing needs at least d² dimensions. -/
theorem square_rank (H : Packing P w s) (d : ℕ)
    (cover : (order K)^(2*d) ≤ 1 + ((order K)^2-1)*(∑ i ∈ s, w i)) :
    d^2 ≤ finrank K (plucker P s) := by
  have Q : 1 < order K := by linarith [order_ge K]
  have C := log_sq_mono (one_le_pow₀ Q.le) cover
  rw [log_pow] at C
  push_cast at C
  have A := (fractional_aux H).1
  unfold Budget covered at A
  have T : (d:ℝ)^2 ≤ (finrank K (plucker P s) : ℝ) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (log_pos Q))
    linarith
  exact_mod_cast T

end FourierInference.Spread
