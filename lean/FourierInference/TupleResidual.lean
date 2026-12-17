module

public import FourierInference.TupleTree
public import FourierInference.TupleEndpoint

/-!
# Uniform approximation by recursive tree predictions

This part starts with an ensemble of decision trees for each target at a
fixed clean word. The error bound includes extra wrong mass from pruning.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

variable {I S L : Type*} [Fintype L] [Fintype S] [DecidableEq S]
  {a b e η : ℝ} {r j R : ℕ}

def word (z : I → S) (i : I) := point (z i)

variable (P : I → Ensemble I S L (r+1)) (z : I → S)

def next (e : ℝ) (v : I → S → ℝ) (i : I) (y : S) :=
  ((P i).mean z y - (P i).top (word z - v) y) / (1-e)

def predict (e : ℝ) : ℕ → I → S → ℝ
  | 0 => word z
  | k+1 => next P z e (predict e k)

theorem one_step (hd : 0 < 1-e) (he : 0 ≤ η) (v : I → S → ℝ) (i : I)
    (hp : 1 - (P i).mean z (z i) ≤ e + η) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i, norm₁ ((word z - v) i) ≤ c) :
    (1-e)*norm₁ ((word z - next P z e v) i) ≤ e + 2*η + c^(r+1) := by
  let u := fun y => (1-e)*point (z i) y - (P i).mean z y
  let w := (P i).top (word z-v)
  have heq : (word z-next P z e v) i = fun y => (u + w) y / (1-e) := by
    funext y
    simp only [u, w, Pi.sub_apply, Pi.add_apply, word, next]
    field_simp
    ring
  rw [heq, norm_div _ hd, mul_div_cancel₀ _ hd.ne']
  apply (norm_add u w).trans
  exact add_le_add (error_bound _ ((P i).mean_law z) he hp)
    ((P i).estimate (word z-v) hc hv)

theorem expansion (hd : 0 < 1-e) (v : I → S → ℝ) (i : I) (y : S) :
    (1-e)*next P z e v i y =
      (P i).mean z y - (P i).top (word z) y +
        ∑ l, (P i).weights l * (((P i).tree l).linearStep (word z) v y) := by
  rw [next, mul_div_cancel₀ _ hd.ne', ← (P i).telescope]
  ring

variable (H : Stable a b e η r R) (ok : ∀ i, 1 - (P i).mean z (z i) ≤ e + η)
include H ok

theorem error (hj : j ≤ R) (i : I) :
    norm₁ ((word z - predict P z e j) i) ≤ a + (j:ℝ)*tick b R := by
  induction j generalizing i with
  | zero => simpa [predict, norm₁] using H.nn
  | succ j ih =>
    rw [predict, Nat.cast_succ]
    have hj' : j ≤ R := by omega
    apply le_of_mul_le_mul_left _ H.scale
    have hc := add_nonneg H.nn (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) H.tick_nn)
    exact (one_step P z H.scale H.pruning _ i (ok i) hc (ih hj')).trans (H.advance hj')

theorem endpoint (i : I) :
    norm₁ ((word z - predict P z e R) i) ≤ a + b :=
  (error P z H ok le_rfl i).trans (add_le_add_right (H.up le_rfl) _)

theorem signs (i : I) (s : S → ℝ) (hs : ∀ y, |s y| ≤ 1) :
    |s (z i) - ∑ y, s y * predict P z e R i y| ≤ a + b := by
  have K : s (z i) = ∑ y, s y * word z i y := by simp [word, point]
  rw [K, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (endpoint P z H ok i)
  apply sum_le_sum
  intro y _
  simp only [Pi.sub_apply, ← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hs y)

omit H ok in
theorem three_stable (R : ℕ) {η : ℝ} (hn : 0 ≤ η) (hs : η ≤ 1/(256*(R+1:ℝ)^2)) :
    Stable (1/2) (1/32) (1/4) η 2 R := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hn, ?_⟩
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4)).trans
  unfold tick
  field_simp
  norm_num

omit H ok in
theorem seven_slope {r : ℕ} (hr : 6 ≤ r) :
    (r+1:ℝ)*(2/3:ℝ)^r ≤ 1-266/729 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [Nat.cast_succ, pow_succ]
    apply le_trans _ ih
    rw [← mul_assoc, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (6:ℝ) ≤ r := by exact_mod_cast hr
    linarith

omit H ok in
theorem many_stable (R : ℕ) (hr : 6 ≤ r) (hn : 0 ≤ η)
    (hs : η ≤ 1/(32*(r+1:ℝ)^2*(R+1:ℝ)^2)) :
    Stable (2/3) (1/(4*(r+1:ℝ)^2)) (266/729) η r R := by
  have K : (6:ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨by norm_num, ?_, by positivity, by norm_num, ?_, seven_slope hr, ?_, hn, ?_⟩
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    nlinarith
  · have L := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2:ℝ)/3 ≤ 1)
      (by omega : 7 ≤ r+1)
    linarith
  · field_simp
    norm_num
  · apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4)).trans
    unfold tick
    field_simp
    norm_num

end FourierInference.Tuple
