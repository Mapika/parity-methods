module

public import FourierInference.Envelope

/-!
# When the longest repetition length suffices

At q = 1 the exact condition, uniform over the truncation order, is
-log(1-δ) ≤ 2δ. The discounted comparison needs a different condition.
-/

open Finset Real

@[expose] public section

noncomputable section
namespace FourierInference

variable {δ q x : ℝ}

theorem scalarTail_succ (x : ℝ) (n : ℕ) :
    scalarTail x (n+1) = scalarTail x n - x^(n+1)/((n : ℝ)+1) := by
  rw [scalarTail, scalarTail, sum_range_succ, sub_add_eq_sub_sub]

theorem scalarTail_step (h : 0 ≤ x) (h' : x < 1) (n : ℕ) :
    scalarTail x (n+1) ≤ x * scalarTail x n := by
  refine hasSum_le ?_ (scalarTail_sum h h' (n+1)) ((scalarTail_sum h h' n).mul_left x)
  intro k
  rw [← mul_div_assoc, ← pow_succ', show k + (n+1) = k+n+1 by omega]
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem scalarTail_power (h : 0 ≤ x) (h' : x < 1) (ht : -log (1-x) ≤ 2*x) (n : ℕ) :
    scalarTail x (n+1) ≤ x^(n+1) := by
  induction n with
  | zero =>
    rw [scalarTail_succ, scalarTail_zero]
    norm_num
    linarith
  | succ n ih =>
    exact (scalarTail_step h h' _).trans
      ((mul_le_mul_of_nonneg_left ih h).trans_eq (pow_succ' x _).symm)

theorem scalarTail_scaled (h : 0 ≤ x) (h' : x < 1) (ht : -log (1-x) ≤ 2*x) (n : ℕ) :
    ((n : ℝ)+1)*scalarTail x n ≤ -log (1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := scalarTail_power h h' ht n
    have hu : ((n : ℝ)+1) * (scalarTail x n - scalarTail x (n+1)) = x^(n+1) := by
      rw [scalarTail_succ, sub_sub_cancel]
      field_simp
    push_cast
    linarith

/-- Only need to compare a length d with the next multiple of d above K. -/
theorem envelope_of_scaled (hd : 0 ≤ δ) (hd' : δ < 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hc : ∀ d n : ℕ, 0 < d → ((n : ℝ)+1)*scalarTail (δ*q^d) n ≤
      -log (1-δ*(q^d)^(n+1))) (K b : ℕ) :
    codeEnvelope δ q K b = logMajorant δ (max K b + 1) q := by
  refine le_antisymm (sup'_le _ _ ?_) (logMajorant_le_envelope _ _ _ _)
  intro d h
  obtain ⟨hl, _⟩ := mem_Icc.mp h
  have hp : 0 < d := by omega
  let n := K/d
  have hk : K < (n+1)*d := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have he : max K b + 1 ≤ (n+1)*d := by rw [Nat.succ_mul] at hk ⊢; omega
  refine le_trans ?_
    (logMajorant_mono hd le_rfl hd' hq hq' (Nat.succ_pos _) he)
  rw [multipleTail, logMajorant, div_le_div_iff₀ (by positivity) (by positivity),
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.mul_comm, pow_mul]
  convert mul_le_mul_of_nonneg_right (hc d n hp) (Nat.cast_nonneg (α := ℝ) d) using 1
  ring

theorem length_one_test (he : codeEnvelope δ q 1 0 ≤ logMajorant δ 2 q) :
    2 * scalarTail (δ*q) 1 ≤ -log (1-δ*q^2) := by
  have hh : multipleTail δ q 1 1 ≤ codeEnvelope δ q 1 0 :=
    le_sup' (multipleTail δ q 1) (mem_Icc.mpr (by decide))
  have hl := hh.trans he
  norm_num [multipleTail, logMajorant] at hl
  linarith

/-- The boundary threshold is necessary and sufficient for all orders
and packing delays. A single order-one truncation proves necessity. -/
theorem boundary_threshold (hd : 0 ≤ δ) (hd' : δ < 1) :
    (∀ K b, codeEnvelope δ 1 K b = logMajorant δ (max K b + 1) 1) ↔
      -log (1-δ) ≤ 2*δ := by
  constructor
  · intro h
    have h' := length_one_test (show codeEnvelope δ 1 1 0 ≤ logMajorant δ 2 1 from (h 1 0).le)
    norm_num [scalarTail_succ] at h'
    linarith
  · intro ht
    apply envelope_of_scaled hd hd' zero_le_one le_rfl
    intro d n _
    simpa only [one_pow, mul_one] using scalarTail_scaled hd hd' ht n

end FourierInference
