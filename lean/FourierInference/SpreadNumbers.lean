module

public import FourierInference.SpreadScale
public import Mathlib.Tactic.IntervalCases

/-!
# Rational comparisons for line packings

Five intervals suffice for the additive regime in the binary case. Each endpoint
comparison uses integer powers.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open Real

/-- A stronger induction invariant in the first few binary ranks. -/
def first : ℕ → ℝ
  | 0 => 1
  | 1 => 4
  | 2 => 7
  | 3 => 10
  | 4 => 16
  | _ => 19

def Start (q : ℝ) (s : ℕ) (u : ℝ) : Prop :=
  q = 2 → s ≤ 5 → u ≤ first s

theorem Start.mono {q u v : ℝ} {s k : ℕ} (h : Start q s v) (hu : u ≤ v)
    (hs : s ≤ k) : Start q k u := by
  intro e b
  refine hu.trans ((h e (hs.trans b)).trans ?_)
  have := hs.trans b
  interval_cases s <;> interval_cases k <;> first | omega | norm_num [first]

theorem startStep {q u v : ℝ} {s r : ℕ} (hr : 1 ≤ r)
    (h : (v ≤ q^(r+1) ∧ v ≤ q^2 * u) ∨
      (v-u ≤ (q+1)*(q^r-1) ∧ v-1 ≤ (u-1)*(q+1)))
    (hs : Start q s u) : Start q (s+r) v := by
  intro e b
  have H := hs e (by omega)
  subst q
  have : s ≤ 4 := by omega
  have : r ≤ 5 := by omega
  interval_cases s <;> interval_cases r <;> try omega
  all_goals norm_num [first] at H h ⊢
  all_goals rcases h with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

theorem otherBox {q u v : ℝ} {s : ℕ} (hq : 3 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Budget q s u) (lo : 1 ≤ s) (h : v-u ≤ (q+1)*(q-1)) :
    Budget q (s+1) v := by
  have E : (1:ℝ) ≤ s := by exact_mod_cast lo
  have A : (2:ℝ)*log q = log (q^2) := by rw [log_pow]; norm_num
  have B := logCompare 3 2 (a := 2) (b := q) (by norm_num) (by nlinarith)
  norm_num at B
  refine gainBox (a := q^2) (b := 2*q^2) 2 (8/3) (by linarith)
    hu hv (by nlinarith) (by nlinarith) (by linarith) (by norm_num)
    A.le ?_ (by norm_num) (by push_cast; linarith) hs
  rw [log_mul (by norm_num) (by nlinarith)]
  linarith

theorem binBox1 {u v : ℝ} {s : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Budget 2 s u) (lo : 1 ≤ s) (h : v-u ≤ 3) : Budget 2 (s+1) v := by
  have E : (1:ℝ) ≤ s := by exact_mod_cast lo
  have A := logCompare 2 1 (a := 2) (b := 4) (by norm_num) (by norm_num)
  have B := logCompare 11 31 (a := 7) (b := 2) (by norm_num) (by norm_num)
  norm_num at A B
  exact gainBox (a := 4) (b := 7) (2/1) (31/11) (by norm_num)
    hu hv (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (by linarith) (by norm_num) (by push_cast; linarith) hs

theorem binBox2 {u v : ℝ} {s : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Budget 2 s u) (lo : 3 ≤ s) (h : v-u ≤ 9) : Budget 2 (s+2) v := by
  have E : (3:ℝ) ≤ s := by exact_mod_cast lo
  have A := logCompare 13 4 (a := 2) (b := 10) (by norm_num) (by norm_num)
  have B := logCompare 4 17 (a := 19) (b := 2) (by norm_num) (by norm_num)
  norm_num at A B
  exact gainBox (a := 10) (b := 19) (13/4) (17/4) (by norm_num)
    hu hv (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (by linarith) (by norm_num) (by push_cast; linarith) hs

theorem binBox3 {u v : ℝ} {s : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Budget 2 s u) (lo : 4 ≤ s) (h : v-u ≤ 21) : Budget 2 (s+3) v := by
  have E : (4:ℝ) ≤ s := by exact_mod_cast lo
  have A := logCompare 4 1 (a := 2) (b := 16) (by norm_num) (by norm_num)
  have B := logCompare 4 21 (a := 37) (b := 2) (by norm_num) (by norm_num)
  norm_num at A B
  exact gainBox (a := 16) (b := 37) (4/1) (21/4) (by norm_num)
    hu hv (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (by linarith) (by norm_num) (by push_cast; linarith) hs

theorem binBox4 {u v : ℝ} {s : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Budget 2 s u) (lo : 6 ≤ s) (h : v-u ≤ 45) : Budget 2 (s+4) v := by
  have E : (6:ℝ) ≤ s := by exact_mod_cast lo
  have A := logCompare 19 4 (a := 2) (b := 28) (by norm_num) (by norm_num)
  have B := logCompare 5 31 (a := 73) (b := 2) (by norm_num) (by norm_num)
  norm_num at A B
  exact gainBox (a := 28) (b := 73) (19/4) (31/5) (by norm_num)
    hu hv (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (by linarith) (by norm_num) (by push_cast; linarith) hs

theorem binBox5 {u v : ℝ} {s : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Budget 2 s u) (lo : 8 ≤ s) (h : v-u ≤ 93) : Budget 2 (s+5) v := by
  have E : (8:ℝ) ≤ s := by exact_mod_cast lo
  have A := logCompare 28 5 (a := 2) (b := 49) (by norm_num) (by norm_num)
  have B := logCompare 13 93 (a := 142) (b := 2) (by norm_num) (by norm_num)
  norm_num at A B
  exact gainBox (a := 49) (b := 142) (28/5) (93/13) (by norm_num)
    hu hv (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (by linarith) (by norm_num) (by push_cast; linarith) hs

/-- Small ranks can be tested using powers of the argument itself. -/
theorem binaryLower {s : ℕ} {u a : ℝ} (m n : ℕ) (hu : 1 ≤ u) (ha : 1 ≤ a)
    (low : 2^n ≤ a^m) (hm : 0 < (m:ℝ)) (gap : 4*(s:ℝ)*m^2 ≤ (n:ℝ)^2)
    (hs : Budget 2 s u) : u ≤ a := by
  have B := logCompare n m (a := 2) (by norm_num) low
  have L := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have R := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) L) B 2
  rw [mul_pow, mul_pow] at R
  apply (log_le_log_iff (by linarith : 0 < u) (by linarith : 0 < a)).mp
  have C : (log u)^2 ≤ (log a)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
    unfold Budget at hs
    linarith [mul_le_mul_of_nonneg_right gap (sq_nonneg (log 2)),
      mul_le_mul_of_nonneg_left hs (sq_nonneg (m:ℝ))]
  nlinarith [log_nonneg hu, log_nonneg ha]

theorem binaryUpper {s : ℕ} {v : ℝ} (z : ℝ) (m n : ℕ) (hv : 1 ≤ v)
    (a : v ≤ z) (b : z^m ≤ 2^n) (hm : 0 < (m:ℝ))
    (cp : (n:ℝ)^2 ≤ 4*(s:ℝ)*m^2) : Budget 2 s v := by
  have h := logCompare m n (a := z) (b := 2) (by linarith) b
  apply logCap hv (a := (n:ℝ)/m)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_left
      (log_le_log (by linarith : 0 < v) a) hm.le]
  · rwa [div_pow, div_le_iff₀ (sq_pos_of_pos hm)]

theorem sLimit {u : ℝ} {s : ℕ} (hu : 1 ≤ u) (hs : Budget 2 s u)
    (h : Start 2 s u) (k : s ≤ 7) :
    u ≤ if s = 7 then 40 else if s = 6 then 30 else first s := by
  split_ifs with a b
  · subst s
    exact binaryLower 10 53 hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs
  · subst s
    exact binaryLower 10 49 hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs
  · exact h rfl (by omega)

theorem lowCases {s r : ℕ} {u v : ℝ} (hr : 1 ≤ r) (rh : r ≤ 5)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hs : Budget 2 s u) (h : Start 2 s u)
    (wa : v-u ≤ 3*(2^r-1)) (wb : v-1 ≤ (u-1)*3) : Budget 2 (s+r) v := by
  by_cases h0 : s = 0
  · have H := h rfl (by omega)
    rw [h0] at H
    norm_num [first] at H
    have V : v = 1 := by linarith
    simp [V, Budget]
    positivity
  have s0 : 1 ≤ s := by omega
  interval_cases r
  · norm_num at wa
    exact binBox1 hu hv hs s0 (by linarith)
  · norm_num at wa
    by_cases low : 3 ≤ s
    · exact binBox2 hu hv hs low (by linarith)
    have M := sLimit hu hs h (by omega)
    have : s ≤ 2 := by omega
    interval_cases s <;> norm_num [first] at M
    · exact binaryUpper 10 3 10 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 16 1 4 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at wa
    by_cases low : 4 ≤ s
    · exact binBox3 hu hv hs low (by linarith)
    have M := sLimit hu hs h (by omega)
    have : s ≤ 3 := by omega
    interval_cases s <;> norm_num [first] at M
    · exact binaryUpper 10 1 4 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 19 3 13 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 28 6 29 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at wa
    by_cases low : 6 ≤ s
    · exact binBox4 hu hv hs low (by linarith)
    have M := sLimit hu hs h (by omega)
    have : s ≤ 5 := by omega
    interval_cases s <;> norm_num [first] at M
    · exact binaryUpper 10 1 4 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 19 2 9 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 28 1 5 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 46 5 28 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 55 1 6 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at wa
    by_cases low : 8 ≤ s
    · exact binBox5 hu hv hs low (by linarith)
    have M := sLimit hu hs h (by omega)
    have : s ≤ 7 := by omega
    interval_cases s <;> norm_num [first] at M
    · exact binaryUpper 10 1 4 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 19 1 5 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 28 1 5 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 46 1 6 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 55 1 6 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 88 2 13 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · exact binaryUpper 118 9 62 hv (by linarith) (by norm_num) (by norm_num) (by norm_num)

/-- The nonspanning cut, including the small-rank cases. -/
theorem deficientStep {q u v : ℝ} {s r : ℕ} (hq : q = 2 ∨ 3 ≤ q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hr : 1 ≤ r)
    (wa : v-u ≤ (q+1)*(q^r-1)) (wb : v-1 ≤ (u-1)*(q+1))
    (hs : Budget q s u) (h : Start q s u) : Budget q (s+r) v := by
  have H : 2 ≤ q := by rcases hq with e|e <;> linarith
  obtain _ | m := r
  · omega
  by_cases C : 5 ≤ m ∨ (3 ≤ q ∧ 1 ≤ m) ∨ 5 ≤ q
  · apply largeCases H hu hv C _ _ hs
    · linarith
    · linarith
  rcases hq with e | e
  · subst q
    exact lowCases hr (by omega) hu hv hs h (by linarith) (by linarith)
  have m0 : m = 0 := by
    by_contra n
    exact C (.inr (.inl ⟨e, by omega⟩))
  subst m
  rw [pow_one] at wa
  by_cases N : 1 ≤ s
  · exact otherBox e hu hv hs N wa
  have E : s = 0 := by omega
  subst s
  have : log u ≤ 0 := by
    unfold Budget at hs
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hs
    nlinarith
  have K : u ≤ 1 := (log_le_log_iff (by linarith) (by norm_num)).mp
    (by simpa using this)
  have V : v = 1 := by nlinarith
  simp [V, Budget]
  positivity

end FourierInference.Spread
