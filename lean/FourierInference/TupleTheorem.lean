module

public import FourierInference.TupleField

/-!
# Odd-query linear correction over finite fields

From adaptive decoder success above guessing on every admissible received
word to a sparse expression for every linear form and a dimension bound.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

variable {G K I : Type*} [Field K] [AddCommGroup G] [Module K G]
  [Fintype I] [DecidableEq K] [Fintype K] [Fintype G]
  {v : I → G} {a h m s j d : ℕ}

theorem finite_at (hs : Spans K v) (H : Corrects K v a (h+h+1)) (hm : 0 < m)
    (hb : m ≤ Fintype.card I) (hc : (h+h+1)*m < a+(h+h+1))
    (ready : Ready (alphabet I K) h s j (alphabet I K / (m : ℝ))) :
    (∀ g, ∃ c : I → K, (∑ i, c i • v i) = g ∧ #{i | c i ≠ 0} ≤ radius h s j) ∧
    Fintype.card G ≤ (alphabet I K + radius h s j - 1).choose (radius h s j) := by
  classical
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have rep := make_batch H hb hc
  let T (x : Labels I K) := Classical.choose (rep x)
  have ok (x : Labels I K) : (T x).Balanced (alphabet I K / (m : ℝ)) :=
    Classical.choose_spec (rep x)
  have he : Fintype.card (Labels I K) = alphabet I K := labels_card I K
  have hr : Ready (Fintype.card (Labels I K)) h s j (alphabet I K / (m:ℝ)) := by
    rwa [he]
  let i : I := Classical.arbitrary I
  have gen := copies_generate hs
  have hz := dummy_zero K v i
  have B := short gen (reflection K v) T ok hr hz (closed_double K v)
  refine ⟨fun g => sparse (unpad gen (B g)), ?_⟩
  rw [← he]
  exact volume gen hz B

def limit (N h d : ℕ) := radius h (2048*h*N/d) (Nat.clog 2 (8*d))

theorem odd_query (hs : Spans K v) (H : Corrects K v a (h+h+1)) (ha : 0 < a)
    (hn : a < Fintype.card I) (hh : 1 ≤ h) (hd : 1 ≤ d)
    (hm : d^h ≤ (a+2*h)/(2*h+1)) :
    (∀ g, ∃ c : I → K, (∑ i, c i • v i) = g ∧ #{i | c i ≠ 0} ≤ limit (alphabet I K) h d) ∧
    Fintype.card G ≤
      (alphabet I K + limit (alphabet I K) h d - 1).choose (limit (alphabet I K) h d) := by
  let m := (a+2*h)/(2*h+1)
  have hc : (h+h+1)*m < a+(h+h+1) := by
    have Hm : (2*h+1)*m ≤ a+2*h := Nat.mul_div_le _ _
    rwa [← two_mul, ← Nat.succ_eq_add_one, Nat.add_succ, Nat.lt_succ_iff]
  have hb : m ≤ Fintype.card I := by
    have Hm : m < a+1 := by
      rw [show m = _ from rfl, Nat.div_lt_iff_lt_mul (by omega : 0 < 2*h+1)]
      nlinarith
    omega
  have hm0 : 0 < m := lt_of_lt_of_le (pow_pos hd h) hm
  have hn' : m ≤ alphabet I K := by
    have hk : 1 ≤ Fintype.card K - 1 := by
      have := Fintype.one_lt_card (α := K)
      omega
    unfold alphabet
    exact (show m ≤ 2*Fintype.card I by omega).trans (Nat.le_mul_of_pos_right _ hk)
  have hl : 2048*h*alphabet I K ≤ d*(2048*h*alphabet I K/d+1) := by
    have H := Nat.div_add_mod (2048*h*alphabet I K) d
    have L := Nat.mod_lt (2048*h*alphabet I K) hd
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact finite_at hs H hm0 hb hc
    (scale hh hd hm hn' hl (Nat.le_pow_clog (by decide : 1 < 2) (8*d)))

theorem dimension {k : ℕ} {w : I → Fin k → K} (hs : Spans K w)
    (H : Corrects K w a (h+h+1)) (ha : 0 < a) (hn : a < Fintype.card I)
    (hh : 1 ≤ h) (hd : 1 ≤ d) (hm : d^h ≤ (a+2*h)/(2*h+1)) :
    Fintype.card K ^ k ≤
      (alphabet I K + limit (alphabet I K) h d - 1).choose (limit (alphabet I K) h d) := by
  have hx := (odd_query hs H ha hn hh hd hm).2
  rwa [Fintype.card_fun, Fintype.card_fin] at hx

end FourierInference.Tuple
