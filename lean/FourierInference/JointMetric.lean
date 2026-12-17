module

public import FourierInference.JointCore

/-!
# Separate the generating columns from the noise alphabet

Every noise label is allowed to cost up to M generating columns.
A short path between the distributions is needed only for a generator.
-/

open Finset FourierInference.Column FourierInference.Tuple
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Joint

variable {G I X J : Type*} [AddCommGroup G] {v : I → G} {u : X → G} {d : ℕ}
    [Fintype I] [DecidableEq G] (C : Cost u d)

theorem walk_expense {M : ℕ} (hm : ∀ i, C.w (v i) ≤ M) (r : ℕ) {s : G} (hs : walk v r s ≠ 0) : C.w s ≤ r * M := by
  induction r generalizing s with
  | zero =>
    by_cases h : s = 0
    · simp [h, C.zero]
    · simp [walk, h] at hs
  | succ r ih =>
    have H : ∃ b, walk v r (s - v b) ≠ 0 := by
      by_contra h
      apply hs
      exact expect_eq_zero fun b _ => by_contra fun hn => h ⟨b, hn⟩
    obtain ⟨b, hb⟩ := H
    have H' := C.triangle (s - v b) (v b)
    rw [sub_add_cancel] at H'
    rw [Nat.succ_mul]
    exact H'.trans (Nat.add_le_add (ih hb) (hm b))

variable [Nonempty I] [Fintype G] {ι : X → I}

theorem core_pair {r : ℕ} (h : ∀ i, divergence v r (ι i) ≤ 1 / 4) (x y : X) (z : G) :
    (∑ s, |walk v r (s - (z + v (ι x))) - walk v r (s - (z + v (ι y)))|) ≤ 1 := by
  have H (a : X) :
      ∑ s, |walk v r (s - (z + v (ι a))) - walk v (r + 1) (s - z)| ≤ 1 / 2 := by
    simp only [← sub_sub]
    rw [sum_shift (fun g => |walk v r (g - v (ι a)) - walk v (r + 1) g|) z]
    exact shift_close (h a)
  calc
    _ ≤ ∑ s, (|walk v r (s - (z + v (ι x))) - walk v (r + 1) (s - z)| +
        |walk v r (s - (z + v (ι y))) - walk v (r + 1) (s - z)|) := by
      apply sum_le_sum
      intro s _
      rw [abs_sub_comm (walk v r (s - (z + v (ι y)))) (walk v (r + 1) (s - z))]
      exact abs_sub_le _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [H x, H y]

theorem core_shift {r : ℕ} (h : ∀ i, divergence v r (ι i) ≤ 1 / 4) {o : X}
    (ho : v (ι o) = 0) (x : X) (z : G) :
    (∑ s, |walk v r (s - z) - walk v r (s - (z + v (ι x)))|) ≤ 1 := by
  simpa only [ho, add_zero] using core_pair h o x z


variable [Fintype J] [DecidableEq J]

theorem core_edge {t : ℕ} (ht : ∀ i, divergence v t (ι i) ≤ 1 / 4) {o : X}
    (ho : v (ι o) = 0) (u : J → X) (b : J → Bool) (j : J) :
    (∑ s, |walk v t (s - subsetSum (v ∘ ι ∘ u) b) -
      walk v t (s - subsetSum (v ∘ ι ∘ u) (flip j b))|) ≤ 1 := by
  have H := flip_sum (v ∘ ι ∘ u) b j
  cases h : b j with
  | false =>
    simp only [h, Bool.not_false, part, ↓reduceIte, Bool.false_eq_true, sub_zero, Function.comp_apply] at H
    rw [sub_eq_iff_eq_add.mp H, add_comm (v (ι (u j)))]
    exact core_shift ht ho (u j) _
  | true =>
    simp only [h, Bool.not_true, part, ↓reduceIte, Bool.false_eq_true, zero_sub, Function.comp_apply] at H
    have H' := congrArg Neg.neg H
    rw [neg_sub, neg_neg, sub_eq_iff_eq_add, add_comm (v (ι (u j)))] at H'
    rw [H']
    simp_rw [abs_sub_comm (walk v t (_ - (_ + v (ι (u j)))))]
    exact core_shift ht ho (u j) _
end FourierInference.Joint
