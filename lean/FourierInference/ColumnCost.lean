module

public import FourierInference.ColumnBits

/-!
# Cost of decoding a subset of a shortest sum

The loss in Hamming distance is at most twice the distance between subset
sums. If doubling every label gives zero, the factor two disappears.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I J : Type*} [AddCommGroup G]

/-- The extra discount is one when a double costs one and two when it vanishes. -/
structure Cost (v : I → G) (discount : ℕ) where
  w : G → ℕ
  zero : w 0 = 0
  neg : ∀ a, w (-a) = w a
  triangle : ∀ a b, w (a + b) ≤ w a + w b
  single : ∀ i, w (v i) ≤ 1
  double : ∀ i, w (v i + v i) + discount ≤ 2

def part (u : G) (b : Bool) : G := if b then u else 0

def subsetSum [Fintype J] (u : J → G) (b : J → Bool) : G := ∑ i, part (u i) (b i)

variable {v : I → G} {d : ℕ} (C : Cost v d)

namespace Cost

theorem sub (x y : G) : C.w (x - y) ≤ C.w x + C.w y := by
  simpa only [sub_eq_add_neg, C.neg] using C.triangle x (-y)

theorem sum_cost [Fintype J] (u : J → G) : C.w (∑ i, u i) ≤ ∑ i, C.w (u i) := by
  classical
  suffices ∀ s : Finset J, C.w (∑ i ∈ s, u i) ≤ ∑ i ∈ s, C.w (u i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [C.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (C.triangle _ _).trans (Nat.add_le_add_left ih _)

theorem bit_cost (i : I) (b c : Bool) :
    C.w (v i - (part (v i) b - part (v i) c)) +
    C.w (v i + (part (v i) b - part (v i) c)) + d * miss b c ≤ 2 := by
  have H := C.single i
  have Hd := C.double i
  cases b <;> cases c <;> simp [miss, part, C.zero, sub_eq_add_neg] <;> omega

variable [Fintype J]

theorem subset_distance (u : J → I) (hu : C.w (∑ i, v (u i)) = Fintype.card J)
    (b c : J → Bool) :
    d * errors b c ≤ 2 * C.w (subsetSum (v ∘ u) b - subsetSum (v ∘ u) c) := by
  let g := ∑ i, v (u i)
  let delta (i : J) := part (v (u i)) (b i) - part (v (u i)) (c i)
  let z := ∑ i, delta i
  have eq : subsetSum (v ∘ u) b - subsetSum (v ∘ u) c = z :=
    (sum_sub_distrib (f := fun i => part (v (u i)) (b i))
      (g := fun i => part (v (u i)) (c i))).symm
  have H : (∑ i, (C.w (v (u i) - delta i) + C.w (v (u i) + delta i) + d * miss (b i) (c i)))
      ≤ ∑ _i : J, 2 := sum_le_sum fun i _ => C.bit_cost (u i) (b i) (c i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at H
  have h₁ := C.sum_cost (fun i => v (u i) - delta i)
  have h₂ := C.sum_cost (fun i => v (u i) + delta i)
  rw [sum_sub_distrib] at h₁
  rw [sum_add_distrib] at h₂
  have hm := C.triangle (g - z) z
  have hp := C.sub (g + z) z
  rw [sub_add_cancel] at hm
  rw [add_sub_cancel_right] at hp
  rw [eq, errors]
  unfold g z at *
  omega

theorem decode (u : J → I) (hu : C.w (∑ i, v (u i)) = Fintype.card J) (t : ℕ) :
    ∃ guess : G → J → Bool, ∀ b y, C.w (y - subsetSum (v ∘ u) b) ≤ t →
      d * errors b (guess y) ≤ 4 * t := by
  classical
  have H (y : G) : ∃ c : J → Bool, ∀ b : J → Bool, C.w (y - subsetSum (v ∘ u) b) ≤ t →
      C.w (y - subsetSum (v ∘ u) c) ≤ t := by
    by_cases h : ∃ b, C.w (y - subsetSum (v ∘ u) b) ≤ t
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, fun _ _ => hb⟩
    · exact ⟨fun _ => false, fun b hb => (h ⟨b, hb⟩).elim⟩
  let guess := fun y => Classical.choose (H y)
  refine ⟨guess, ?_⟩
  intro b y hb
  have hc : C.w (y - subsetSum (v ∘ u) (guess y)) ≤ t :=
    Classical.choose_spec (H y) b hb
  have hs := C.sub (y - subsetSum (v ∘ u) (guess y)) (y - subsetSum (v ∘ u) b)
  rw [sub_sub_sub_cancel_left] at hs
  have hl := C.subset_distance u hu b (guess y)
  omega

variable [DecidableEq G] [Fintype I]

theorem walk_cost (r : ℕ) {s : G} (hs : walk v r s ≠ 0) : C.w s ≤ r := by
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
    exact H'.trans (Nat.add_le_add (ih hb) (C.single b))

end Cost

end FourierInference.Column
