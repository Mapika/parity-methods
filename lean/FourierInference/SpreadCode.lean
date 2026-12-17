module

public import FourierInference.SpreadPolar

/-!
# Quadratic binary codes with fractional triple repair

The generator columns span the ambient binary space. Repair at the origin
on every listed triple suffices. No coordinate symmetry is assumed.
-/

open Finset Module
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Spread

open scoped Classical
variable {V Y I : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup Y] [Module (ZMod 2) Y] {F : V → Y}

variable {a b : I → V} {s : Finset I} {w : I → ℝ}

omit [Module (ZMod 2) V] in
theorem repair_diff {x y : V} (h : F x + F y + F (x+y) = F 0) : diff₂ F x y = 0 := by
  unfold diff₂
  rw [← h]
  calc
    _ = F (x+y) + F (x+y) := by abel
    _ = 0 := twice _

variable [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) Y] [Fintype V]

/-- At every fractional packing size, the ambient generator dimension plus
the square-log penalty fits in the dimension of the quadratic polynomials. -/
theorem weighted_dimension (H : Quadratic F)
    (spans : Submodule.span (ZMod 2) (Set.range F) = ⊤)
    (dim : ∀ i, finrank (ZMod 2) (Submodule.span (ZMod 2) ({a i, b i} : Set V)) = 2)
    (repair : ∀ i ∈ s, F (a i) + F (b i) + F (a i + b i) = F 0)
    (nn : ∀ i ∈ s, 0 ≤ w i) (loads : Loads (ZMod 2) a b w s) :
    let n := finrank (ZMod 2) V
    (finrank (ZMod 2) Y : ℝ) + (Real.log (1 + 3*(∑ i ∈ s, w i)) / (2 * Real.log 2))^2 ≤
      ((n.choose 2 + n + 1 : ℕ) : ℝ) := by
  have K := exterior_kernel dim H.polar (s := s)
    (fun i hi => (H.eval _ _).trans (repair_diff (repair i hi)))
  have G := fractional_rank (ofLoads dim nn loads)
  have D := dimension_affine H spans
  have R := H.polar.finrank_range_add_finrank_ker
  rw [exteriorPower.finrank_eq] at R
  norm_num [order, ZMod.card] at G
  have A : finrank (ZMod 2) Y + finrank (ZMod 2) H.polar.ker ≤
      (finrank (ZMod 2) V).choose 2 + finrank (ZMod 2) V + 1 := by omega
  apply le_trans (add_le_add_right (G.trans (Nat.cast_le.mpr K)) _)
  exact_mod_cast A

/-- Full coverage on a vector space of size 4^d gives the sharp quadratic
dimension bound 1+d(d+1). -/
theorem quadratic_dimension (H : Quadratic F)
    (spans : Submodule.span (ZMod 2) (Set.range F) = ⊤)
    (dim : ∀ i, finrank (ZMod 2) (Submodule.span (ZMod 2) ({a i, b i} : Set V)) = 2)
    (repair : ∀ i ∈ s, F (a i) + F (b i) + F (a i + b i) = F 0)
    (nn : ∀ i ∈ s, 0 ≤ w i) (loads : Loads (ZMod 2) a b w s)
    (d : ℕ) (n : finrank (ZMod 2) V = 2*d)
    (full : (4:ℝ)^d ≤ 1 + 3*(∑ i ∈ s, w i)) :
    finrank (ZMod 2) Y ≤ 1+d*(d+1) := by
  have K := exterior_kernel dim H.polar (s := s)
    (fun i hi => (H.eval _ _).trans (repair_diff (repair i hi)))
  have E : order (ZMod 2) = 2 := by norm_num [order, ZMod.card]
  have C := square_rank (ofLoads dim nn loads) d (by
    rw [E, pow_mul]
    norm_num
    exact full)
  have D := dimension_affine H spans
  have R := H.polar.finrank_range_add_finrank_ker
  rw [exteriorPower.finrank_eq, n, Nat.choose_two_right] at R
  rw [n] at D
  have M : 2*d*(2*d-1) + 2*d = 4*d^2 := by
    rcases d with _|d
    · norm_num
    rw [Nat.mul_succ, Nat.add_sub_assoc (by decide : 1 ≤ 2)]
    ring
  rw [Nat.mul_add d d 1, mul_one, ← sq]
  omega

end FourierInference.Spread
