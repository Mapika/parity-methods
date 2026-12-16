module

public import FourierInference.TreeZeros
public import FourierInference.GateGap

/-!
# Balanced wires and a count encoded by a zero

The selector makes one slice of a linear code a repetition of a
quadratic Boolean penalty. A pair of tree messages gives a known offset.
These checks concern the local rules and the scalar decoder.
-/

open Real

@[expose] public section

noncomputable section
namespace FourierInference.Transition

open Complex (I)

def penalty (x y v : Bool) : ℤ :=
  (x.toNat : ℤ)*y.toNat - 2*x.toNat*v.toNat - 2*y.toNat*v.toNat + 3*v.toNat

theorem penalty_nonnegative (x y v : Bool) :
    0 ≤ penalty x y v ∧ (penalty x y v = 0 ↔ v = (x && y)) := by
  cases x <;> cases y <;> cases v <;> decide

theorem product_as_xor (x y : Bool) :
    2 * (x.toNat : ℤ) * y.toNat = (x.toNat : ℤ) + y.toNat - (x ^^ y).toNat := by
  cases x <;> cases y <;> decide

def swapWeight (x y : Bool) : ℕ :=
  x.toNat + y.toNat + (x ^^ y).toNat + y.toNat + x.toNat

/-- Swap the groups (a, !a), (b, !b). The first and second new central
bits are complements. Exactly ten of the twenty new bits are on. -/
theorem balanced_swap (a b : Bool) :
    swapWeight (!a) b + swapWeight a b + swapWeight (!a) (!b) + swapWeight a (!b) = 10 ∧
      ((!a) ^^ b) = !(a ^^ b) := by
  cases a <;> cases b <;> decide

/-- Tree roots have ratio -I*a. The two slices of the remaining network
have sums P and I*Q. This is the entire sum, before any division. -/
theorem selector_formula (E a P Q : ℝ) :
    let root : Pair := (E,-a*E)
    (∑ x : Bool, entry (P,Q) x *
      ∑ z : Bool, entry root z * entry root (x ^^ z)) =
      ((E^2*((1-a^2)*P+2*a*Q) : ℝ) : ℂ) := by
  dsimp only
  simp_rw [← entry_xor]
  rw [Fintype.sum_bool]
  simp [entry, xorPair]
  linear_combination -2 * a * E^2 * Q * Complex.I_sq

def decoder (a u : ℝ) := (a^2-1)/(2*a*u)

/-- u is the known positive monomial t^K, x is the small error in the
zero-selector slice, and y is the leakage from nonsolutions. -/
theorem decode_factor {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (x y N : ℝ) :
    (1-a^2)*(1+x) + 2*a*(u*(N+y)) =
      2*a*u*(N+y-decoder a u*(1+x)) := by
  rw [decoder]
  field_simp
  ring

theorem decode_zero {a u x y N : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hx : 0 ≤ x) (he : |y-N*x| ≤ 1/64)
    (hz : (1-a^2)*(1+x)+2*a*(u*(N+y))=0) :
    |decoder a u - N| ≤ 1/64 := by
  rw [decode_factor ha hu] at hz
  have hh := (mul_eq_zero.mp hz).resolve_left (by positivity)
  have heq : y-N*x = (decoder a u-N)*(1+x) := by linarith
  rw [heq, abs_mul, abs_of_pos (by linarith : 0 < 1+x)] at he
  nlinarith [abs_nonneg (decoder a u-N)]

theorem calibrated_gap {a u x y N H : ℝ} (ha : 0 < a) (hu : 0 < u)
    (he : |y-decoder a u*x| ≤ 1/256)
    (hcal : |decoder a u-(H+1/2)| ≤ 1/512) :
    |((1-a^2)*(1+x)+2*a*(u*(N+y))) / (a*u) - (2*(N-H)-1)| ≤ 1/64 := by
  rw [decode_factor ha hu, mul_assoc (2:ℝ) a, mul_assoc, mul_div_assoc, mul_comm (a*u),
    mul_div_cancel_right₀ _ (by positivity)]
  obtain ⟨hl,hr⟩ := abs_le.mp he
  obtain ⟨hc,hd⟩ := abs_le.mp hcal
  rw [abs_le]
  constructor <;> linarith

end FourierInference.Transition
