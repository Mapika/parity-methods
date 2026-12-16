module

public import FourierInference.RepairTemplates
public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# A small characteristic-two field for the repair constructions

The eight elements use the basis 1, α, α² of the polynomial quotient by X³ + X + 1.
The operations in this instance reduce in the kernel.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

structure K where
  digit : Fin 8
  deriving DecidableEq

instance : Fintype K := Fintype.ofEquiv (Fin 8) ⟨K.mk, K.digit, fun _ => rfl, fun _ => rfl⟩

def lit (n : ℕ) : K := ⟨⟨n % 8, mod_lt _ (by decide)⟩⟩

instance : Add K := ⟨fun x y => lit (x.digit.val ^^^ y.digit.val)⟩
instance : Mul K := ⟨fun x y => lit (scale x.digit.val y.digit.val)⟩
instance : Neg K := ⟨id⟩
instance : Inv K := ⟨fun x => lit ([0,1,5,6,7,2,3,4][x.digit.val]?.getD 0)⟩
instance : Zero K := ⟨lit 0⟩
instance : One K := ⟨lit 1⟩

set_option maxHeartbeats 2000000

instance : Field K := Field.ofMinimalAxioms K
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
  ⟨0, 1, by decide +kernel⟩

@[simp] theorem card_K : Fintype.card K = 8 := by decide +kernel

abbrev Space (d : ℕ) := Fin d → K

@[simp] theorem card_space (d : ℕ) : Fintype.card (Space d) = 8 ^ d := by
  simp [Space]

theorem neg_self {V : Type} [AddCommGroup V] [Module K V] (v : V) : -v = v := by
  calc
    -v = -(1 : K) • v := by rw [neg_smul, one_smul]
    _ = v := one_smul K v

theorem self_add {V : Type} [AddCommGroup V] [Module K V] (v : V) : v + v = 0 := by
  simpa only [neg_self v] using neg_add_cancel v

end FourierInference.Repair
