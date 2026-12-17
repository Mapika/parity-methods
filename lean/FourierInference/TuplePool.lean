module

public import FourierInference.ColumnMean

/-!
# An empirical density in one pool

Weighting a word of independent draws by the normalized multiplicity of a label
inserts one copy of that label at a random position. We prove the identity for
symmetric observations and compute the exact mixed moment.
-/

open Finset FourierInference.Column
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Tuple

variable {I J : Type*} [Fintype I] [Fintype J]

theorem avg_pairs (f : I × J → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, ← sum_mul, div_eq_mul_inv, mul_inv]
  ring

theorem avg_cons (s : ℕ) (f : (Fin (s+1) → I) → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (Fin.cons i j) := by
  let e := Fin.consEquiv (n := s) (fun _ => I)
  rw [← Fintype.expect_equiv e (fun x => f (e x)) f (fun _ => rfl), avg_pairs]
  rfl

theorem abs_avg_le (f : I → ℝ) :
    |𝔼 i, f i| ≤ 𝔼 i, |f i| := by
  rw [abs_le]
  constructor
  · have h := avg_mono (fun i => neg_le_abs (f i))
    rw [expect_neg_distrib] at h
    linarith
  · exact avg_mono fun i => le_abs_self _

variable [DecidableEq I]

def atom (a b : I) : ℝ := if a = b then Fintype.card I else 0

def density (a : I) (w : J → I) : ℝ := 𝔼 j, atom a (w j)

variable [Nonempty I]

theorem avg_atom (a : I) (f : I → ℝ) :
    (𝔼 b, atom a b * f b) = f a := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [Fintype.expect_eq_sum_div_card, atom, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  field_simp

theorem avg_atom_one (a : I) : (𝔼 b, atom a b) = 1 := by
  simpa only [mul_one] using avg_atom a (fun _ => 1)

omit [Nonempty I] in
theorem density_swap (a : I) (w : J → I) (e : J ≃ J) :
    density a (fun j => w (e j)) = density a w :=
  avg_comp e (fun j => atom a (w j))

theorem mark {s : ℕ} (a : I) (f : (Fin (s+1) → I) → ℝ)
    (hf : ∀ w (e : Equiv.Perm (Fin (s+1))), f (fun j => w (e j)) = f w) :
    (𝔼 w, density a w * f w) = 𝔼 w, f (Fin.cons a w) := by
  have H (j : Fin (s+1)) :
      (𝔼 w, atom a (w j) * f w) = 𝔼 w, f (Fin.cons a w) := by
    let e := Equiv.swap j 0
    let E := e.symm.arrowCongr (Equiv.refl I)
    rw [← avg_comp E (fun w => atom a (w j) * f w)]
    change (𝔼 w : Fin (s+1) → I, atom a (w (e j)) * f (fun i => w (e i))) = _
    have he : e j = 0 := Equiv.swap_apply_left _ _
    simp only [hf, he]
    rw [avg_cons]
    simp only [Fin.cons_zero, ← mul_expect, avg_atom]
  simp only [density, expect_mul]
  rw [expect_comm]
  simp only [H, Fintype.expect_const]

theorem density_mean (s : ℕ) (a : I) :
    (𝔼 w : Fin (s+1) → I, density a w) = 1 := by
  simpa only [mul_one, Fintype.expect_const] using
    (mark (s := s) a (fun _ => 1) (fun _ _ => rfl))

theorem density_moment (s : ℕ) (a b : I) :
    (𝔼 w : Fin (s+1) → I, density a w * density b w) =
      1 + (atom b a - 1) / (s+1 : ℝ) := by
  rw [mark a (density b) (density_swap b)]
  have he (j : Fin s) : (𝔼 w : Fin s → I, atom b (w j)) = 1 := by
    cases s with
    | zero => exact j.elim0
    | succ k =>
      let e := Equiv.swap j 0
      let E := e.symm.arrowCongr (Equiv.refl I)
      rw [← avg_comp E (fun w => atom b (w j))]
      change (𝔼 w : Fin (k+1) → I, atom b (w (e j))) = _
      rw [show e j = 0 from Equiv.swap_apply_left _ _, avg_cons]
      simp only [Fin.cons_zero, Fintype.expect_const, avg_atom_one]
  conv_lhs =>
    arg 2
    ext w
    unfold density
    rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]
    simp only [Fintype.card_fin, Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_one]
  rw [← expect_div, expect_add_distrib, Fintype.expect_const, expect_sum_comm]
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

end FourierInference.Tuple
