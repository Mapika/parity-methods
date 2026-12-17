module

public import FourierInference.ColumnRadius

/-!
# Word lengths and the covering bound

For an alphabet that generates an abelian group, minimize over finite
sequences of labels. Repetitions and arbitrary zero labels are permitted.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I : Type*} [AddCommGroup G] {v : I → G}

def Generates (v : I → G) : Prop := ∀ g, ∃ n : ℕ, ∃ u : Fin n → I, ∑ i, v (u i) = g

def length (v : I → G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ u : Fin n → I, ∑ i, v (u i) = g}

theorem length_le {n : ℕ} (u : Fin n → I) {g : G} (h : ∑ i, v (u i) = g) : length v g ≤ n :=
  Nat.sInf_le (s := {m : ℕ | ∃ z : Fin m → I, ∑ i, v (z i) = g}) ⟨u, h⟩

theorem length_zero (v : I → G) : length v 0 = 0 :=
  Nat.eq_zero_of_le_zero (length_le Fin.elim0 (Fin.sum_univ_zero _))

theorem length_one (v : I → G) (i : I) : length v (v i) ≤ 1 :=
  length_le (fun _ => i) (Fin.sum_univ_one _)

theorem shortest (gen : Generates v) (g : G) :
    ∃ u : Fin (length v g) → I, ∑ i, v (u i) = g :=
  Nat.sInf_mem (s := {m : ℕ | ∃ z : Fin m → I, ∑ i, v (z i) = g}) (gen g)

theorem length_add (gen : Generates v) (x y : G) :
    length v (x + y) ≤ length v x + length v y := by
  obtain ⟨u, hu⟩ := shortest gen x
  obtain ⟨w, hw⟩ := shortest gen y
  apply length_le (Fin.append u w)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hu, hw]

theorem length_neg (gen : Generates v) (R : Reflection v) (x : G) :
    length v (-x) = length v x := by
  have H (g : G) : length v (-g) ≤ length v g := by
    obtain ⟨u, hu⟩ := shortest gen g
    apply length_le (fun i => R.perm (u i))
    simp only [R.neg, sum_neg_distrib, hu]
  exact le_antisymm (H x) (by simpa using H (-x))

def wordCost (gen : Generates v) (R : Reflection v) (d : ℕ)
    (dbl : ∀ i, length v (v i + v i) + d ≤ 2) : Cost v d where
  w := length v
  zero := length_zero v
  neg := length_neg gen R
  triangle := length_add gen
  single := length_one v
  double := dbl

variable [DecidableEq G] [Fintype G] [Fintype I] [Nonempty I]
variable (gen : Generates v) (R : Reflection v) (A : ∀ x, Triples v x)
  {a : ℝ} (ha : 0 < a) (hA : ∀ i, a ≤ (A i).density)
  {b h : ℕ} (hb : 4 ≤ a * b) (hh : a * Fintype.card I ≤ (2 : ℝ) ^ h)
  {o : I} (ho : v o = 0)

include gen R ha hA hb hh ho

theorem word_bound {d : ℕ} (dbl : ∀ i, length v (v i + v i) + d ≤ 2) (g : G) :
    d * length v g ≤ 16 * (b * (32 + h)) := by
  obtain ⟨u, hu⟩ := shortest gen g
  let C := wordCost gen R d dbl
  have hC : C.w (∑ i, v (u i)) = Fintype.card (Fin (length v g)) := by
    rw [hu, Fintype.card_fin]; rfl
  simpa only [Fintype.card_fin] using short_expression C R A ha hA hb hh ho u hC

/-- All shifts have a short expression. Closure under doubling suffices. -/
theorem covering (dbl : ∀ i, ∃ j, v j = v i + v i) (g : G) :
    length v g ≤ 16 * (b * (32 + h)) := by
  have H (i : I) : length v (v i + v i) + 1 ≤ 2 := by
    obtain ⟨j, hj⟩ := dbl i
    rw [← hj]
    exact Nat.succ_le_succ (length_one v j)
  simpa only [one_mul] using word_bound gen R A ha hA hb hh ho H g

/-- In characteristic two the shorter bound holds. -/
theorem binary_covering (dbl : ∀ i, v i + v i = 0) (g : G) :
    length v g ≤ 8 * (b * (32 + h)) := by
  have H (i : I) : length v (v i + v i) + 2 ≤ 2 := by rw [dbl, length_zero]
  have B := word_bound gen R A ha hA hb hh ho H g
  omega

end FourierInference.Column
