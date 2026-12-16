module

public import FourierInference.Cube

/-!
# Integer parity expansions and signed circuit gaps

An auxiliary Boolean flag cancels every violation of a relation.
All Fourier exponents are integers. Summing the flags gives a common
positive factor times the gap between the two kinds of valid input.
-/

open Real

@[expose] public section

noncomputable section
namespace FourierInference.Transition

open Finset
variable {ι J X : Type*}

def character (x : ι → Bool) (S : Finset ι) : ℤ :=
  ∏ i ∈ S, if x i then (-1 : ℤ) else 1

def linearBit (x : ι → Bool) (S : Finset ι) : ℤ := if character x S = -1 then 1 else 0

lemma linearBit_eq (x : ι → Bool) (S : Finset ι) :
    2 * linearBit x S = 1 - character x S := by
  have hs : character x S * character x S = 1 := by
    unfold character
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    cases x i <;> simp
  rcases mul_self_eq_one_iff.mp hs with h | h <;> simp [linearBit, h]

variable [Fintype ι]

theorem orthogonal (x y : ι → Bool) :
    ∑ S ∈ (univ : Finset ι).powerset, character x S * character y S =
      if x = y then 2 ^ Fintype.card ι else (0 : ℤ) := by
  simp only [character, ← prod_mul_distrib, ← prod_one_add]
  by_cases h : x = y
  · subst y
    have hh (i : ι) : 1 + (if x i then (-1 : ℤ) else 1) *
        (if x i then (-1 : ℤ) else 1) = 2 := by cases x i <;> norm_num
    simp only [hh, prod_const, card_univ, ↓reduceIte]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all

variable [DecidableEq ι]

def exponent (f : (ι → Bool) → ℤ) (S : Finset ι) : ℤ :=
  - ∑ x, f x * character x S

theorem walsh (f : (ι → Bool) → ℤ) (x : ι → Bool) :
    ∑ S ∈ (univ : Finset ι).powerset, exponent f S * character x S =
      -(f x * 2 ^ Fintype.card ι) := by
  simp only [exponent, neg_mul, sum_neg_distrib, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal]
  simp

/-- Twice the signed exponent. For f(d,u) = d F(u), multiplying
by -2^(3-k) gives the desired exponent -8 d F(u) for arity k ≤ 3. -/
theorem parity_expansion (f : (ι → Bool) → ℤ) (h : f (fun _ => false) = 0)
    (x : ι → Bool) :
    2 * ∑ S ∈ (univ : Finset ι).powerset, exponent f S * linearBit x S =
       f x * 2 ^ Fintype.card ι := by
  have he := walsh f (fun _ => false)
  have hc : ∀ S : Finset ι, character (fun _ => false) S = 1 := by simp [character]
  simp only [h, hc, mul_one, zero_mul, neg_zero] at he
  rw [mul_sum]
  simp_rw [mul_left_comm (2 : ℤ) (exponent f _), linearBit_eq, mul_sub, mul_one]
  rw [sum_sub_distrib, he, walsh, zero_sub, neg_neg]

def gate (accept flag : Bool) : ℝ :=
  if flag then -(2 : ℝ) ^ (if accept then (-8:ℤ) else 0) else 1

theorem gate_sum (accept : Bool) :
    (∑ d, gate accept d) = if accept then 255/256 else (0 : ℝ) := by
  cases accept <;> norm_num [Fintype.sum_bool, gate]

variable [Fintype J] [DecidableEq J] [Fintype X]

theorem sum_flags (F : J → Bool) :
    (∑ d : J → Bool, ∏ j, gate (F j) (d j)) =
      if ∀ j, F j = true then (255/256 : ℝ)^Fintype.card J else 0 := by
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun j => gate (F j))]
  simp_rw [gate_sum]
  rw [Fintype.prod_ite_zero, prod_const, card_univ]

/-- Every accepting path contributes with its prescribed sign.
The formula also covers an empty list of constraints. -/
theorem signed_circuit (F : X → J → Bool) (w : X → ℝ) :
    (∑ x, ∑ d : J → Bool, w x * ∏ j, gate (F x j) (d j)) =
      (255/256 : ℝ)^Fintype.card J * ∑ x, if ∀ j, F x j = true then w x else 0 := by
  simp_rw [← mul_sum, sum_flags]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  split <;> simp [mul_comm]

omit [Fintype J] in
lemma loss_prod (s : Finset J) (e : J → ℝ) (ε : ℝ)
    (he : ∀ j, 0 ≤ e j ∧ e j ≤ 1) (hl : ∀ j, 1 - e j ≤ ε) :
    0 ≤ ∏ j ∈ s, e j ∧ ∏ j ∈ s, e j ≤ 1 ∧
       1 - ∏ j ∈ s, e j ≤ s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    obtain ⟨hn, hu, hb⟩ := ih
    obtain ⟨h₁,h₂⟩ := he j
    refine ⟨mul_nonneg h₁ hn, (mul_le_of_le_one_left hn h₂).trans hu, ?_⟩
    nlinarith [hl j]

/-- Every term may have either sign. Cancellation in the intended
answer is allowed and the error here is absolute. -/
theorem sum_error (w : X → ℝ) (e : X → J → ℝ) {ε B : ℝ}
    (hw : ∀ x, |w x| ≤ B)
    (he : ∀ x j, 0 ≤ e x j ∧ e x j ≤ 1)
    (hl : ∀ x j, 1 - e x j ≤ ε) :
    |(∑ x, w x * ∏ j, e x j) - ∑ x, w x| ≤
      Fintype.card X * (B * (Fintype.card J * ε)) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x _
  obtain ⟨_,hu,hb⟩ := loss_prod univ (e x) ε (he x) (hl x)
  rw [card_univ] at hb
  rw [← mul_sub_one, abs_mul, abs_of_nonpos (sub_nonpos.mpr hu), neg_sub]
  exact mul_le_mul (hw x) hb (sub_nonneg.mpr hu) ((abs_nonneg _).trans (hw x))

/-- The gap never vanishes, and the sign determines strict majority. -/
theorem preserves_sign (N H : ℕ) {y : ℝ}
    (h : |y - (2 * ((N : ℝ) - H) - 1)| ≤ 1/64) :
    y ≠ 0 ∧ (0 < y ↔ H < N) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  by_cases hn : H < N
  · have hh : (H : ℝ) + 1 ≤ N := by exact_mod_cast hn
    exact ⟨by linarith, iff_of_true (by linarith) hn⟩
  · have hh : (N : ℝ) ≤ H := by exact_mod_cast le_of_not_gt hn
    exact ⟨by linarith, iff_of_false (by linarith) hn⟩

/-- An approximate magnitude at an upper bound H≥N detects equality,
or determines a safe reduction of H by over one third of the excess. -/
theorem shrink_distance {g y : ℝ} (hg : 1 ≤ g)
    (hy : 3/4 * (2*g+1) ≤ y) (hu : y ≤ 4/3 * (2*g+1)) :
    2 < y ∧ g/3 < (3*y/4 - 1)/2 ∧ (3*y/4 - 1)/2 ≤ g := by
  constructor
  · linarith
  constructor <;> linarith

/-- Three homogeneous checks exchange two adjacent wires, and all
three new values are determined by the two inputs. -/
theorem interchange (a b c d e : Bool) :
    ((a ^^ b ^^ c) = false ∧ (a ^^ c ^^ d) = false ∧ (c ^^ d ^^ e) = false) ↔
      c = (a ^^ b) ∧ d = b ∧ e = a := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- All signed paths and all auxiliary flags can be perturbed together.
The size hypothesis is on the total absolute error before dividing by the
common factor, so its verification needs no lower bound on the final sum. -/
theorem compiler_gap {L : Type*} [Fintype L] [DecidableEq L]
    (F : X → J → Bool) (w : X → ℝ)
    (e : (X × (J → Bool)) → L → ℝ) (N H : ℕ) {ε : ℝ}
    (hw : ∀ x, |w x| ≤ 1)
    (he : ∀ x j, 0 ≤ e x j ∧ e x j ≤ 1)
    (hl : ∀ x j, 1 - e x j ≤ ε)
    (hs : (Fintype.card (X × (J → Bool)) : ℝ) * (1 * (Fintype.card L * ε)) ≤
      (255/256 : ℝ)^Fintype.card J * (1/64))
    (hgap : (∑ x, if ∀ j, F x j = true then w x else 0) = 2 * ((N : ℝ) - H) - 1) :
    let y := ∑ x : X × (J → Bool), (w x.1 * ∏ j, gate (F x.1 j) (x.2 j)) * ∏ i, e x i
    y ≠ 0 ∧ (0 < y ↔ H < N) := by
  let f (x : X × (J → Bool)) := w x.1 * ∏ j, gate (F x.1 j) (x.2 j)
  let a := (255/256 : ℝ)^Fintype.card J
  have ha : 0 < a := by unfold a; positivity
  have hf (x : X × (J → Bool)) : |f x| ≤ 1 := by
    rw [show f x = _ from rfl, abs_mul, Finset.abs_prod]
    refine (mul_le_of_le_one_left (by positivity) (hw _)).trans ?_
    let v := fun j => |gate (F x.1 j) (x.2 j)|
    have hu (j : J) : 0 ≤ v j ∧ v j ≤ 1 := by
      unfold v
      cases F x.1 j <;> cases x.2 j <;> norm_num [gate]
    exact (loss_prod univ v 1 hu (fun j => by linarith [(hu j).1])).2.1
  have hid : (∑ x, f x) = a * (2 * ((N : ℝ) - H) - 1) := by
    rw [Fintype.sum_prod_type, ← hgap]
    exact signed_circuit F w
  have h := (sum_error f e hf he hl).trans hs
  rw [hid] at h
  let y := ∑ x, f x * ∏ j, e x j
  have hd : |y/a - (2 * ((N : ℝ) - H) - 1)| ≤ 1/64 := by
    rw [div_sub' ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha, mul_comm (1/64 : ℝ)]
    exact h
  obtain ⟨hn, hp⟩ := preserves_sign N H hd
  exact ⟨fun hz => hn (by change y = 0 at hz; rw [hz,zero_div]),
    (div_pos_iff_of_pos_right ha).symm.trans hp⟩

end FourierInference.Transition
