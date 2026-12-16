module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Changing the check matrix on the same variables

The original code has one private coordinate per equation. Write any alternative
binary check as a pair of finite sets (shared coordinates, private coordinates).
Equality of kernels is a statement about all assignments, with no hypothesis of
row independence. The proof uses injectivity on the private coordinates and
double-counts incidences in two different ways.
-/

open Finset

@[expose] public section

namespace FourierInference.Checks

variable {E H I : Type*}

/-- Original equations y_e = ∑_{h ∈ D e} x_h. The new rows are indexed by B,
with shared supports P and private supports T. Addition is over the binary field. -/
def Represents (D : E → Finset H) (B : Finset I) (P : I → Finset H)
    (T : I → Finset E) : Prop :=
  ∀ x : H → ZMod 2, ∀ y : E → ZMod 2,
    (∀ e, y e = ∑ h ∈ D e, x h) ↔
    (∀ i ∈ B, (∑ e ∈ T i, y e) = ∑ h ∈ P i, x h)

/-- Every nonempty set of fewer than g original rows has at least four
shared coordinates occurring exactly once. -/
def FourUnique [DecidableEq H] (D : E → Finset H) (g : ℕ) : Prop :=
  ∀ S : Finset E, S.Nonempty → S.card < g →
    ∃ U : Finset H, 4 ≤ U.card ∧ ∀ h ∈ U, (S.filter fun e => h ∈ D e).card = 1

variable {D : E → Finset H} {B : Finset I} {P : I → Finset H} {T : I → Finset E}

/-- The syndrome restricted to private coordinates must be injective. -/
theorem Represents.many_rows [Fintype E] (h : Represents D B P T) :
    Fintype.card E ≤ (B.filter fun i => (T i).Nonempty).card := by
  classical
  let R := B.filter fun i => (T i).Nonempty
  let syn (y : E → ZMod 2) (i : R) := ∑ e ∈ T i, y e
  have hinj : Function.Injective syn := by
    intro x y he
    have hz : ∀ i ∈ B, (∑ e ∈ T i, (x - y) e) = ∑ _ ∈ P i, (0 : ZMod 2) := by
      intro i hi
      rcases (T i).eq_empty_or_nonempty with ht | ht
      · simp [ht]
      have hxy : ∑ e ∈ T i, x e = ∑ e ∈ T i, y e :=
        congrFun he ⟨i, mem_filter.mpr ⟨hi, ht⟩⟩
      simp only [Pi.sub_apply, sum_sub_distrib, hxy, sub_self, sum_const_zero]
    funext e
    have := (h (fun _ => 0) (x - y)).mpr hz e
    simpa [sub_eq_zero] using this
  have hc := Fintype.card_le_of_injective syn hinj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, ZMod.card] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- Plug in a single nonzero shared bit. A unique occurrence forces that
coordinate to occur in the corresponding alternative row. -/
theorem Represents.forced [DecidableEq H] (h : Represents D B P T) {i : I} (hi : i ∈ B)
    {a : H} (ha : ((T i).filter fun e => a ∈ D e).card = 1) : a ∈ P i := by
  let x (b : H) : ZMod 2 := if a = b then 1 else 0
  have he := (h x (fun e => ∑ b ∈ D e, x b)).mp (fun _ => rfl) i hi
  by_contra hn
  simp only [x, sum_ite_eq, sum_boole, ha, Nat.cast_one, hn, ↓reduceIte] at he
  exact one_ne_zero he

theorem Represents.shared_size [DecidableEq H] (h : Represents D B P T)
    {g : ℕ} (hg : FourUnique D g) {i : I} (hi : i ∈ B) (ht : (T i).Nonempty)
    (hs : (T i).card < g) : 4 ≤ (P i).card := by
  obtain ⟨U, hu, hU⟩ := hg (T i) ht hs
  exact hu.trans (card_le_card fun a ha => h.forced hi (hU a ha))

/-- The sum of row sizes is bounded by the column degree times the number of bits. -/
theorem incidence_bound [Fintype H] [DecidableEq H] {c : ℕ}
    (hc : ∀ h, (B.filter fun i => h ∈ P i).card ≤ c) :
    ∑ i ∈ B, (P i).card ≤ Fintype.card H * c := by
  have he (i : I) : (P i).card = ∑ h, if h ∈ P i then 1 else (0 : ℕ) := by
    rw [sum_boole]
    simp
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : H, c := by
      apply sum_le_sum
      intro h _
      simpa only [sum_boole, Nat.cast_id] using hc h
    _ = _ := by simp

variable [DecidableEq H] [DecidableEq E] [Fintype H] [Fintype E] {c g r : ℕ}

/-- A degree obstruction valid at *every* width. A row with few private bits
pays for them with shared bits, even when other rows are very wide. -/
theorem Represents.degree_bound (h : Represents D B P T) (hg : FourUnique D g)
    (hc : ∀ a, (B.filter fun i => a ∈ P i).card ≤ c)
    (hc' : ∀ e, (B.filter fun i => e ∈ T i).card ≤ c) :
    4 * g * Fintype.card E ≤ (4 * Fintype.card E + (g - 1) * Fintype.card H) * c := by
  let R := B.filter fun i => (T i).Nonempty
  have ha (i : I) (hi : i ∈ R) :
      4 * g ≤ 4 * (T i).card + (g - 1) * (P i).card := by
    obtain ⟨hb, ht⟩ := mem_filter.mp hi
    by_cases hs : (T i).card < g
    · have hp := h.shared_size hg hb ht hs
      have := ht.card_pos
      have hh := Nat.mul_le_mul_left (g - 1) hp
      omega
    · omega
  have hr : R ⊆ B := filter_subset _ _
  calc
    _ ≤ 4 * g * R.card := Nat.mul_le_mul_left _ h.many_rows
    _ = ∑ _ ∈ R, 4 * g := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ R, (4 * (T i).card + (g - 1) * (P i).card) := sum_le_sum ha
    _ ≤ ∑ i ∈ B, (4 * (T i).card + (g - 1) * (P i).card) :=
      sum_le_sum_of_subset_of_nonneg hr fun _ _ _ => Nat.zero_le _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_mul, mul_assoc, mul_assoc (g - 1)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (incidence_bound hc'))
        (Nat.mul_le_mul_left _ (incidence_bound hc))

omit [DecidableEq E] in
/-- Below the girth parameter all nonzero rows require at least four shared bits. -/
theorem Represents.narrow [Nonempty E] (h : Represents D B P T) (hg : FourUnique D g)
    (hw : ∀ i ∈ B, (T i).card + (P i).card ≤ r) (hr : r < g)
    (hc : ∀ a, (B.filter fun i => a ∈ P i).card ≤ c) :
    5 ≤ r ∧ 4 * Fintype.card E ≤ Fintype.card H * c := by
  let R := B.filter fun i => (T i).Nonempty
  have hs (i : I) (hi : i ∈ R) : 4 ≤ (P i).card := by
    obtain ⟨hb, ht⟩ := mem_filter.mp hi
    exact h.shared_size hg hb ht (by have := hw i hb; omega)
  constructor
  · obtain ⟨i, hi⟩ : R.Nonempty :=
      card_pos.mp (Fintype.card_pos.trans_le h.many_rows)
    have hsize := hs i hi
    obtain ⟨hb, ht⟩ := mem_filter.mp hi
    have := hw i hb
    have := ht.card_pos
    omega
  · calc
      _ ≤ 4 * R.card := Nat.mul_le_mul_left _ h.many_rows
      _ = ∑ _ ∈ R, 4 := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ R, (P i).card := sum_le_sum hs
      _ ≤ ∑ i ∈ B, (P i).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ ≤ _ := incidence_bound hc

/-- On the dimensions of family C, every presentation has r² c ≥ 180. -/
theorem Represents.affine_bound (h : Represents D B P T) (hg : FourUnique D 6)
    (hn : Fintype.card E = 4913) (hh : Fintype.card H = 1734)
    (hw : ∀ i ∈ B, (T i).card + (P i).card ≤ r)
    (hc : ∀ a, (B.filter fun i => a ∈ P i).card ≤ c)
    (hc' : ∀ e, (B.filter fun i => e ∈ T i).card ≤ c) :
    180 ≤ r ^ 2 * c := by
  have : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  by_cases hr : r < 6
  · obtain ⟨h₁, h₂⟩ := h.narrow hg hw hr hc
    rw [hn, hh] at h₂
    exact le_trans (by decide : 180 ≤ 5 ^ 2 * 12)
      (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) (by omega))
  · have hb := h.degree_bound hg hc hc'
    rw [hn, hh] at hb
    exact le_trans (by decide : 180 ≤ 6 ^ 2 * 5)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 6 ≤ r) _) (by omega))

end FourierInference.Checks
