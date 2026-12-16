module

public import FourierInference.RepairLocal
public import FourierInference.MatchLP

/-!
# Exact fractional availability

Testing each repair against the binary plane code forces at least three
helpers. One third on each cyclic triple attains the capacity bound.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

open Finset Hypergraph

variable {d : ℕ}

def FractionalValues (j : Space d) : Set ℝ :=
  {z | ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
       (S : I → Finset (Space d)) (x : I → ℝ),
       (∀ i, Repairs (planeCode d) j (S i)) ∧ fractional S univ x ∧ ∑ i, x i = z}

theorem fractional_upper (j : Space d) {z : ℝ} (h : z ∈ FractionalValues j) :
    z ≤ ((8^d - 1 : ℕ) : ℝ) / 3 := by
  obtain ⟨I,hI,eI,S,x,hs,hx,rfl⟩ := h
  have hz : load S x 0 = 0 := by
    simp [load,fun i => (hs i).1]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3), mul_comm, mul_sum]
  calc
    _ ≤ ∑ i, ((S i).card : ℝ) * x i := by
      apply sum_le_sum
      intro i _
      have ht := (hs i).profile.row_bound
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ (S i).card by omega)) (hx.1 i)
    _ = ∑ v ∈ outside (Space d), load S x v := by
      rw [← incidence, outside, sum_erase_eq_sub (mem_univ _), hz, sub_zero]
    _ ≤ ∑ _v ∈ outside (Space d), (1:ℝ) := sum_le_sum fun v _ => hx.2.2 v
    _ = _ := by simp

/-- At most three choices of start point can lead to any fixed helper. -/
theorem trio_degree (v : Space d) :
    (univ.filter fun x : ↥(outside (Space d)) => v ∈ trio x.val).card ≤ 3 := by
  let T := univ.filter fun x : ↥(outside (Space d)) => v ∈ trio x.val
  let R : Finset (Space d) := {v,(lit 2)⁻¹ • v,(lit 3)⁻¹ • v}
  have hs : T.image Subtype.val ⊆ R := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hc := (mem_filter.mp hy).2
    simp only [trio, mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl
    · exact mem_insert_self _ _
    · simp [R, inv_smul_smul₀ (show lit 2 ≠ 0 by decide +kernel)]
    · simp [R, inv_smul_smul₀ (show lit 3 ≠ 0 by decide +kernel)]
  have he := card_le_card hs
  rw [card_image_of_injective _ Subtype.val_injective] at he
  exact he.trans (by
    unfold R
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) _))

theorem exact_fractional (d : ℕ) (j : Space d) :
    IsGreatest (FractionalValues j) (((8^d - 1 : ℕ) : ℝ) / 3) := by
  refine ⟨?_,fun _ h => fractional_upper j h⟩
  refine ⟨↥(outside (Space d)),inferInstance,inferInstance,fun x => trio x.val,
    fun _ => 1/3,fun x => (trio_valid j ((mem_outside _).mp x.property)).1,
    ⟨fun _ => by norm_num, by simp, ?_⟩,?_⟩
  · intro v
    rw [load, ← sum_filter, sum_const, nsmul_eq_mul]
    have h := (Nat.cast_le (α := ℝ)).mpr (trio_degree v)
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  · rw [sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
      card_outside,card_space]
    ring

end FourierInference.Repair
