module

public import FourierInference.RepairLower
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Why three helpers must lie on one ray

Binary projections of linear and quadratic coordinates are codewords.
Testing on these projections gives the parity, vector sum and ray obstructions.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

open Finset

@[simp] theorem two_K : (2 : K) = 0 := by decide +kernel
@[simp] theorem three_K : (3 : K) = 1 := by decide +kernel
@[simp] theorem four_K : (4 : K) = 0 := by decide +kernel

def bit (i : Fin 3) : K →+ ZMod 2 :=
  AddMonoidHom.mk' (fun x : K => ((x.digit.val / 2^i.val : ℕ) : ZMod 2))
    (by revert i; decide +kernel)

theorem bits_inj (x : K) (h : ∀ i, bit i x = 0) : x = 0 := by
  revert x
  decide +kernel

/-- All binary projections of the same field-valued check. -/
theorem project {V : Type} [AddCommGroup V] [Module K V] (g : V → K)
    (hg : ∀ j x y z, Aligned x y z → g (j+x) + g (j+y) + g (j+z) = g j)
    (i : Fin 3) : LineCode (fun x => bit i (g x)) := by
  intro j x y z h
  simp only [← map_add, hg j x y z h]

variable {d : ℕ}

theorem coord (u : Fin d) (j : Space d) (i : Fin 3) :
    LineCode (fun x : Space d => bit i ((x+j) u)) := by
  apply project (fun x => (x+j) u) _ i
  rintro a x y z ⟨rfl,_⟩
  simp only [Pi.add_apply]
  ring_nf
  simp

theorem prod_coord (u v : Fin d) (j : Space d) (i : Fin 3) :
    LineCode (fun x : Space d => bit i ((x+j) u * (x+j) v)) := by
  apply project (fun x => (x+j) u * (x+j) v) _ i
  rintro a x y z ⟨rfl,c,rfl⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf
  simp

theorem centered_sum {S : Finset (Space d)} {j : Space d}
    (hs : Repairs {f | LineCode f} j S) (g : Space d → K) (h0 : g 0 = 0)
    (hg : ∀ i, LineCode (fun x => bit i (g (x+j)))) :
    ∑ x ∈ S, g x = 0 := by
  have hj (x : Space d) : j + x + j = x := by rw [add_comm j, add_assoc, self_add, add_zero]
  apply bits_inj
  intro i
  rw [map_sum]
  simpa only [hj, self_add, h0, map_zero] using
    hs.2 (fun x => bit i (g (x+j))) (hg i)

structure Profile (S : Finset (Space d)) : Prop where
  nz : 0 ∉ S
  odd : S.card % 2 = 1
  zero : ∑ x ∈ S, x = 0
  through : S.card = 3 → ∃ w : Space d, w ≠ 0 ∧ ∀ x ∈ S, ∃ a : K, a • w = x

theorem Repairs.profile {j : Space d} {S : Finset (Space d)}
    (hs : Repairs {f | LineCode f} j S) : Profile S := by
  have hz : ∑ x ∈ S, x = 0 := by
    funext u
    rw [sum_apply]
    exact centered_sum hs (fun x => x u) rfl (coord u j)
  refine ⟨hs.1,?_,hz,?_⟩
  · have hc : LineCode (fun _ : Space d => (1 : ZMod 2)) := by
      intro _ _ _ _ _
      rw [CharTwo.add_self_eq_zero, zero_add]
    have h := hs.2 (fun _ => 1) hc
    rw [sum_const, nsmul_one] at h
    simpa [ZMod.val_natCast, show ZMod.val (1 : ZMod 2) = 1 by decide] using congrArg ZMod.val h
  · intro ht
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ht
    have hx : x ≠ 0 := fun h => hs.1 (by simp [h])
    have : ∃ u, x u ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨u,hu⟩ := this
    simp [hxy,hxz,hyz,← add_assoc] at hz
    have he : z = x + y := (eq_neg_of_add_eq_zero_right hz).trans (neg_self _)
    subst z
    have hal : (y u / x u) • x = y := by
      funext v
      have hh := centered_sum hs (fun s => s u * s v) (by simp) (prod_coord u v j)
      simp [hxy,hxz,hyz] at hh
      have hh' : x u * y v + y u * x v = 0 := by
        calc
          _ = x u * x v + (y u * y v + (x u+y u)*(x v+y v)) := by
            ring_nf
            simp
          _ = 0 := hh
      have hq := (eq_neg_of_add_eq_zero_right hh').trans (neg_self _)
      change y u / x u * x v = y v
      rw [div_mul_eq_mul_div, hq, mul_div_cancel_left₀ _ hu]
    refine ⟨x,hx,fun a ha => ?_⟩
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨1,one_smul _ _⟩
    · exact ⟨_,hal⟩
    · exact ⟨1+y u/x u,by rw [add_smul, one_smul, hal]⟩

end FourierInference.Repair
