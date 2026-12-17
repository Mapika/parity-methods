module

public import FourierInference.TwoQueryInfo

/-!
# Exact pairs and directed conditional entropies

Index the edge of color t by the history of t already exposed targets.
For h(t,u,v) use the conditional entropy of the answer at v given the
answer at u and those targets. Deficit and distance hypotheses are explicit.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {V : Type*}

structure Geometry (V : Type*) where
  edge : ℕ → V → V → Prop
  reverse : ∀ t u v, edge t u v → edge t v u
  D : ℕ → V → ℝ
  nn : ∀ i v, 0 ≤ D i v
  le : ∀ i v, D i v ≤ 1
  grows : ∀ i v, D i v ≤ D (i+1) v
  h : ℕ → V → V → ℝ
  zero : ∀ t v, h t v v = 0
  nonneg : ∀ t v w, 0 ≤ h t v w
  triangle : ∀ t u v w, h t u w ≤ h t u v + h t v w
  shrinks : ∀ t v w, h (t+1) v w ≤ h t v w
  top : ∀ t v w, h t v w ≤ 1 - D t w
  exact_pair : ∀ t v w, edge t v w → h t v w - h (t+1) v w =
    1 - (D (t+1) v - D t v)

namespace Geometry

variable (G : Geometry V)

def excess (t : ℕ) (v w : V) := G.D (t+1) v - (G.D t v + G.D t w)

theorem low {t : ℕ} {u v : V} (he : G.edge t u v) :
    1 - (G.D (t+1) u - G.D t u) ≤ G.h t u v := by
  linarith [G.exact_pair _ _ _ he, G.nonneg (t+1) u v]

theorem high {t : ℕ} {u v : V} (he : G.edge t u v) :
    G.h (t+1) u v ≤ G.excess t u v := by
  unfold excess
  linarith [G.exact_pair _ _ _ he, G.top t u v]

theorem pair_growth {t : ℕ} {u v : V} (he : G.edge t u v) :
    G.D t u + G.D t v ≤ G.D (t+1) u :=
  sub_nonneg.mp ((G.nonneg (t+1) u v).trans (G.high he))

def spent (x : ℕ → V) (b : ℕ → Bool) (t : ℕ) :=
  ∑ i ∈ range t, if b i then G.excess i (x i) (x (i+1)) else 0

def valid (x : ℕ → V) (b : ℕ → Bool) (n : ℕ) :=
  ∀ t < n, if b t then G.edge t (x t) (x (t+1)) ∧
    G.spent x b t + G.D (t+1) (x (t+1)) < 1 else x (t+1) = x t

theorem reach {x : ℕ → V} {b : ℕ → Bool} {n : ℕ} (hx : G.valid x b n) :
    G.h n (x 0) (x n) ≤ G.spent x b n ∧ G.h n (x n) (x 0) ≤ G.D n (x n) := by
  induction n with
  | zero => simp [spent,G.zero,G.nn]
  | succ t ih =>
    obtain ⟨forward,back⟩ := ih (fun i hi => hx i (by omega))
    have step := hx t (by omega)
    have h1 := G.shrinks t (x 0) (x t)
    have h2 := G.shrinks t (x t) (x 0)
    unfold spent at forward ⊢
    rw [sum_range_succ]
    split at step
    · rename_i h
      rw [ite_eq_left h]
      have hv := G.high (G.reverse _ _ _ step.1)
      constructor
      · exact (G.triangle (t+1) (x 0) (x t) _).trans
          (add_le_add (h1.trans forward) (G.high step.1))
      · apply (G.triangle (t+1) _ (x t) _).trans
        unfold excess at hv
        linarith [G.nn t (x (t+1))]
    · rename_i h
      rw [ite_eq_right h,add_zero,step]
      exact ⟨h1.trans forward,h2.trans (back.trans (G.grows _ _))⟩

/-- At the last differing decision the permitted move would require
    strictly more remaining budget than the first path possesses. -/
theorem cannot_meet {x y : ℕ → V} {b c : ℕ → Bool} {n : ℕ}
    (hx : G.valid x b n) (hy : G.valid y c n) (hz : x 0 = y 0)
    (edge : G.edge n (x n) (y n)) : 1 ≤ G.spent x b n + G.D (n+1) (y n) := by
  have h := (G.reach hx).1
  rw [hz] at h
  linarith [G.low (G.reverse _ _ _ edge),G.triangle n (y n) (y 0) (x n),(G.reach hy).2]

theorem directed_unique
    (matching : ∀ t v w z, G.edge t v z → G.edge t w z → v = w)
    {x y : ℕ → V} {b c : ℕ → Bool} {n : ℕ}
    (hx : G.valid x b n) (hy : G.valid y c n) (hz : x 0 = y 0) (he : x n = y n) :
    ∀ t < n, b t = c t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have oldx : G.valid x b n := fun i hi => hx i (by omega)
    have oldy : G.valid y c n := fun i hi => hy i (by omega)
    have step := hx n (by omega)
    have other := hy n (by omega)
    rw [he] at step
    have same : x n = y n ∧ b n = c n := by
      split at step <;> split at other
      · exact ⟨matching n _ _ _ step.1 other.1, by simp_all⟩
      · rw [other] at step
        exact False.elim (step.2.not_ge (G.cannot_meet oldx oldy hz step.1))
      · rw [step] at other
        exact False.elim (other.2.not_ge (G.cannot_meet oldy oldx hz.symm other.1))
      · exact ⟨step.symm.trans other,by simp_all⟩
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h|rfl
    · exact ih oldx oldy same.1 t h
    · exact same.2

end Geometry
end FourierInference.TwoQuery
