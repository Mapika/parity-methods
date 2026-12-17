module

public import FourierInference.TwoQueryDirected

/-!
# Colliding suffixes of a private-retrieval walk

The walks use decreasing colors. Position zero is the final query. The
partner selected using a fixed tape need not be invertible. Every two
suffixes colliding at an endpoint pay at least two in total.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {V : Type*}

namespace Geometry

variable (G : Geometry V)

def dist (t : ℕ) (u v : V) := G.h t u v + G.h t v u

def charge (t : ℕ) (u v : V) :=
  G.D (t+1) u - G.D t u + (G.D (t+1) v - G.D t v)

theorem charge_nn (t : ℕ) (u v : V) : 0 ≤ G.charge t u v :=
  add_nonneg (sub_nonneg.mpr (G.grows _ _)) (sub_nonneg.mpr (G.grows _ _))

theorem dist_symm (t : ℕ) (u v : V) : G.dist t u v = G.dist t v u := add_comm _ _

theorem dist_triangle (t : ℕ) (u v w : V) : G.dist t u w ≤ G.dist t u v + G.dist t v w := by
  unfold dist
  linarith [G.triangle t u v w,G.triangle t w v u]

theorem dist_after {t : ℕ} {u v : V} (he : G.edge t u v) :
    G.dist (t+1) u v ≤ G.charge t u v := by
  have ha := G.high he
  have hb := G.high (G.reverse _ _ _ he)
  unfold excess at ha hb
  unfold dist charge
  linarith [G.nn t u,G.nn t v]

theorem dist_before {t : ℕ} {u v : V} (he : G.edge t u v) :
    2 ≤ G.dist t u v + G.charge t u v := by
  unfold dist charge
  linarith [G.low he,G.low (G.reverse _ _ _ he)]

def bill (x : ℕ → V) (b : ℕ → Bool) (n : ℕ) :=
  ∑ t ∈ range n, if b t then G.charge t (x t) (x (t+1)) else 0

def fromTape (pick : ℕ → V → V) (x : ℕ → V) (b : ℕ → Bool) (n : ℕ) :=
  ∀ t < n, if b t then G.edge t (x t) (x (t+1)) ∧ x t = pick t (x (t+1))
    else x t = x (t+1)

theorem paid {pick : ℕ → V → V} {x : ℕ → V} {b : ℕ → Bool} {n : ℕ}
    (hx : G.fromTape pick x b n) : G.dist n (x 0) (x n) ≤ G.bill x b n := by
  induction n with
  | zero => simp [dist,G.zero,bill]
  | succ n ih =>
    have prev := ih (fun i hi => hx i (by omega))
    have step := hx n (by omega)
    have h : G.dist (n+1) (x 0) (x n) ≤ G.bill x b n :=
      (add_le_add (G.shrinks n _ _) (G.shrinks n _ _)).trans prev
    unfold bill at h ⊢
    rw [sum_range_succ]
    split at step
    · rename_i ht
      rw [ite_eq_left ht]
      exact (G.dist_triangle _ _ (x n) _).trans (add_le_add h (G.dist_after step.1))
    · rename_i ht
      rw [ite_eq_right ht,add_zero,← step]
      exact h

theorem different_last {pick : ℕ → V → V} {x y : ℕ → V} {b c : ℕ → Bool} {n : ℕ}
    (hx : G.fromTape pick x b n) (hy : G.fromTape pick y c n) (he : x 0 = y 0)
    (edge : G.edge n (x n) (y n)) :
    2 ≤ G.bill x b n + G.charge n (x n) (y n) + G.bill y c n := by
  have h := G.paid hx
  rw [he,G.dist_symm] at h
  linarith [G.dist_before edge, G.dist_triangle n (x n) (y 0) (y n),G.paid hy]

theorem bill_succ (x : ℕ → V) (b : ℕ → Bool) (n : ℕ) :
    G.bill x b (n+1) = G.bill x b n + if b n then G.charge n (x n) (x (n+1)) else 0 := by
  unfold bill
  rw [sum_range_succ]

theorem collision {pick : ℕ → V → V} {x y : ℕ → V} {b c : ℕ → Bool} {n : ℕ}
    (hx : G.fromTape pick x b n) (hy : G.fromTape pick y c n) (he : x 0 = y 0)
    (hs : x n = y n) (hd : ∃ t < n, b t ≠ c t) : 2 ≤ G.bill x b n + G.bill y c n := by
  induction n with
  | zero => simp at hd
  | succ n ih =>
    have px : G.fromTape pick x b n := fun i hi => hx i (by omega)
    have py : G.fromTape pick y c n := fun i hi => hy i (by omega)
    have prev : b n = c n → x n = y n → 2 ≤ G.bill x b n + G.bill y c n := by
      intro hq hz
      obtain ⟨i,hi,hn⟩ := hd
      exact ih px py hz ⟨i,by
        have hne : i ≠ n := fun h => hn (h.symm ▸ hq)
        omega,hn⟩
    have sx := hx n (by omega)
    have sy := hy n (by omega)
    rw [hs] at sx
    rw [bill_succ,bill_succ,hs]
    cases hb : b n <;> cases hc : c n <;> simp only [hb,hc,Bool.false_eq_true,ite_true,
      ite_false,add_zero] at sx sy ⊢
    · exact prev (hb.trans hc.symm) (sx.trans sy.symm)
    · rw [← sx] at sy ⊢
      linarith [G.different_last py px he.symm sy.1]
    · rw [← sy] at sx ⊢
      exact G.different_last px py he sx.1
    · linarith [prev (hb.trans hc.symm) (sx.2.trans sy.2.symm),
        G.charge_nn n (x n) (y (n+1)),G.charge_nn n (y n) (y (n+1))]

end Geometry

theorem collision_mean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (h : ∀ i j, i ≠ j → 2 ≤ f i + f j) (size : 1 < Fintype.card Ω) :
    (Fintype.card Ω : ℝ) ≤ ∑ i, f i := by
  classical
  let n : ℝ := Fintype.card Ω
  have pairs : ∀ i, ∑ j : Ω, (if i = j then 2 * f i else (2:ℝ)) ≤
      ∑ j, (f i + f j) := by
    intro i
    refine sum_le_sum ?_
    intro j _
    split
    · subst j; linarith
    · exact h i j ‹_›
  have eq (i) : ∑ j : Ω, (if i = j then 2 * f i else (2:ℝ)) =
      2 * n + 2 * f i - 2 := by
    have g (j : Ω) : (if i = j then 2 * f i else (2:ℝ)) =
        2 + if i = j then 2*f i-2 else 0 := by split <;> ring
    simp [g,sum_add_distrib,n]
    ring
  have ge := sum_le_sum (s := univ) (fun i _ => pairs i)
  simp only [eq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    ← mul_sum] at ge
  have gt : 0 < (Fintype.card Ω : ℝ)-1 := sub_pos.mpr (by exact_mod_cast size)
  unfold n at ge
  apply le_of_mul_le_mul_left _ gt
  linarith

end FourierInference.TwoQuery
