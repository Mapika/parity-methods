module

public import FourierInference.TwoQueryPool

/-!
# Decoding from the endpoint and marked steps

A realized matching can be chosen using the entire input. Only the pools
of possible short prefixes and the label sets enter the mark test.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {V A : Type*} [DecidableEq A]

structure Schedule (V A : Type*) where
  move : ℕ → V ≃ V
  labels : ℕ → V → V → Finset A
  seen : ℕ → A

namespace Schedule

variable (G : Schedule V A)

/-- A move must be an actual edge. The test only needs injectivity of each
    forward move, hence it also applies to permutations beyond matchings. -/
def follows (x : ℕ → V) (b : ℕ → Bool) (n : ℕ) :=
  ∀ t < n, if b t then
    x (t+1) = G.move t (x t) ∧ G.seen t ∈ G.labels t (x t) (x (t+1))
  else x (t+1) = x t

def marked (S : ℕ → Finset V) (n : ℕ) :=
  (range n).filter fun t => G.seen t ∈ candidates (S t) (G.labels t)

theorem one_step {S : Finset V} {t : ℕ} {u v w : V} {b c : Bool}
    (hu : u ∈ S) (hv : v ∈ S)
    (hx : if b then w = G.move t u ∧ G.seen t ∈ G.labels t u w else w = u)
    (hy : if c then w = G.move t v ∧ G.seen t ∈ G.labels t v w else w = v)
    (h : G.seen t ∈ candidates S (G.labels t) → b = c) : u = v ∧ b = c := by
  cases b <;> cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hx hy
  · exact ⟨hx.symm.trans hy, rfl⟩
  · subst w
    cases h (mem_candidates hv hu hy.2)
  · subst w
    cases h (mem_candidates hu hv hx.2)
  · exact ⟨(G.move t).injective (hx.1.symm.trans hy.1), rfl⟩

theorem recover {n : ℕ} {x y : ℕ → V} {b c : ℕ → Bool} {S : ℕ → Finset V}
    (hx : G.follows x b n) (hy : G.follows y c n)
    (px : ∀ t < n, x t ∈ S t) (py : ∀ t < n, y t ∈ S t) (he : x n = y n)
    (hm : ∀ t ∈ G.marked S n, b t = c t) : ∀ t < n, b t = c t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := G.one_step (t := n) (w := x (n+1)) (b := b n) (c := c n)
      (px n (by omega)) (py n (by omega)) (hx n (by omega))
      (by rw [he]; exact hy n (by omega))
      (fun h => hm n (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
    intro t ht
    by_cases h : t = n
    · subst t
      exact step.2
    exact ih (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega))
      (fun j hj => px j (by omega)) (fun j hj => py j (by omega)) step.1
      (fun j hj => hm j (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp hj).1)),
          (mem_filter.mp hj).2⟩)) t (by omega)

variable [Fintype V] [DecidableEq V]

/-- Every strict prefix must be cheap. A last step crossing the threshold
    is allowed. -/
theorem short_recover {n : ℕ} {x y : ℕ → V} {b c : ℕ → Bool} {K : ℝ} (P : Kernel V)
    (hK : 0 ≤ K) (hx : G.follows x b n) (hy : G.follows y c n)
    (start : x 0 = y 0) (finish : x n = y n)
    (px : ∀ t < n, 1 < K * P.prob x t) (py : ∀ t < n, 1 < K * P.prob y t)
    (hm : ∀ t ∈ G.marked (P.pool (x 0) K) n, b t = c t) : ∀ t < n, b t = c t := by
  apply G.recover hx hy _ _ finish hm
  · exact fun t ht => P.short_mem hK (px t ht)
  · intro t ht
    rw [start]
    exact P.short_mem hK (py t ht)

end Schedule
end FourierInference.TwoQuery
