module

public import FourierInference.TwoQueryEntropy

/-!
# Greedy segments give a prefix code

The record of one segment determines its stop time. A local reconstruction
lemma for cheap strict prefixes therefore suffices, even if the final step
has arbitrary cost.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {Ω Γ : Type*}

structure Segments (Ω Γ : Type*) where
  m : ℕ
  S : ℝ
  pos : 0 < S
  bit : Ω → ℕ → Bool
  separate : ∀ x y, (∀ t < m, bit x t = bit y t) → x = y
  cost : Ω → ℕ → ℝ
  mono : ∀ x, Monotone (cost x)
  record : Ω → ℕ → ℕ → Γ
  stop : Γ → ℕ
  field : ∀ x a b, a < b → b ≤ m → stop (record x a b) = b
  local_read : ∀ x y a b, a < b → b ≤ m →
    (∀ i < a, bit x i = bit y i) →
    (∀ t, a ≤ t → t < b → 4 * (cost x t - cost x a) < S) →
    (∀ t, a ≤ t → t < b → 4 * (cost y t - cost y a) < S) →
    record x a b = record y a b → ∀ i < b, bit x i = bit y i

namespace Segments

variable (G : Segments Ω Γ)

inductive Good (x : Ω) : ℕ → List Γ → Prop where
  | done : Good x G.m []
  | next {a b : ℕ} {l : List Γ} (ha : a < b) (hb : b ≤ G.m)
      (hs : ∀ t, a ≤ t → t < b → 4 * (G.cost x t - G.cost x a) < G.S)
      (tail : Good x b l) : Good x a (G.record x a b :: l)

theorem readable {x y : Ω} {a : ℕ} {l r : List Γ}
    (hl : G.Good x a l) (hr : G.Good y a r)
    (hp : l <+: r) (same : ∀ i < a, G.bit x i = G.bit y i) : x = y := by
  induction hl generalizing r with
  | done => exact G.separate x y same
  | @next a b l ha hb hs _ ih =>
    cases hr with
    | done => simp at hp
    | @next _ d r ha' hd hs' tail =>
      obtain ⟨eq,hp2⟩ := List.cons_prefix_cons.mp hp
      have bd := congrArg G.stop eq
      rw [G.field x a b ha hb, G.field y a d ha' hd] at bd
      subst d
      exact ih tail hp2 (G.local_read x y a b ha hb same hs hs' eq)

theorem cut (x : Ω) {a : ℕ} (ha : a < G.m) :
    ∃ b, a < b ∧ b ≤ G.m ∧
    (∀ t, a ≤ t → t < b → 4 * (G.cost x t - G.cost x a) < G.S) ∧
    (b < G.m → G.S ≤ 4 * (G.cost x b - G.cost x a)) := by
  let I := (Ioc a G.m).filter fun b => b = G.m ∨ G.S ≤ 4 * (G.cost x b - G.cost x a)
  have hn : I.Nonempty := ⟨G.m,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,le_rfl⟩,Or.inl rfl⟩⟩
  let b := I.min' hn
  obtain ⟨hb,hend⟩ := mem_filter.mp (I.min'_mem hn)
  obtain ⟨hab,hbm⟩ := mem_Ioc.mp hb
  refine ⟨b,hab,hbm,?_,fun h => hend.resolve_left h.ne⟩
  intro t hat htb
  rcases hat.eq_or_lt with he|hlt
  · subst t
    simpa using G.pos
  exact lt_of_not_ge fun h => (not_le_of_gt htb) (I.min'_le t (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hlt,htb.le.trans hbm⟩,Or.inr h⟩))

theorem build (x : Ω) (a : ℕ) (ha : a ≤ G.m) :
    ∃ l, G.Good x a l ∧
      (l.length : ℝ)*G.S ≤ G.S + 4*(G.cost x G.m - G.cost x a) := by
  rcases ha.eq_or_lt with eq|lt
  · subst a
    exact ⟨[],Good.done,by simpa using G.pos.le⟩
  obtain ⟨b,hab,hbm,small,high⟩ := G.cut x lt
  by_cases h : b = G.m
  · subst b
    refine ⟨[G.record x a G.m], Good.next hab hbm small Good.done, ?_⟩
    simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
    linarith [G.mono x lt.le]
  obtain ⟨l,hl,len⟩ := build x b hbm
  refine ⟨_, Good.next hab hbm small hl, ?_⟩
  rw [List.length_cons,Nat.cast_add,Nat.cast_one]
  linarith [high (lt_of_le_of_ne hbm h)]
termination_by G.m - a

theorem entropy [Fintype Ω] [Fintype Γ] [Nonempty Γ] (p : Law Ω)
    {J : ℝ} (hJ : Real.log (Fintype.card Γ) / Real.log 2 ≤ J) :
    p.bits ≤ J * (1 + 4 * p.mean (fun x => G.cost x G.m - G.cost x 0) / G.S) := by
  choose code hg hl using fun x => G.build x 0 (Nat.zero_le _)
  refine p.charge code (fun x y h => G.readable (hg x) (hg y) h (by simp))
    _ G.pos hJ ?_
  intro x
  rw [add_div' _ _ _ G.pos.ne', one_mul]
  exact (le_div_iff₀ G.pos).mpr (hl x)

end Segments
end FourierInference.TwoQuery
