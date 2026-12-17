module

public import FourierInference.TwoQueryWeights

/-!
# Four default patterns for an adaptive decision tree

A version of the decoder is fixed for each pair of overwrite bits. The
second bit is selected using the first answer on the corrupted execution.
Private dummy addresses are tagged by the number of the tree and the read.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

structure Tree (I A Z : Type*) where
  root : I
  next : A → I
  output : A → A → Z

namespace Tree

variable {I A Z R : Type*}

def second (T : Tree I A Z) (x : I → A) := T.next (x T.root)

def run (T : Tree I A Z) (x : I → A) := T.output (x T.root) (x (T.second x))

def withDummy (x : I → A) (d : A) : I ⊕ (R × Bool) → A :=
  Sum.elim x (fun _ => d)

variable [DecidableEq I]

def changed (x : I → A) (d : A) (B : Finset I) (i : I) := if i ∈ B then d else x i

def pattern (T : Tree I A Z) (x : I → A) (d : A) (B : Finset I) : Bool × Bool :=
  (decide (T.root ∈ B),decide (T.second (changed x d B) ∈ B))

def masked (T : Tree I A Z) (r : R) (d : A) (p : Bool × Bool) :
    Tree (I ⊕ (R × Bool)) A Z where
  root := if p.1 then .inr (r,false) else .inl T.root
  next u :=
    let w := T.next (if p.1 then d else u)
    if p.2 ∨ (p.1 = false ∧ w = T.root) then .inr (r,true) else .inl w
  output u v :=
    let a := if p.1 then d else u
    T.output a (if p.2 then d else if p.1 = false ∧ T.next a = T.root then a else v)

theorem distinct (T : Tree I A Z) (r : R) (d : A) (p : Bool × Bool) (a : A) :
    (T.masked r d p).root ≠ (T.masked r d p).next a := by
  rcases p with ⟨b,c⟩
  cases b <;> cases c <;> simp [masked]
  split <;> simp_all [eq_comm]

theorem simulation (T : Tree I A Z) (r : R) (x : I → A) (d : A) (B : Finset I) :
    (T.masked r d (T.pattern x d B)).run (withDummy x d) = T.run (changed x d B) := by
  by_cases h : T.root ∈ B
  · by_cases hw : T.next d ∈ B <;> simp [run,second,masked,pattern,changed,withDummy,h,hw]
  · by_cases hw : T.next (x T.root) ∈ B
    · simp [run,second,masked,pattern,changed,withDummy,h,hw]
    · by_cases he : T.next (x T.root) = T.root <;>
        simp [run,second,masked,pattern,changed,withDummy,h,hw,he]

/-- Every exposed original address is outside B. The alternative address is
    one of this particular version's private dummies. -/
def fresh (r : R) (B : Finset I) : I ⊕ (R × Bool) → Prop :=
  Sum.elim (fun i => i ∉ B) (fun u => u.1 = r)

theorem avoids (T : Tree I A Z) (r : R) (x : I → A) (d : A) (B : Finset I) :
    let M := T.masked r d (T.pattern x d B)
    fresh r B M.root ∧ fresh r B (M.second (withDummy x d)) := by
  by_cases h : T.root ∈ B
  · by_cases hw : T.next d ∈ B <;> simp [fresh,second,masked,pattern,changed,withDummy,h,hw]
  · by_cases hw : T.next (x T.root) ∈ B
    · simp [fresh,second,masked,pattern,changed,withDummy,h,hw]
    · by_cases he : T.next (x T.root) = T.root <;>
        simp [fresh,second,masked,pattern,changed,withDummy,h,hw,he]

variable [Fintype I] [DecidableEq A]

/-- Degree summed over all labels in the decision graph, including degrees
    at unused reply values. -/
def degree (T : Tree I A Z) (D : I → Finset A) (v : I) (a : A) : ℕ :=
  (if v = T.root ∧ a ∈ D v then (D (T.next a)).card else 0) +
  (if a ∈ D v then ((D T.root).filter (fun u => T.next u = v)).card else 0)

theorem degree_bound (T : Tree I A Z) (D : I → Finset A) (a : I → A)
    {m : ℕ} (size : ∀ i, (D i).card ≤ m) :
    ∑ v, T.degree D v (a v) ≤ 2*m := by
  have eq : ∑ v, ((D T.root).filter fun u => T.next u = v).card = (D T.root).card := by
    simpa using sum_fiberwise (D T.root) T.next (fun _ => 1 : A → ℕ)
  unfold degree
  rw [sum_add_distrib,two_mul]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ v : I, if v = T.root then m else 0 := by
        refine sum_le_sum fun v _ => ?_
        by_cases h : v = T.root
        · rw [ite_eq_left h]; split <;> simp [size]
        · simp [h]
      _ = m := by simp
  · refine le_trans (sum_le_sum (g := fun v => ((D T.root).filter
        fun u => T.next u = v).card) fun v _ => ?_) (eq.le.trans (size T.root))
    split <;> simp

end Tree
end FourierInference.TwoQuery
