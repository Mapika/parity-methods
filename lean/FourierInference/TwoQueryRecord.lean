module

public import FourierInference.TwoQueryWalk
public import FourierInference.TwoQueryCut

/-!
# Encoding marked choices from the first move

During an initial string of zero bits actual answers may lie outside the
palette. Index the mark test by the first nonzero decision in the segment.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

def first (bit : ℕ → Bool) (a b : ℕ) :=
  (insert b ((Ico a b).filter fun t => bit t = true)).min' ⟨b,mem_insert_self _ _⟩

theorem first_spec (bit : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    a ≤ first bit a b ∧ first bit a b ≤ b ∧
    (first bit a b < b → bit (first bit a b) = true) ∧
    (∀ i, a ≤ i → i < first bit a b → bit i = false) := by
  let I := insert b ((Ico a b).filter fun t => bit t = true)
  have hn : I.Nonempty := ⟨b,mem_insert_self _ _⟩
  have he := mem_insert.mp (I.min'_mem hn)
  have hu : first bit a b ≤ b := I.min'_le b (mem_insert_self _ _)
  have hlo : a ≤ first bit a b := by
    rcases he with he|he
    · exact h.trans he.ge
    · exact (mem_Ico.mp (mem_filter.mp he).1).1
  refine ⟨hlo,hu,fun hlt => (mem_filter.mp (he.resolve_left hlt.ne)).2,?_⟩
  intro i hi hlt
  apply Bool.eq_false_iff.mpr
  intro ht
  exact hlt.not_ge (I.min'_le i (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hlt.trans_le hu⟩,ht⟩)))

def pack (S : Finset ℕ) (r : ℕ) (bit : ℕ → Bool) (i : Fin r) : Bool :=
  if h : i.val < S.card then bit ((S.orderIsoOfFin rfl) ⟨i.val,h⟩) else false

theorem unpack {S : Finset ℕ} {r : ℕ} {b c : ℕ → Bool}
    (hS : S.card ≤ r) (he : pack S r b = pack S r c) (t : ℕ) (ht : t ∈ S) :
    b t = c t := by
  obtain ⟨i,hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨t,ht⟩
  have hh := congrFun he ⟨i.val,i.isLt.trans_le hS⟩
  simpa only [pack, dite_eq_left i.isLt,Fin.eta,hi] using hh

abbrev Packet (I : Type*) (m r : ℕ) := Fin (m+1) × Fin (m+1) × I × (Fin r → Bool)

def stamp (m i : ℕ) : Fin (m+1) := ⟨min i m, by omega⟩

theorem unstamp {m i : ℕ} (h : i ≤ m) : (stamp m i).val = i := min_eq_left h

theorem packet_card {I : Type*} [Fintype I] (m r : ℕ) :
    Fintype.card (Packet I m r) = (m+1)*(m+1)*Fintype.card I*2^r := by
  simp only [Packet,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi_const,Fintype.card_bool]
  ring

def afterStep {V : Type*} (x : ℕ → V) (f : ℕ) (t : ℕ) := x (f+t)

namespace Schedule

variable {V A : Type*}

def shift (G : Schedule V A) (f : ℕ) : Schedule V A where
  move := afterStep G.move f
  labels := afterStep G.labels f
  seen := afterStep G.seen f

theorem consistent {G : Schedule V A} {n : ℕ}
    {x y : ℕ → V} {b c : ℕ → Bool}
    (hx : G.follows x b n) (hy : G.follows y c n) (h0 : x 0 = y 0)
    {t : ℕ} (ht : t ≤ n) (h : ∀ i < t, b i = c i) : x t = y t := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have prev := ih (by omega) (fun i hi => h i (by omega))
    have h1 := hx t (by omega)
    have h2 := hy t (by omega)
    rw [h t (by omega),prev] at h1
    split at h1
    · rename_i h
      rw [ite_eq_left h] at h2
      exact h1.1.trans h2.1.symm
    · rename_i h
      rw [ite_eq_right h] at h2
      exact h1.trans h2.symm

theorem later {G : Schedule V A} {n : ℕ} {x : ℕ → V} {b : ℕ → Bool}
    (hx : G.follows x b n) {f m : ℕ} (h : m ≤ n) :
    (G.shift f).follows (afterStep x f) (afterStep b f) (m-f) := by
  intro t ht
  simpa only [afterStep,shift,← Nat.add_assoc] using hx (f+t) (by omega)

end Schedule
end FourierInference.TwoQuery
