module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Linarith

/-!
# Checking the small disjoint-repair templates

Coordinates are three-bit digits in the field with α³ = α + 1.
The tests in this file are executable by kernel reduction. A bit mask is
used for speed, and the theorem below converts it to actual list nodup.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair
/-- Multiplication by α in each of four packed three-bit digits. -/
def alpha (x : ℕ) :=
  ((x &&& 0x6db) <<< 1) ^^^ (((x &&& 0x924) >>> 2) * 3)

/-- Apply a three-bit scalar to the four coordinates at once. -/
def scale (c x : ℕ) :=
  (c % 2) * x ^^^ (c / 2 % 2) * alpha x ^^^ (c / 4 % 2) * alpha (alpha x)

def transform (a b c d x : ℕ) :=
  scale (x % 8) a ^^^ scale (x / 8 % 8) b ^^^
    scale (x / 64 % 8) c ^^^ scale (x / 512 % 8) d

def ray (x y : ℕ) : Bool :=
  x != 0 && y != 0 && x != y &&
  (scale 2 x == y || scale 3 x == y || scale 4 x == y ||
   scale 5 x == y || scale 6 x == y || scale 7 x == y)

/-- One plane containing zero, or one such plane summed with a second
plane through the pivot a. The three points of the second plane other
than a must be on the same affine line with a and sum to a. -/
def admissible : List ℕ → Bool
  | [x,y,z] => ray x y && (x ^^^ y == z)
  | [x,y,b,c,d] =>
    let a := x ^^^ y
    ray x y && ray (b ^^^ a) (c ^^^ a) && (b ^^^ c ^^^ d == a)
  | _ => false

def fresh : ℕ → List ℕ → Bool
  | _, [] => true
  | mask, x :: xs =>
    (mask &&& 2 ^ x == 0) && fresh (mask ||| 2 ^ x) xs

theorem fresh_sound {xs : List ℕ} {mask : ℕ} (h : fresh mask xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, mask.testBit x = false := by
  induction xs generalizing mask with
  | nil => simp
  | cons x xs ih =>
    simp only [fresh, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hn,hc⟩ := ih h.2
    have hm : mask.testBit x = false := by
      have hh := congrArg (fun n : ℕ => n.testBit x) h.1
      simpa [Nat.testBit_and, Nat.testBit_two_pow] using hh
    refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
    · intro he
      simpa [Nat.testBit_or, Nat.testBit_two_pow] using hc _ he
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hs
      · exact hm
      · have hb := hc y hs
        rw [Nat.testBit_or] at hb
        exact (Bool.or_eq_false_iff.mp hb).1

def check (d t p : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.length == t + p &&
  (rows.filter (fun row => row.length == 3)).length == t &&
  rows.all admissible &&
  rows.flatten.all (fun x => 0 < x && x < 8 ^ d) &&
  fresh 0 rows.flatten

def Valid (d t p : ℕ) (rows : List (List ℕ)) : Prop :=
  rows.length = t + p ∧ (rows.filter (fun row => row.length == 3)).length = t ∧
  (∀ row ∈ rows, admissible row = true) ∧
  (∀ x ∈ rows.flatten, 0 < x ∧ x < 8 ^ d) ∧ rows.flatten.Nodup

theorem check_sound {d t p : ℕ} {rows : List (List ℕ)}
    (h : check d t p rows = true) : Valid d t p rows := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlen,ht⟩,ha⟩,hr⟩,hf⟩ := h
  exact ⟨hlen,ht,ha,hr,(fresh_sound hf).1⟩
end FourierInference.Repair
