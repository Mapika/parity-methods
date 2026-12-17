module

public import FourierInference.TwoQueryRecord

/-!
# The walk description for a fixed hidden input

Only the identifier of an actual endpoint is charged to the record. The
number of possible hypothetical symbols at an address does not appear
in the cost of each segment.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

variable {Ω V A I : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]

/-- Data after fixing the hidden input and initial address. The kernel
    starting at ordinal f is indexed from zero. -/
structure Walks (Ω V A I : Type*) [Fintype V] where
  m : ℕ
  z : V
  addr : V → I
  G : Schedule V A
  P : ℕ → Kernel V
  S : ℝ
  pos : 0 < S
  K : ℝ
  nn : 0 ≤ K
  bit : Ω → ℕ → Bool
  path : Ω → ℕ → V
  cost : Ω → ℕ → ℝ
  mono : ∀ x, Monotone (cost x)
  separate : ∀ x y, (∀ t < m, bit x t = bit y t) → x = y
  init : ∀ x, path x 0 = z
  run : ∀ x, G.follows (path x) (bit x) m
  actual : ∀ x y t, t ≤ m → addr (path x t) = addr (path y t) → path x t = path y t
  cheap : ∀ x f t, f + t < m → 4 * (cost x (f+t) - cost x f) < S →
    1 < K * (P f).prob (afterStep (path x) f) t

namespace Walks

variable (W : Walks Ω V A I)

def times (f b : ℕ) (v : V) :=
  (W.G.shift f).marked ((W.P f).pool v W.K) (b - f)

def regular (r : ℕ) := ∀ x f, f < W.m → W.bit x f = true →
  (W.times f W.m (W.path x f)).card ≤ r

theorem times_le {r : ℕ} (h : W.regular r) (x : Ω) {f b : ℕ} (hb : b ≤ W.m)
    (hf : f < b → W.bit x f = true) : (W.times f b (W.path x f)).card ≤ r := by
  by_cases hlt : f < b
  · refine (card_le_card ?_).trans (h x f (by omega) (hf hlt))
    exact filter_subset_filter _ (range_mono (Nat.sub_le_sub_right hb f))
  · simp [times,Schedule.marked,Nat.sub_eq_zero_of_le (not_lt.mp hlt)]

def message (r : ℕ) (x : Ω) (a b : ℕ) : Packet I W.m r :=
  let f := first (W.bit x) a b
  (stamp W.m b, stamp W.m f, W.addr (W.path x b),
    pack (W.times f b (W.path x f)) r (afterStep (W.bit x) f))

theorem reconstruct {r : ℕ} (h : W.regular r) (x y : Ω) (a b : ℕ)
    (ha : a < b) (hb : b ≤ W.m) (old : ∀ i < a, W.bit x i = W.bit y i)
    (hx : ∀ t, a ≤ t → t < b → 4 * (W.cost x t - W.cost x a) < W.S)
    (hy : ∀ t, a ≤ t → t < b → 4 * (W.cost y t - W.cost y a) < W.S)
    (he : W.message r x a b = W.message r y a b) : ∀ i < b, W.bit x i = W.bit y i := by
  obtain ⟨hl,hu,hbit,hzero⟩ := first_spec (W.bit x) ha.le
  obtain ⟨_,hu',_,hzero'⟩ := first_spec (W.bit y) ha.le
  simp only [message,Prod.mk.injEq] at he
  obtain ⟨_,hfirst,hend,hm⟩ := he
  have heq := congrArg Fin.val hfirst
  rw [unstamp (hu.trans hb),unstamp (hu'.trans hb)] at heq
  rw [← heq] at hzero' hm
  let f := first (W.bit x) a b
  have before : ∀ i < f, W.bit x i = W.bit y i := by
    intro i hi
    rcases lt_or_ge i a with hlt | hge
    · exact old i hlt
    · exact (hzero i hge hi).trans (hzero' i hge hi).symm
  have start : W.path x f = W.path y f :=
    Schedule.consistent (W.run x) (W.run y) ((W.init x).trans (W.init y).symm)
      (hu.trans hb) before
  have stop := W.actual x y b hb hend
  have bound := W.times_le h x hb hbit
  have eq := W.G.shift f |>.short_recover (n := b-f)
    (x := afterStep (W.path x) f) (y := afterStep (W.path y) f)
    (b := afterStep (W.bit x) f) (c := afterStep (W.bit y) f)
    (W.P f) W.nn (Schedule.later (W.run x) hb) (Schedule.later (W.run y) hb)
    (by simpa [afterStep] using start)
    (by simpa [afterStep,Nat.add_sub_of_le (show f ≤ b from hu)] using stop)
    (fun t ht => W.cheap x f t (by omega) (by
      linarith [hx (f+t) (by omega) (by omega), W.mono x (show a ≤ f from hl)]))
    (fun t ht => W.cheap y f t (by omega) (by
      linarith [hy (f+t) (by omega) (by omega), W.mono y (show a ≤ f from hl)]))
    (by
      change pack (W.times f b (W.path x f)) r (afterStep (W.bit x) f) =
        pack (W.times f b (W.path y f)) r (afterStep (W.bit y) f) at hm
      rw [← start] at hm
      exact unpack bound hm)
  intro i hi
  rcases lt_or_ge i f with hlt|hge
  · exact before i hlt
  · simpa only [afterStep,Nat.add_sub_of_le hge] using eq (i-f) (by omega)

def blocks {r : ℕ} (h : W.regular r) : Segments Ω (Packet I W.m r) where
  m := W.m
  S := W.S
  pos := W.pos
  bit := W.bit
  separate := W.separate
  cost := W.cost
  mono := W.mono
  record := W.message r
  stop u := u.1.val
  field _ _ _ _ hb := unstamp hb
  local_read := W.reconstruct h

theorem description [Fintype Ω] [Fintype I] [Nonempty I] {r : ℕ} (h : W.regular r)
    (p : Law Ω) {J : ℝ}
    (hJ : Real.log (((W.m+1)*(W.m+1)*Fintype.card I*2^r : ℕ) : ℝ) / Real.log 2 ≤ J) :
    p.bits ≤ J * (1 + 4 * p.mean (fun x => W.cost x W.m - W.cost x 0) / W.S) := by
  exact (W.blocks h).entropy p (by rw [packet_card]; exact hJ)

end Walks
end FourierInference.TwoQuery
