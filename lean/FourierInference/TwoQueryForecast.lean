module

public import FourierInference.TwoQueryAverage

/-!
# End-to-end entropy estimate for an observed walk

The input law includes the starting address. Representatives of histories
need preserve only the earlier observations, the current graphs and the
pools of possible endpoints. They need not preserve realized matchings.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.TwoQuery

open Real

variable {X V A I ι : Type*} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  [DecidableEq A]
  {Ω : X → Type*}

namespace Walks

variable (W : ∀ x, Walks (Ω x) V A I)

/-- A finite list of candidate starts. In the application ι consists of
    an observation ordinal, an address and a symbol rank in its palette. -/
structure Starts (ι : Type*) where
  ordinal : ι → ℕ
  symbol : ι → X → V
  covers : ∀ x b f, f < (W x).m → (W x).bit b f = true →
    ∃ i, ordinal i = f ∧ symbol i x = (W x).path b f

namespace Starts

variable {W} (C : Starts W ι)

def pool (i : ι) (t : ℕ) (x : X) :=
  ((W x).P (C.ordinal i)).pool (C.symbol i x) (W x).K (t - C.ordinal i)

def experiment (key : ℕ → X → X) (i : ι) : Trial X X A where
  key := key
  seen t x := (W x).G.seen t
  guess t h := if C.ordinal i ≤ t ∧ t < (W h).m then
    candidates (C.pool i t h) ((W h).G.labels t) else ∅

/-- At time t, key t x represents the history strictly before the t-th
    label. Nonexistent observations can use separate, fully refined keys. -/
structure Predictable (p : Law X) (key : ℕ → X → X) (s : ℝ) : Prop where
  memory : ∀ j t, j < t → ∀ x y, key t y = key t x →
    key j y = key j x ∧ (W y).G.seen j = (W x).G.seen j
  present : ∀ x t, t < (W x).m → t < (W (key t x)).m
  labels : ∀ x t, t < (W x).m → (W (key t x)).G.labels t = (W x).G.labels t
  earlier : ∀ i x t, C.ordinal i ≤ t → t < (W x).m → C.pool i t (key t x) = C.pool i t x
  fresh : ∀ t h, t < (W h).m → ∀ a,
    p.mass (univ.filter fun x => key t x = h ∧ (W x).G.seen t = a) ≤
    s * p.mass (univ.filter fun x => key t x = h)

variable {key : ℕ → X → X} {p : Law X} {s : ℝ}

theorem adapted (pred : C.Predictable p key s) {K : ℝ} {F : ℕ}
    (hk : ∀ x, (W x).K ≤ K)
    (few : ∀ x t v w, ((W x).G.labels t v w).card ≤ F) (i : ι) :
    (C.experiment key i).Adapted p s (K^2 * F) where
  memory := by
    intro j t hj x y hh h
    obtain ⟨hk,he⟩ := pred.memory j t hj x y hh
    simp only [experiment,hk,he]
    exact h
  few := by
    intro t h
    simp only [experiment]
    split
    · exact (candidate_count _ _ _ (W h).nn (few h t)).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (W h).nn (hk h) 2) (by positivity))
    · simp only [card_empty,Nat.cast_zero]; positivity
  rare := by
    intro t h a ha
    simp only [experiment] at ha
    split at ha
    · rename_i h
      exact pred.fresh t _ h.2 a
    · simp at ha

theorem coverage (pred : C.Predictable p key s) {m : ℕ} (hm : ∀ x, (W x).m ≤ m)
    (x : X) (b : Ω x) (f : ℕ) (hf : f < (W x).m) (hb : (W x).bit b f = true) :
    ∃ i, ((W x).times f (W x).m ((W x).path b f)).card ≤
      ((C.experiment key i).marks x m).card := by
  obtain ⟨i,hi,hv⟩ := C.covers x b f hf hb
  refine ⟨i,card_le_card_of_injOn (fun j => f+j) ?_ ?_⟩
  · intro j hj
    obtain ⟨ht,hmark⟩ := mem_filter.mp hj
    have hj' := mem_range.mp ht
    have ht' : f+j < (W x).m := by omega
    have ho : C.ordinal i ≤ f+j := by omega
    refine mem_filter.mpr ⟨mem_range.mpr (ht'.trans_le (hm x)),?_⟩
    simp only [experiment]
    rw [ite_eq_left (And.intro ho (pred.present x (f+j) ht')),
      pred.labels x (f+j) ht', pred.earlier i x (f+j) ho ht']
    simp only [pool, hi, hv, Nat.add_sub_cancel_left]
    exact hmark
  · exact fun _ _ _ _ h => Nat.add_left_cancel h

variable [Fintype I] [Nonempty I] [Fintype ι] [∀ x, Fintype (Ω x)]

/-- The expected entropy of the conditional walk distributions. The
    exceptional-input term uses only the number of observable steps.
    Substitute K = 2^(S/4) and s = 2^(-S) for the marked-time bound. -/
theorem entropy (pred : C.Predictable p key s) (q : ∀ x, Law (Ω x))
    {K S J : ℝ} {F r m : ℕ} (hS : 0 < S) (hJ : 0 ≤ J) (hs : 0 ≤ s)
    (hk : ∀ x, (W x).K ≤ K) (few : ∀ x t v w, ((W x).G.labels t v w).card ≤ F)
    (threshold : ∀ x, (W x).S = S) (hm : ∀ x, (W x).m ≤ m)
    (width : ∀ x, log ((((W x).m+1)*((W x).m+1)*Fintype.card I*2^r : ℕ) : ℝ) / log 2 ≤ J) :
    p.mean (fun x => (q x).bits) ≤ J * (1 + 4 * p.mean (totalCost W q) / S) +
      m * min 1 (Fintype.card ι * (m*(K^2*F)*s)^r) :=
  marks_bound W p q hS hJ threshold hm width (C.experiment key)
    (C.adapted pred hk few) (C.coverage pred hm) hs (by positivity)

end Starts

end Walks
end FourierInference.TwoQuery
