module

public import FourierInference.ColumnExtract

/-!
# Three-query linear correction over finite fields

The explicit finite bound starts with a distribution over adaptive strategies
that beat a random guess on every admissible received word. The conclusion gives
one sparse coefficient vector per syndrome and the bound on the number of syndromes.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G K I : Type*} [Field K] [AddCommGroup G] [Module K G]
  [Fintype I] [DecidableEq K] {v : I → G} {a : ℕ}

theorem sparse {g : G} {t : ℕ} (h : Expression K v g t) :
    ∃ c : I → K, (∑ i, c i • v i) = g ∧ #{i | c i ≠ 0} ≤ t := by
  classical
  obtain ⟨n, hn, u, f, hf⟩ := h
  let c (i : I) := ∑ j, if u j = i then f j else 0
  refine ⟨c, ?_, ?_⟩
  · simp only [c, sum_smul, ite_smul, zero_smul]
    rw [sum_comm]
    simpa using hf
  · have H : univ.filter (fun i => c i ≠ 0) ⊆ univ.image u := by
      intro i hi
      by_contra hn
      apply (mem_filter.mp hi).2
      apply sum_eq_zero
      exact fun j hj => ite_eq_right fun e => hn (mem_image.mpr ⟨j, hj, e⟩)
    exact (card_le_card H).trans (card_image_le.trans (by simpa using hn))

/-- The ceiling of 4N / a times sixteen and the number of blocks. -/
def budget (N a : ℕ) := 16 * (((4 * N + a - 1) / a) * (32 + Nat.clog 2 (a + 2)))

theorem rounded (N : ℕ) (ha : 0 < a) : 4 * N ≤ a * ((4 * N + a - 1) / a) := by
  have H := Nat.div_add_mod (4 * N + a - 1) a
  have L := Nat.mod_lt (4 * N + a - 1) ha
  omega

variable [Fintype K] [Fintype G]

theorem fewer_than_all [Nontrivial G] (hs : Spans K v) (H : Corrects K v a) :
    a < Fintype.card I := by
  classical
  by_contra! h
  have zero (i : I) : v i = 0 := by
    obtain ⟨S, _, hd, hm⟩ := local_span H i univ (by simpa)
    have hS : S = ∅ := eq_empty_of_forall_notMem fun y hy => disjoint_left.mp hd hy (mem_univ y)
    simpa [hS] using hm
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨c, hc⟩ := hs g
  exact hg (by simpa [zero] using hc.symm)

theorem three_query (hs : Spans K v) (H : Corrects K v a) (ha : 0 < a)
    (hn : a < Fintype.card I) :
    (∀ g, ∃ c : I → K, (∑ i, c i • v i) = g ∧ #{i | c i ≠ 0} ≤ budget (alphabet I K) a) ∧
    Fintype.card G ≤
      (alphabet I K + budget (alphabet I K) a - 1).choose (budget (alphabet I K) a) := by
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let m := (a + 2) / 3
  have Hm : 3 * m ≤ a + 2 := Nat.mul_div_le _ _
  have B (i : I) (hi : v i ≠ 0) : Nonempty (Repairs K v i m) :=
    (Classical.choice (extract H i m Hm)).repairs hi
  have hm : 2 * m ≤ Fintype.card I := by unfold m; omega
  have h₃ : a ≤ 3 * m := by unfold m; omega
  have hh : a ≤ 2 ^ Nat.clog 2 (a + 2) :=
    le_trans (by omega) (Nat.le_pow_clog (by decide : 1 < 2) (a + 2))
  obtain ⟨hc, hv⟩ := finite_field hs B hm hn.le ha h₃ (rounded _ ha) hh
  exact ⟨fun g => sparse (hc g), hv⟩

theorem dimension {k : ℕ} {w : I → Fin k → K} (hs : Spans K w) (H : Corrects K w a)
    (ha : 0 < a) (hn : a < Fintype.card I) :
    Fintype.card K ^ k ≤
      (alphabet I K + budget (alphabet I K) a - 1).choose (budget (alphabet I K) a) := by
  have h := (three_query hs H ha hn).2
  rwa [Fintype.card_fun, Fintype.card_fin] at h

end FourierInference.Column
