module

public import FourierInference.ColumnDecoder

/-!
# Writing a local span in a fixed number of slots

Assign the elements of the query set distinct slots. Move any nonzero
coefficient to the first slot and set the unused coefficients to zero.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G K I : Type*} [Field K] [AddCommGroup G] [Module K G] {v : I → G} {x : I}

structure Row (K : Type*) [Field K] [Module K G] (v : I → G) (x : I) (S : Finset I)
    (r : ℕ := 3) [NeZero r] where
  pos : Fin r → I
  coef : Fin r → K
  first : coef 0 ≠ 0
  occupies : ∀ i, coef i ≠ 0 → pos i ∈ S
  distinct : ∀ i j, coef i ≠ 0 → coef j ≠ 0 → pos i = pos j → i = j
  equation : v x = ∑ t, coef t • v (pos t)

theorem slots {r : ℕ} [NeZero r] {S : Finset I} (hx : v x ≠ 0) (hS : S.card ≤ r)
    (h : v x ∈ Submodule.span K (v '' (S : Set I))) : Nonempty (Row K v x S r) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun K).mp h
  have H : ∃ i, c i ≠ 0 := by
    by_contra hn
    apply hx
    rw [← hc]
    apply sum_eq_zero
    intro i _
    rw [show c i = 0 by exact by_contra fun e => hn ⟨i, e⟩, zero_smul]
  obtain ⟨i, hi⟩ := H
  have hn : Fintype.card S ≤ Fintype.card (Fin r) := by simpa using hS
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  let f (k : S) := Equiv.swap (e i) 0 (e k)
  have hf : Function.Injective f := (Equiv.swap _ _).injective.comp e.injective
  let p := Function.extend f (fun k : S => k.val) (fun _ => x)
  let a := Function.extend f c (fun _ => 0)
  have hp (k : S) : p (f k) = k := hf.extend_apply _ _ _
  have ha (k : S) : a (f k) = c k := hf.extend_apply _ _ _
  have zero (t : Fin r) (hz : ¬∃ k, f k = t) : a t = 0 := Function.extend_apply' _ _ _ hz
  have occ (t : Fin r) (ht : a t ≠ 0) : ∃ k, f k = t := by_contra fun hz => ht (zero t hz)
  refine ⟨⟨p, a, ?_, ?_, ?_, ?_⟩⟩
  · have h₀ : f i = 0 := Equiv.swap_apply_left _ _
    rwa [← h₀, ha]
  · intro j hj
    obtain ⟨k, rfl⟩ := occ j hj
    rw [hp]
    exact k.property
  · intro j k hj hk h'
    obtain ⟨u, rfl⟩ := occ j hj
    obtain ⟨w, rfl⟩ := occ k hk
    rw [hp, hp] at h'
    exact congrArg f (Subtype.ext h')
  · calc
      _ = ∑ t ∈ univ.image f, a t • v (p t) := by
        rw [sum_image hf.injOn]
        simp only [hp, ha, hc]
      _ = _ := by
        apply sum_subset (subset_univ _)
        intro t _ ht
        have h₀ : a t = 0 := zero t fun ⟨k, hk⟩ => ht (mem_image.mpr ⟨k, mem_univ _, hk⟩)
        rw [h₀, zero_smul]

end FourierInference.Column
