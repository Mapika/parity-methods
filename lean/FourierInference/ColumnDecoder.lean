module

public import FourierInference.ColumnQuery

/-!
# Beating a random guess on every corrupted word

The distribution on deterministic strategies is arbitrary. Without a local
span, translating the message permutes the successful transcripts among all
possible target symbols, forcing average success exactly 1 / q.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

structure Decoder (I K : Type*) (r : ℕ := 3) where
  seeds : ℕ
  p : Fin seeds → ℝ
  nonneg : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  strategy : Fin seeds → Strategy I K r

variable {G K I : Type*} [Field K] [AddCommGroup G] [Module K G] [Fintype K] [DecidableEq K]

def hit (x y : K) : ℝ := if x = y then 1 else 0

def success {r : ℕ} (D : Decoder I K r) (y : I → K) (z : K) : ℝ :=
  moment D.p fun r => hit ((D.strategy r).answer y) z

def Corrects (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Module K G]
    (v : I → G) (a : ℕ) (r : ℕ := 3) : Prop :=
  ∀ x, ∃ D : Decoder I K r, ∀ (f : G →ₗ[K] K) (U : Finset I), U.card ≤ a →
    ∀ y : I → K, (∀ i, i ∉ U → y i = f (v i)) →
      1 / (Fintype.card K : ℝ) < success D y (f (v x))

theorem balanced {M : Type*} [Fintype M] [Nonempty M] (out wanted : M → K)
    (H : ∀ z : K, ∃ e : M ≃ M, ∀ f, out (e f) = out f ∧ wanted (e f) = wanted f + z) :
    (𝔼 f, hit (out f) (wanted f)) = 1 / (Fintype.card K : ℝ) := by
  have E (z : K) : (𝔼 f, hit (out f) (wanted f)) =
      𝔼 f, hit (out f) (wanted f + z) := by
    obtain ⟨e, he⟩ := H z
    rw [← avg_comp e (fun f => hit (out f) (wanted f))]
    exact avg_ext fun f => by rw [(he f).1, (he f).2]
  have F (f : M) : (𝔼 z, hit (out f) (wanted f + z)) = 1 / (Fintype.card K : ℝ) := by
    apply (avg_comp (Equiv.addLeft (wanted f)) (fun z => hit (out f) z)).trans
    simp [hit]
  calc
    _ = 𝔼 _z : K, 𝔼 f, hit (out f) (wanted f) := (Fintype.expect_const _).symm
    _ = 𝔼 z, 𝔼 f, hit (out f) (wanted f + z) := avg_ext E
    _ = _ := by rw [expect_comm]; simp only [F, Fintype.expect_const]

variable [DecidableEq I] {v : I → G} {x : I} {U : Finset I} {r : ℕ}

theorem random_guess [Fintype (G →ₗ[K] K)] (hn : ¬ Determines K v x U r) (D : Decoder I K r) :
    (𝔼 f : G →ₗ[K] K, success D (overwritten v U f) (f (v x))) = 1 / (Fintype.card K : ℝ) := by
  unfold success
  rw [← moment_avg D.p (fun f r => hit ((D.strategy r).answer (overwritten v U f)) (f (v x)))]
  have H (r : Fin D.seeds) :
      (𝔼 f : G →ₗ[K] K, hit ((D.strategy r).answer (overwritten v U f)) (f (v x))) =
        1 / (Fintype.card K : ℝ) :=
    balanced (fun f => (D.strategy r).answer (overwritten v U f))
      (fun f => f (v x)) (ambiguity v x U hn (D.strategy r))
  simp only [H, moment_const D.mass]

theorem local_span [Fintype G] {a : ℕ} (H : Corrects K v a r) (x : I)
    (U : Finset I) (hU : U.card ≤ a) : Determines K v x U r := by
  classical
  let _ : Fintype (G →ₗ[K] K) :=
    Fintype.ofInjective (fun f : G →ₗ[K] K => (f : G → K)) DFunLike.coe_injective
  obtain ⟨D, ok⟩ := H x
  by_contra hn
  have B (f : G →ₗ[K] K) :
      1 / (Fintype.card K : ℝ) < success D (overwritten v U f) (f (v x)) :=
    ok f U hU _ fun i hi => by simp [overwritten, hi]
  have H' := expect_lt_expect (s := univ) (fun f _ => (B f).le) ⟨0, mem_univ _, B 0⟩
  rw [Fintype.expect_const, random_guess hn D] at H'
  exact (lt_irrefl _ H')

end FourierInference.Column
