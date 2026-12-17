module

public import FourierInference.ColumnCycles

/-!
# Labels for a finite-field generator matrix

Add as many dummy positions as original ones. At each position include one
label for every nonzero scalar. The zero scalar can be encoded at a dummy.
-/

open Finset
open scoped BigOperators

@[expose] public section

noncomputable section
namespace FourierInference.Column

variable {G I : Type*} (K : Type*) [Field K] [AddCommGroup G] [Module K G]

abbrev Labels (I : Type*) (K : Type*) [Field K] := (I ⊕ I) × Kˣ

def copies (v : I → G) (p : Labels I K) : G :=
  (p.2 : K) • Sum.elim v (fun _ => 0) p.1

def dummy (i : I) : Labels I K := (Sum.inr i, 1)

theorem dummy_zero (v : I → G) (i : I) : copies K v (dummy K i) = 0 := by
  simp [copies, dummy]

def reflection (v : I → G) : Reflection (copies K v) where
  perm := (Equiv.refl _).prodCongr (Equiv.neg Kˣ)
  neg i := by
    change ((-i.2 : Kˣ) : K) • Sum.elim v (fun _ => 0) i.1 = -((i.2 : K) • Sum.elim v (fun _ => 0) i.1)
    rw [Units.val_neg, neg_smul]

variable {K} {v : I → G}

def put [DecidableEq K] (i j : I) (a : K) : Labels I K :=
  if h : a = 0 then dummy K j else (Sum.inl i, Units.mk0 a h)

theorem put_value [DecidableEq K] (v : I → G) (i j : I) (a : K) :
    copies K v (put i j a) = a • v i := by
  by_cases h : a = 0
  · simp [put, h, dummy_zero]
  · simp [put, h, copies]

theorem closed_double (K : Type*) [Field K] [Module K G] (v : I → G)
    (x : Labels I K) : ∃ y, copies K v y = copies K v x + copies K v x := by
  classical
  rcases x with ⟨i | i, a⟩
  · refine ⟨put i i ((a : K) + a), ?_⟩
    rw [put_value, add_smul]
    rfl
  · exact ⟨dummy K i, by simp [dummy, copies]⟩

def Spans (K : Type*) [Field K] [Module K G] [Fintype I] (v : I → G) : Prop :=
  ∀ g, ∃ a : I → K, ∑ i, a i • v i = g

theorem copies_generate [Fintype I] (hs : Spans K v) : Generates (copies K v) := by
  classical
  intro g
  obtain ⟨a, ha⟩ := hs g
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => put (e i) (e i) (a (e i)), ?_⟩
  simp only [put_value]
  exact (Equiv.sum_comp e (fun i => a i • v i)).trans ha

def Expression (K : Type*) [Field K] [Module K G] (v : I → G) (g : G) (t : ℕ) : Prop :=
  ∃ n ≤ t, ∃ (i : Fin n → I) (a : Fin n → K), ∑ j, a j • v (i j) = g

theorem unpad (hs : Generates (copies K v)) {g : G} {t : ℕ} (ht : length (copies K v) g ≤ t) :
    Expression K v g t := by
  obtain ⟨u, hu⟩ := shortest hs g
  let pos : Labels I K → I := fun p => Sum.elim id id p.1
  let coeff : Labels I K → K := fun p => Sum.elim (fun _ => (p.2 : K)) (fun _ => 0) p.1
  have H (p : Labels I K) : coeff p • v (pos p) = copies K v p := by
    rcases p with ⟨i | i, c⟩ <;> simp [coeff, pos, copies]
  exact ⟨_, ht, pos ∘ u, coeff ∘ u, (sum_congr rfl fun j _ => H (u j)).trans hu⟩

theorem labels_card (I K : Type*) [Field K] [Fintype I] [Fintype K] [DecidableEq K] :
    Fintype.card (Labels I K) = 2 * Fintype.card I * (Fintype.card K - 1) := by
  simp only [Labels, Fintype.card_prod, Fintype.card_sum, Fintype.card_units, two_mul]

end FourierInference.Column
