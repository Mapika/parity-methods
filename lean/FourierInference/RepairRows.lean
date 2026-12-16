module

public import FourierInference.RepairField

/-!
# Legal XOR repairs and disjoint batches

Each list has one of two shapes. The second uses a pivot point twice.
Every binary word affine on the field lines has the asserted repair relation.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

variable {V W ι κ : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def Aligned (x y z : V) : Prop := x + y = z ∧ ∃ c : K, c • x = y

theorem Aligned.map {x y z : V} (h : Aligned x y z) (L : V →ₗ[K] W) :
    Aligned (L x) (L y) (L z) := by
  obtain ⟨rfl,c,rfl⟩ := h
  exact ⟨(map_add L _ _).symm, c, (map_smul L _ _).symm⟩

inductive Shape : List V → Prop
  | short (x y z : V) (h : Aligned x y z) : Shape [x,y,z]
  | long (x y b c d : V) (h : Aligned x y (x+y))
    (h' : Aligned (b+(x+y)) (c+(x+y)) (d+(x+y))) : Shape [x,y,b,c,d]

theorem Shape.map {s : List V} (h : Shape s) (L : V →ₗ[K] W) :
    Shape (s.map L) := by
  cases h with
  | short x y z h => exact .short _ _ _ (h.map L)
  | long x y b c d h h' =>
    exact .long _ _ _ _ _ (by simpa only [map_add] using h.map L)
      (by simpa only [map_add] using h'.map L)

theorem Shape.length_le {s : List V} (h : Shape s) : s.length ≤ 5 := by
  cases h <;> simp

/-- All translated binary planes on each affine line give checks.
Degenerate choices are included and are identities in characteristic two. -/
def LineCode (f : V → ZMod 2) : Prop :=
  ∀ (j x y z : V), Aligned x y z → f (j+x) + f (j+y) + f (j+z) = f j

theorem Shape.repairs {s : List V} (h : Shape s) {f : V → ZMod 2}
    (hf : LineCode f) (j : V) : (s.map (fun x => f (j+x))).sum = f j := by
  cases h with
  | short x y z h =>
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
      using hf j x y z h
  | long x y b c d h h' =>
    have H := hf (j + (x+y)) _ _ _ h'
    have r (v : V) : j + (x+y) + (v+(x+y)) = j + v := by
      rw [add_add_add_comm, self_add, add_zero]
    rw [r, r, r] at H
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
      using (show f (j+x) + f (j+y) + (f (j+b)+f (j+c)+f (j+d)) = f j by
        rw [H, hf _ _ _ _ h])

/-- An indexed family with no repetitions even across lists. -/
structure Batch (V ι : Type) [AddCommGroup V] [Module K V] where
  row : ι → List V
  shape : ∀ i, Shape (row i)
  simple : ∀ i, (row i).Nodup
  nz : ∀ i, ∀ x ∈ row i, x ≠ 0
  separate : ∀ i k, ∀ x ∈ row i, x ∈ row k → i = k

def Batch.reindex (B : Batch V ι) (e : κ ≃ ι) : Batch V κ where
  row i := B.row (e i)
  shape i := B.shape (e i)
  simple i := B.simple (e i)
  nz i := B.nz (e i)
  separate i k x h h' := e.injective (B.separate (e i) (e k) x h h')

def Batch.map (B : Batch V ι) (L : V →ₗ[K] W) (hin : Function.Injective L) :
    Batch W ι where
  row i := (B.row i).map L
  shape i := (B.shape i).map L
  simple i := (B.simple i).map hin
  nz i x h := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact fun he => B.nz _ _ ha (hin (he.trans (map_zero L).symm))
  separate i k x h h' := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h'
    exact B.separate _ _ _ ha (hin he ▸ hb)

def Batch.ofLists (s : List (List V)) (hs : ∀ l ∈ s, Shape l)
    (hz : ∀ x ∈ s.flatten, x ≠ 0) (hn : s.flatten.Nodup) :
    Batch V (Fin s.length) where
  row i := s.get i
  shape i := hs _ (s.get_mem i)
  simple i := (List.nodup_flatten.mp hn).1 _ (s.get_mem i)
  nz i x h := hz x (List.mem_flatten.mpr ⟨_,s.get_mem i,h⟩)
  separate i k x h h' := by
    have H := (List.nodup_flatten.mp hn).2
    rcases lt_trichotomy i k with hi|hi|hi
    · exact (List.disjoint_left.mp (H.rel_get_of_lt hi) h h').elim
    · exact hi
    · exact (List.disjoint_left.mp (H.rel_get_of_lt hi) h' h).elim

end FourierInference.Repair
