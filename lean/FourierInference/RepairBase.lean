module

public import FourierInference.RepairRows

/-!
# Decode the four templates as actual vectors

Check the two row shapes in the field instance, and transfer the compressed
no-repetition certificate by injectivity of digit expansion.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair

def unpack (d x : ℕ) : Space d := fun i => lit (x / 8^i.val)

theorem unpack_inj (d : ℕ) {x y : ℕ} (hx : x < 8^d) (hy : y < 8^d)
    (h : unpack d x = unpack d y) : x = y := by
  induction d generalizing x y with
  | zero => simp at hx hy; omega
  | succ d ih =>
    rw [_root_.pow_succ'] at hx hy
    have hu := congrArg (fun z : K => z.digit.val) (congrFun h 0)
    change (x / 8 ^ (0 : Fin (d+1)).val) % 8 = (y / 8 ^ (0 : Fin (d+1)).val) % 8 at hu
    simp at hu
    have hv : x/8 = y/8 := by
      apply ih (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy)
      funext i
      simpa only [unpack, Fin.val_succ, Nat.div_div_eq_div_mul, _root_.pow_succ'] using
        congrFun h i.succ
    omega

theorem unpack_zero (d : ℕ) : unpack d 0 = 0 := by
  funext i
  simp only [unpack, Nat.zero_div]
  rfl

def alignedB {d : ℕ} (x y z : Space d) :=
  decide (x + y = z ∧ ∃ c : K, c • x = y)

theorem alignedB_sound {d : ℕ} {x y z : Space d} (h : alignedB x y z) :
    Aligned x y z := by
  unfold Aligned
  exact of_decide_eq_true h

def shaped {d : ℕ} : List (Space d) → Bool
  | [x,y,z] => alignedB x y z
  | [x,y,b,c,r] => alignedB x y (x+y) && alignedB (b+(x+y)) (c+(x+y)) (r+(x+y))
  | _ => false

theorem shaped_sound {d : ℕ} {s : List (Space d)} (h : shaped s) : Shape s := by
  unfold shaped at h
  split at h
  · exact .short _ _ _ (alignedB_sound h)
  · obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
    exact .long _ _ _ _ _ (alignedB_sound hl) (alignedB_sound hr)
  · contradiction

def verify (d : ℕ) (s : List (List ℕ)) := (s.map (List.map (unpack d))).all shaped

def base {d t p : ℕ} {s : List (List ℕ)} (hv : Valid d t p s) (h : verify d s) :
    Batch (Space d) (Fin (t+p)) := by
  have hh := hv.2.2.2.1
  let S := s.map (List.map (unpack d))
  have hs : ∀ l ∈ S, Shape l := fun l hl => shaped_sound (List.all_eq_true.mp h l hl)
  have hz : ∀ x ∈ S.flatten, x ≠ 0 := by
    unfold S
    rw [← List.map_flatten]
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    intro he
    have h0 := unpack_inj d (hh _ ha).2 (Nat.pow_pos (by decide)) (he.trans (unpack_zero d).symm)
    exact (hh _ ha).1.ne' h0
  have hn : S.flatten.Nodup := by
    unfold S
    rw [← List.map_flatten]
    exact hv.2.2.2.2.map_on fun _ hx _ hy => unpack_inj d (hh _ hx).2 (hh _ hy).2
  exact (Batch.ofLists S hs hz hn).reindex
    (Fintype.equivOfCardEq (by simp [S,hv.1]))

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def base1 : Batch (Space 1) (Fin 1) := base one_valid (by decide +kernel)

def base2 : Batch (Space 2) (Fin 15) := base two_valid (by decide +kernel)

def base3 : Batch (Space 3) (Fin 131) := base three_valid (by decide +kernel)

def base4 : Batch (Space 4) (Fin 1053) := base four_valid (by decide +kernel)

end FourierInference.Repair
