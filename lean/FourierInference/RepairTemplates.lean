module

public import FourierInference.RepairCheck

/-!
# Finite templates for lengths 8, 64, 512 and 4096

Use the three-bit packing convention of RepairCheck and the four
lists of the manuscript. These checks use ordinary kernel conversion.
-/

open Nat

@[expose] public section

noncomputable section
namespace FourierInference.Repair
def orbit (f : ℕ → ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, _ => []
  | k+1, rows => rows ++ orbit f k (rows.map (List.map f))

def one : List (List ℕ) := [[1,2,3]]

def fixed : List (List ℕ) :=
  [[64,128,392,144,472], [136,376,320,280,424],
   [72,288,480,240,120], [400,344,464,104,368],
   [304,248,384,160,232], [192,256,448],
   [1,3,13,35,44], [11,22,9,42,62],
   [4,6,25,47,52], [30,55,23,26,36],
   [53,57,18,37,59], [2,5,7]]

def seeds : List (List ℕ) :=
  [[220,367,96,492,63], [126,175,40,386,379],
   [476,269,331,293,191], [419,478,333,469,229],
   [394,355,450,85,382], [330,286,426,315,197],
   [170,373,484,453,510]] ++
  [9,65,72,73,137,201,265,329,393,457].map
    (fun w => [scale 3 w,scale 5 w,scale 6 w])

def three := fixed ++ orbit (transform 2 24 448 0) 7 seeds

def two := (three.filter fun row => row.all (· < 64)) ++ [[8,16,21,38,43],[24,32,56]]

def roots : List (List ℕ) :=
  [[244,335,1779,2723,3563],
   [1952,2680,947,2602,1089],
   [94,355,1783,1472,522],
   [3515,2895,1296,943,75]] ++
  orbit (transform 8 64 512 1226) 5 [[1,2,3]]

def four := orbit (transform 2138 1331 12 96) 117 roots

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem one_valid : Valid 1 1 0 one := check_sound (by decide +kernel)

theorem two_valid : Valid 2 9 6 two := check_sound (by decide +kernel)

theorem three_valid : Valid 3 72 59 three := check_sound (by decide +kernel)

theorem four_valid : Valid 4 585 468 four := check_sound (by decide +kernel)
end FourierInference.Repair
