import Lean

namespace OddChipFiring

abbrev Positions := List Int

def replaceAt (xs : List Int) (i : Nat) (x : Int) : List Int :=
  match xs, i with
  | [], _ => []
  | _ :: ys, 0 => x :: ys
  | y :: ys, n + 1 => y :: replaceAt ys n x

-- Positions are stored in increasing label order; labels are one-based.
def fire (p : Positions) (a b : Nat) : Option Positions := do
  if a == 0 || !(a < b) then none else
    let x ← p.get? (a - 1)
    let y ← p.get? (b - 1)
    if x == y then
      some (replaceAt (replaceAt p (a - 1) (x - 1)) (b - 1) (x + 1))
    else none

def replay (p : Positions) (moves : List (Nat × Nat)) : Option Positions :=
  match moves with
  | [] => some p
  | (a,b) :: ms => (fire p a b).bind fun q => replay q ms

def inversions (positions : Positions) : Nat :=
  match positions with
  | [] => 0
  | x :: xs =>
    (xs.filter fun y => decide (x > y)).length + inversions xs

def moves : List (Nat × Nat) :=
  [(1,2),(3,4),(1,3),(2,4),(2,3),(5,6),(2,5),(1,2),
   (5,7),(2,5),(6,7),(4,7),(3,4),(3,5)]

def ending : Positions := [-3,-2,-1,2,1,0,3]

theorem legal_replay : replay [0,0,0,0,0,0,0] moves = some ending := by decide

def stable : Positions → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && stable xs

theorem terminal_is_stable : stable ending = true := by decide

theorem exactly_three_inversions : inversions ending = 3 := by decide

def twoRemovals : List Positions :=
  ((List.range 7).bind fun i =>
    ((List.range 7).filter fun j => decide (i < j)).map fun j =>
      ((ending.zip (List.range 7)).filter fun x => x.2 != i && x.2 != j).map Prod.fst)

-- The only possibilities are losing at least two inversions or retaining all three.
theorem deletion_counts :
    (twoRemovals.map inversions).all (fun k => k <= 1 || k == 3) = true := by decide

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def fivePairs : List (Nat × Nat) :=
  [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def fiveFrontier : Nat → List Positions
  | 0 => [[0,0,0,0,0]]
  | n + 1 => (fiveFrontier n).bind fun p =>
      fivePairs.filterMap fun (a,b) => fire p a b

def fiveTerminals : List Positions :=
  ((List.range 6).bind fiveFrontier).filter stable

theorem five_no_sixth_move : fiveFrontier 6 = [] := by decide

theorem five_terminals_at_most_two :
    fiveTerminals.all (fun p => inversions p <= 2) = true := by decide

-- Change only the last pair, firing the two outer labels of (3, 5, 6).
def sortedVariantMoves : List (Nat × Nat) := moves.take 13 ++ [(3,6)]

theorem final_pile_before_variant :
    replay [0,0,0,0,0,0,0] (moves.take 13) = some [-3,-2,0,2,0,0,3] := by decide

-- Positions in label order for the terminal word 1235647.
def sortedVariantEnding : Positions := [-3,-2,-1,2,0,1,3]

theorem sorted_variant_reaches :
    replay [0,0,0,0,0,0,0] sortedVariantMoves = some sortedVariantEnding := by decide

theorem sorted_variant_stable : stable sortedVariantEnding = true := by decide

-- Delete 7 and any of 1,2,3: the resulting order is 12453.
theorem opposite_side_deletion_unreachable :
    fiveTerminals.contains [-2,-1,2,0,1] = false := by decide

-- Delete two of 1,2,3 instead: the reachable word is 13425.
theorem same_side_deletion_reachable :
    replay [0,0,0,0,0] [(1,2),(3,4),(1,3),(3,5),(4,5)]
      = some [-2,1,-1,0,2] := by decide

end OddChipFiring
