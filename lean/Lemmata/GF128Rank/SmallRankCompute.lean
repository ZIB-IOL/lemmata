module

public import Lemmata.GF128Rank.PackedOperators

@[expose] public section

namespace Lemmata.GF128Rank

/-- Process the rows from left to right, explicitly storing the small span
of the rows already selected. Stop as soon as the rank budget is exhausted. -/
def checkSmallRowRank {n : Nat} (space : List (BitVec n)) (budget : Nat) :
    List (BitVec n) → Bool
  | [] => true
  | x :: xs =>
    if space.contains x then checkSmallRowRank space budget xs
    else
      match budget with
      | 0 => false
      | k + 1 => checkSmallRowRank (space ++ space.map (x ^^^ ·)) k xs

def packedSmallRank (budget : Nat) (word : BitVec 49) : Bool :=
  checkSmallRowRank [0] budget (List.ofFn (packedRows (m := 7) (n := 7) word))

/-- Eliminate contiguous rows, avoiding the extraction of seven
noncontiguous columns from each packed matrix. -/
def packedRankRows (word : BitVec 49) : Nat :=
  (buildEchelon (List.ofFn (packedRows (m := 7) (n := 7) word))).length

end Lemmata.GF128Rank
