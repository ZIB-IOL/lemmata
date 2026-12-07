module

public import Lemmata.GF128Rank.GroupExclusionCompute
public import Lemmata.GF128Rank.SmallMatrixCompute

@[expose] public section

namespace Lemmata.GF128Rank

abbrev SearchWord := BitVec 49

/-- All distinct contributions of a single group, over its admissible splittings. -/
def groupContributions (group : List (List SearchWord)) : List SearchWord :=
  (group.flatMap spanWords).eraseDups

structure SearchProjection where
  left : SearchWord
  rightTranspose : SearchWord
  deriving BEq

/-- Solve the pivot equations once for each free coordinate. The callers
check that the resulting projection annihilates the required group words. -/
def annihilatorRows (vectors : List (BitVec 7)) : List (BitVec 7) :=
  let pivots := (buildEchelon vectors).reverse
  let free := (List.finRange 7).filter fun i => !(pivots.any fun p => p.column == i)
  free.map fun i => pivots.foldl
    (fun v p => if paritySeven (p.row &&& v) then v ^^^ (1 <<< p.column.val) else v)
    (1 <<< i.val)

def packSearchRows (rows : List (BitVec 7)) : SearchWord :=
  rows.foldr (fun row rest => row.zeroExtend 49 ||| (rest <<< 7)) 0

def SearchProjection.run (p : SearchProjection) (w : SearchWord) : UInt64 :=
  fastProjectMatrix (matrixWord p.left) (matrixWord p.rightTranspose) (matrixWord w) &&& (0x1ffffffffffff : UInt64)

def rowGenerators (w : SearchWord) : List (BitVec 7) :=
  (buildEchelon (List.ofFn (packedRows (m := 7) (n := 7) w))).map Pivot.row

def columnGenerators (w : SearchWord) : List (BitVec 7) :=
  rowGenerators (ofMatrixWord (matrixTranspose (matrixWord w)))

def projectionSpace (g : List (List SearchWord)) : List SearchWord × List (BitVec 7) × List (BitVec 7) :=
  let word := (g.headD []).foldr (· ^^^ ·) 0
  (groupContributions g, columnGenerators word, rowGenerators word)

def searchPartitions {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs =>
    let rest := searchPartitions xs
    (rest.map fun (p, q) => (x :: p, q)) ++ (rest.map fun (p, q) => (p, x :: q))

/-- Generate only projections with room for at least three surviving rows and
columns. The annihilation test certifies the proposed projections locally. -/
def searchProjections (tail : List (List SearchWord))
    (spaces : List (List (BitVec 7) × List (BitVec 7))) : List SearchProjection :=
  if (spaces.map fun (c, r) => min c.length r.length).sum > 8 then []
  else (searchPartitions spaces).filterMap fun (cols, rows) =>
    let cs := cols.flatMap Prod.fst
    let rs := rows.flatMap Prod.snd
    if cs.length > 4 || rs.length > 4 then none
    else
      let p := packSearchRows (annihilatorRows cs)
      let proj : SearchProjection := ⟨p, packSearchRows (annihilatorRows rs)⟩
      if tail.all (fun g => g.all (fun w => proj.run w == 0)) then
        some proj
      else none

/-- Each lookup table contains the projected choices for one group or the
XOR of choices from two consecutive groups. -/
inductive PrefixBlock where
  | one (words : Array UInt64)
  | two (words : Array (Array UInt64))

def preparePrefixBlocks : List (Array UInt64) → List PrefixBlock
  | [] => []
  | [xs] => [.one xs]
  | xs :: ys :: rest =>
    .two (xs.map (fun x => ys.map (fun y => x ^^^ y))) :: preparePrefixBlocks rest

structure PreparedProjection where
  projection : SearchProjection
  choices : List PrefixBlock

def prepareProjection (p : SearchProjection)
    (preceding : List (List SearchWord)) : PreparedProjection :=
  ⟨p, preparePrefixBlocks (preceding.map (fun xs => (xs.map p.run).toArray))⟩

def projectedPrefix : List PrefixBlock → List (Nat × SearchWord) → UInt64
  | [.one xs], [(i, _)] => xs[i]?.getD 0
  | .two rows :: blocks, (i, _) :: (j, _) :: rest =>
    ((rows[i]?.getD #[])[j]?.getD 0) ^^^ projectedPrefix blocks rest
  | _, _ => 0

/-- One step chooses a contribution. Each attached projection kills every
contribution in this and later steps. -/
structure SearchStep where
  choices : List (Nat × SearchWord)
  tests : List PreparedProjection

end Lemmata.GF128Rank
