module

public import Lemmata.GF128Rank.RowLaneCompute
public import Lemmata.GF128Rank.MatrixRankNativeCompute

@[expose] public section

namespace Lemmata.GF128Rank

abbrev CompletionTable := Array UInt64

/-- Each cell contains positions of contributions with the given sum of
selected top rows. At most 64 choices can share the same table. -/
def completionKey (word : UInt64) (selector : Nat) : Nat :=
  128 * selector + (matrixRowSum word selector.toUInt64).toNat

def completionInsert (table : CompletionTable) (word : UInt64) (i selector : Nat) : CompletionTable :=
  let k := completionKey word selector
  table.set! k (table[k]! ||| (1 <<< i.toUInt64))

def completionTable (choices : List UInt64) : CompletionTable :=
  choices.zipIdx.foldl (fun table (word, i) =>
    (List.range' 1 7).foldl (fun table selector => completionInsert table word i selector) table)
    (Array.replicate 1024 0)

def completionMatches (table : CompletionTable) (bottom : List (BitVec 7))
    (start : UInt64) (selector : Nat) : UInt64 :=
  let base := matrixRowSum start selector.toUInt64
  bottom.foldl (fun mask r =>
    mask ||| table[128 * selector + (base ^^^ r.toNat.toUInt64).toNat]!) 0

def bottomRowBasis (word : UInt64) : List (BitVec 7) :=
  (buildEchelon ([3,4,5,6].map fun i : UInt64 =>
    (matrixRow word i).toBitVec.setWidth 7)).map Pivot.row

/-- If the lower rows span zero, one, or two dimensions, respectively try
a dependence of the three upper rows, a dependence of each pair modulo
the lower row, or membership of every upper row in the lower span. -/
def completionMaskFor (table : CompletionTable) (start : UInt64) (basis : List (BitVec 7)) : UInt64 :=
  let test := completionMatches table (spanWords basis) start
  let a := test 1
  let b := test 2
  let c := test 4
  match basis.length with
  | 0 => a ||| b ||| c ||| test 3 ||| test 5 ||| test 6 ||| test 7
  | 1 => (a ||| b ||| test 3) &&& (a ||| c ||| test 5) &&& (b ||| c ||| test 6)
  | 2 => a &&& b &&& c
  | _ => 0

@[inline] def fastCompletionMatches (table : CompletionTable) (startRow : UInt64) (selector : Nat)
    (a b : UInt64) : UInt64 :=
  let k := 128 * selector
  let k0 := table[k + startRow.toNat]!
  if a == 0 then k0 else
    let k1 := k0 ||| table[k+(startRow ^^^ a).toNat]!
    if b == 0 then k1 else
      k1 ||| table[k+(startRow ^^^ b).toNat]! ||| table[k+(startRow ^^^ a ^^^ b).toNat]!

def fastCompletionMask (table : CompletionTable) (start : UInt64) : UInt64 :=
  let bottom := (start >>> 21) &&& 0xfffffff
  let p := selectPivotRow bottom
  let next := clearSelectedRow bottom p
  let q := selectPivotRow next
  if clearSelectedRow next q != 0 then 0 else
    let a := matrixRow start 0
    let b := matrixRow start 1
    let c := matrixRow start 2
    let test := fun i r => fastCompletionMatches table r i p q
    let z1 := test 1 a
    let z2 := test 2 b
    let z4 := test 4 c
    if q != 0 then z1 &&& z2 &&& z4
    else
      let z3 := test 3 (a ^^^ b)
      let z5 := test 5 (a ^^^ c)
      let z6 := test 6 (b ^^^ c)
      if p != 0 then (z1 ||| z2 ||| z3) &&& (z1 ||| z4 ||| z5) &&& (z2 ||| z4 ||| z6)
      else z1 ||| z2 ||| z4 ||| z3 ||| z5 ||| z6 ||| test 7 (a ^^^ b ^^^ c)


inductive CompletionFilter where
  | rows (table : CompletionTable)
  | lanes (packed : RowLanes)

@[inline] def CompletionFilter.mask (filter : CompletionFilter) (start : UInt64) : UInt64 :=
  match filter with
  | .rows table => fastCompletionMask table start
  | .lanes packed => matchRowLanes packed start

def buildCompletionFilter (choices : List UInt64) : CompletionFilter :=
  if choices.length ≤ 8 then .lanes (packRowLanes choices) else .rows (completionTable choices)

structure LastGroupBatch where
  projection : PreparedProjection
  filter : CompletionFilter

abbrev ProjectionSpace := List SearchWord × List (BitVec 7) × List (BitVec 7)

def prepareCompletion (choices tail : List SearchWord) (p : SearchProjection)
    (preceding : List (List SearchWord)) : Option LastGroupBatch :=
  let contributions := choices.map p.run
  if tail.all (fun w => p.run w == 0) && contributions.all (fun w => (w >>> 21) == 0) then
    some ⟨prepareProjection p preceding, buildCompletionFilter contributions⟩
  else none

def adaptCompletion (g : ProjectionSpace) (tail : List SearchWord) (base : SearchProjection)
    (preceding : List (List SearchWord)) : Option LastGroupBatch :=
  let columns := (buildEchelon (g.2.1.map (applyWordFast base.left))).map Pivot.row
  if columns.length > 3 then none else
    let pivots := buildEchelon columns
    let selectors := pivots.map fun p => (1 : BitVec 7) <<< p.column.val
    let top := selectors ++ List.replicate (3 - selectors.length) 0
    let bottom := (annihilatorRows columns).take 4
    let p : SearchProjection := {
      left := ofMatrixWord (matrixLeftProduct (matrixWord (packSearchRows (top ++ bottom))) (matrixWord base.left))
      rightTranspose := base.rightTranspose
    }
    prepareCompletion g.1 tail p preceding

def prepareCompletionsWith (group : ProjectionSpace) (tail : List ProjectionSpace)
    (preceding : List (List SearchWord)) (next : List SearchProjection) : List LastGroupBatch :=
  if group.1.length > 64 then []
  else if group.1.length ≤ 8 then
    if tail.length == 3 || tail.length == 4 then
      next.filterMap fun p =>
        if matrixWord p.left >>> 21 == 0 then prepareCompletion group.1 (tail.flatMap Prod.fst) p preceding
        else none
    else []
  else
    let identity : SearchWord := 0x1010101010101
    match tail with
    | [] => (adaptCompletion group [] ⟨identity, identity⟩ preceding).toList
    | [last] =>
      let leftOnly : SearchProjection := ⟨packSearchRows (annihilatorRows last.2.1), identity⟩
      let rightOnly : SearchProjection := ⟨identity, packSearchRows (annihilatorRows last.2.2)⟩
      [leftOnly,rightOnly].filterMap fun p => adaptCompletion group last.1 p preceding
    | _ => []

def prepareCompletions (group : ProjectionSpace) (tail : List ProjectionSpace)
    (preceding : List (List SearchWord)) : List LastGroupBatch :=
  prepareCompletionsWith group tail preceding
    (searchProjections (tail.map Prod.fst) (tail.map Prod.snd))

end Lemmata.GF128Rank
