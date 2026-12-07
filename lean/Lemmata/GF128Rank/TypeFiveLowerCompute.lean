module

public import Lemmata.GF128Rank.PlaneOrbitDataCompute
public import Lemmata.GF128Rank.TypeFiveTraceCompute
public import Lemmata.GF128Rank.MatrixRankNativeCompute

@[expose] public section

namespace Lemmata.GF128Rank

def typeFivePlaneKey (b c : BitVec 7) : Nat := b.toNat * 128 + c.toNat

def typeFiveReanchorOrder (g : Fin 6) (i : Fin 4) : Fin 4 :=
  let rows : List (List (Fin 4)) :=
    [[0,1,2,3],[0,2,1,3],[0,3,1,2],[1,2,0,3],[1,3,0,2],[2,3,0,1]]
  ((rows[g.val]?.getD [])[i.val]?).getD 0

def typeFiveAlternativeWords (x : Fin 4 → BitVec 7) (g : Fin 6) : List (BitVec 7) :=
  let y := x ∘ typeFiveReanchorOrder g
  [y 0,y 1,y 0 ^^^ y 2,y 0 ^^^ y 3]

def typeFiveLowerPlaneWords (b c : BitVec 7) : List (BitVec 7) := [1,b,c,1 ^^^ b ^^^ c]

structure TypeFiveLowerWitness where
  second : BitVec 7
  third : BitVec 7
  dilation : BitVec 7
  power : Nat

def typeFiveLowerWitnessCheck (b c : BitVec 7) (x : Fin 4 → BitVec 7) (g : Fin 6)
    (w : TypeFiveLowerWitness) : Bool :=
  w.dilation != 0 && typeFivePlaneKey w.second w.third < typeFivePlaneKey b c &&
    sortMasks (typeFiveAlternativeWords x g) ==
       sortMasks (wordPlaneAction w.dilation w.power (wordPlane w.second w.third))

/-- Use the generated plane orbit table to propose a verified change of anchor. -/
def proposeTypeFiveLower (words : List (BitVec 7)) : Option TypeFiveLowerWitness := do
  let scale := words.headD 0
  let [_, b, c, _] := sortMasks (words.map (mulWord (invWord scale))) | none
  let orbit ← generatedPlaneOrbitTable[planeOrbitIndex b c]?.join
  let (p,q) ← planeRepresentatives[orbit.representative]?
  return ⟨p,q,mulWord scale orbit.dilation,orbit.power⟩

def typeFiveLowestEdgeWords (b c : BitVec 7) (x : Fin 4 → BitVec 7) (g : Fin 6) :
    Option (List (BitVec 49)) :=
  match proposeTypeFiveLower (typeFiveAlternativeWords x g) with
  | none => none
  | some w =>
    if typeFiveLowerWitnessCheck b c x g w then some ((typeFiveAlternativeWords x g).map sliceWord) else none

def typeFiveEdgeFilterArray (b c : BitVec 7) (x : Fin 4 → BitVec 7) :
    Array (Option (List (BitVec 49))) :=
  Array.ofFn (typeFiveLowestEdgeWords b c x)

def typeFiveAllowedFrom (data : Array (Option (List (BitVec 49)))) (g : Fin 6)
    (w : BitVec 49) : Bool :=
  (data[g.val]!.getD []).all fun z => matrixRankNative (z ^^^ w) == 5

def typeFiveEdgeFilter (b c : BitVec 7) (x : Fin 4 → BitVec 7) : Fin 6 → BitVec 49 → Bool :=
  typeFiveAllowedFrom (typeFiveEdgeFilterArray b c x)

abbrev EdgeFilterCache := List (List (BitVec 7) × Array (Option (List (BitVec 49))))

def orderedVertexList (xs : List (BitVec 7)) (i : Fin 4) : BitVec 7 := xs[i.val]?.getD 0

def cacheEdgeFilters (vertices : List (BitVec 7)) : EdgeFilterCache :=
  let b := vertices[1]?.getD 0
  let c := vertices[2]?.getD 0
  let indexed := vertices.zipIdx
  (List.range 16).map fun mask =>
    let (first,last) := indexed.partition fun (_,i) => mask.testBit i
    let order := (first ++ last).map Prod.fst
    (order, typeFiveEdgeFilterArray b c (orderedVertexList order))

def edgeFilterFromCache (vertices : List (BitVec 7)) (cache : EdgeFilterCache)
    (x : Fin 4 → BitVec 7) : Array (Option (List (BitVec 49))) :=
  let key := List.ofFn x
  match cache.find? (fun row => row.1 == key) with
  | none => typeFiveEdgeFilterArray (vertices[1]?.getD 0) (vertices[2]?.getD 0) x
  | some row => row.2


end Lemmata.GF128Rank
