module

public import Lemmata.GF128Rank.MatrixRankNativeCompute

public import Lemmata.GF128Rank.NearRankTwoCompute
public import Lemmata.GF128Rank.DirectEdgesFastCompute
public import Lemmata.GF128Rank.FastRankTwoCompute
public import Lemmata.GF128Rank.Rank13StarCompute
public import Lemmata.GF128Rank.GroupSplittingsCompute

@[expose] public section

namespace Lemmata.GF128Rank

def typeFiveResidual (x : Fin 4 → BitVec 7) (common : BitVec 49) (i : Fin 4) : BitVec 49 :=
  sliceWord (x i) ^^^ common

def typeFiveEdges (x : Fin 4 → BitVec 7) (common : BitVec 49)
    (t : Rank13Triangle) : List (BitVec 49) :=
  [t.edge01, t.edge02, typeFiveResidual x common 0 ^^^ t.edge01 ^^^ t.edge02,
    t.edge12, typeFiveResidual x common 1 ^^^ t.edge01 ^^^ t.edge12,
    typeFiveResidual x common 2 ^^^ t.edge02 ^^^ t.edge12]

/-- The first residual is shared by every partner for the first edge.
Force an edge list only when a surviving partner uses that branch. -/
structure RemainingEdgeCache where
  rank : Thunk Nat
  direct : Thunk (List (BitVec 49))
  near : Thunk (List (BitVec 49))

def prepareRemainingEdges (q : BitVec 49) : RemainingEdgeCache :=
  ⟨⟨fun _ => matrixRankNative q⟩,
    ⟨fun _ => distinctEdges (rankTwoEdgesFast q none)⟩,
    ⟨fun _ => rankThreeTwoSplits q⟩⟩

def typeFiveRemainingEdgesFrom (cache : RemainingEdgeCache) (r : BitVec 49) : List (BitVec 49) :=
  if cache.rank.get == 4 then cache.direct.get
  else if matrixRankNative r == 4 then distinctEdges (rankTwoEdgesFast r none)
  else cache.near.get

def typeFiveRemainingEdges (q r : BitVec 49) : List (BitVec 49) :=
  typeFiveRemainingEdgesFrom (prepareRemainingEdges q) r

/-- Use a direct summand constraint at rank six, and a strict rank-drop
constraint at rank five. Lower ranks need the final rank test only. -/
def rankTwoEdgesAtNeighbor (rank : Nat) (pCache qCache : DirectEdgeCache) : List (BitVec 49) :=
  if rank == 6 then rankTwoEdgesCached pCache (some qCache)
  else if 4 < rank then rankTwoEdgesConstrained pCache none (some qCache)
  else rankTwoEdgesCached pCache none

/-- Solve the three edges at the rank-six vertex first. The remaining
triangle is fixed by its first edge and the two residuals. -/
def typeFiveFirstEdges (p q : BitVec 49) : List (BitVec 49) :=
  (distinctEdges (rankTwoEdgesAtNeighbor (matrixRankNative q)
    (prepareDirectEdges p) (prepareDirectEdges q))).filter fun e => matrixRankNative (q ^^^ e) ≤ 4

def typeFiveTrianglesFiltered (x : Fin 4 → BitVec 7) (common : BitVec 49)
    (allowed : Fin 6 → BitVec 49 → Bool) : List Rank13Triangle :=
  let p0 := typeFiveResidual x common 0
  let p1 := typeFiveResidual x common 1
  let p2 := typeFiveResidual x common 2
  let p3 := typeFiveResidual x common 3
  let e01 := (typeFiveFirstEdges p0 p1).filter (allowed 0)
  let e02 := (typeFiveFirstEdges p0 p2).filter (allowed 1)
  e01.flatMap fun a =>
    let q := p1 ^^^ a
    let cache := prepareRemainingEdges q
    e02.flatMap fun b =>
      let c := p0 ^^^ a ^^^ b
      if matrixRankTwoExactly c && matrixRankNative (p3 ^^^ c) ≤ 4 && allowed 2 c then
        let r := p2 ^^^ b
        (typeFiveRemainingEdgesFrom cache r).filterMap fun d =>
          if checkRankThreeSplit q d && matrixRankTwoExactly (r ^^^ d) &&
              allowed 3 d && allowed 4 (q ^^^ d) && allowed 5 (r ^^^ d) then
            some ⟨a,b,d⟩
          else none
      else []

def typeFiveTriangles (x : Fin 4 → BitVec 7) (common : BitVec 49) : List Rank13Triangle :=
  typeFiveTrianglesFiltered x common (fun _ _ => true)

def typeFiveGroupWord (x : Fin 4 → BitVec 7) (c : BitVec 49)
    (t : Rank13Triangle) (g : Fin 7) : BitVec 49 :=
  (typeFiveEdges x c t ++ [c])[g.val]?.getD 0

def typeFiveGroupBox (x : Fin 4 → BitVec 7) (c : BitVec 49) (t : Rank13Triangle) : SplitBox :=
  List.ofFn fun g : Fin 7 => unorderedGroupSplittings 2 (typeFiveGroupWord x c t g)

end Lemmata.GF128Rank
