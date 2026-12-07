module

public import Lemmata.GF128Rank.MatrixRankNativeCompute

public import Lemmata.GF128Rank.TypeFiveTrianglesCompute
public import Lemmata.GF128Rank.TypeFiveCommonCompute
public import Lemmata.GF128Rank.AnchorAgendaCompute
public import Lemmata.GF128Rank.TypeThreeTraceCompute
public import Lemmata.GF128Rank.TypeFiveTraceCompute
public import Lemmata.GF128Rank.TypeFiveLowerCompute

@[expose] public section

namespace Lemmata.GF128Rank

def rank14FieldShifts (vertices : List (BitVec 7)) : List (BitVec 7) :=
  ((List.finRange 7).foldl (fun (ps, acc) i =>
    let w := basisMask i
    let next := addPackedRow ps w
    (next, if next.length == ps.length then acc else w :: acc))
    (buildEchelon vertices, [])).2.reverse

def rankSixVertex (common : BitVec 49) (vertex : BitVec 7) : Bool :=
  matrixRankNative (sliceWord vertex ^^^ common) == 6

def typeFiveVertexOrder (vertices : List (BitVec 7)) (common : BitVec 49) : List (BitVec 7) :=
  vertices.filter (rankSixVertex common) ++ vertices.filter (fun x => !rankSixVertex common x)

def typeFiveVertexOrderPartitioned (vertices : List (BitVec 7)) (common : BitVec 49) : List (BitVec 7) :=
  let (yes,no) := vertices.partition (rankSixVertex common)
  yes ++ no

@[csimp] theorem typeFiveVertexOrder_partition :
    @typeFiveVertexOrder = @typeFiveVertexOrderPartitioned := by
  funext vertices common
  simp [typeFiveVertexOrder, typeFiveVertexOrderPartitioned, Function.comp_def]

def typeFiveOrderedVertex (vertices : List (BitVec 7)) (common : BitVec 49) : Fin 4 → BitVec 7 :=
  let order := typeFiveVertexOrder vertices common
  fun i => order[i.val]?.getD 0

/-- Enumerate each labelled plane by its three first vertices, with the
fourth forced by their sum. -/
def typeThreeAnchors (vertices : List (BitVec 7)) : List Rank13Anchor :=
  vertices.flatMap fun a => vertices.flatMap fun b => vertices.flatMap fun c =>
    if a != b && a != c && b != c && b.toNat ≤ c.toNat then
      (allFieldWords.filter (checkAnchorCommon [a,b,c])).map fun f => ⟨a,b,c,a ^^^ b ^^^ c,f⟩
    else []

end Lemmata.GF128Rank
