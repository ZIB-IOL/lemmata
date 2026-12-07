module

public import Lemmata.GF128Rank.KernelFormsCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- The basis projections are stored as seven rows of seven matrix words. -/
abbrev AtomProjectionTable := Fin 7 → Fin 7 → BitVec 49

def basisMask (i : Fin 7) : BitVec 7 := (1 : BitVec 7) <<< i.val

def checkAtomProjectionTable (large : List (Pivot 49)) (table : AtomProjectionTable) : Bool :=
  (List.finRange 7).all fun i => (List.finRange 7).all fun j =>
    reduceEchelon large (packedAtom (basisMask i) (basisMask j)) == table i j

def atomProjectedForm (table : AtomProjectionTable) (a : BitVec 7) (j : Fin 7) : BitVec 49 :=
  xorOfFn fun i : Fin 7 => if a.getLsbD i.val then table i j else 0

/-- Search one output column using supplied projected images of the 49
matrix units. The table is checked against the actual echelon span. -/
def exteriorAtomsProjectedAt (small : List (Pivot 49)) (table : AtomProjectionTable) (a : BitVec 7) :
    List (BitVec 49) :=
  let images := List.ofFn fun j : Fin 7 => (atomProjectedForm table a j, basisMask j)
  (kernelFormTags 7 images).filterMap fun b =>
    let w := packedAtom a b
    if reduceEchelon small w != 0 then some w else none

def rankOneCensusProjected (small : List (BitVec 49)) (table : AtomProjectionTable) : List (BitVec 49) :=
  let smallBasis := buildEchelon small
  allFieldWords.flatMap (exteriorAtomsProjectedAt smallBasis table)

end Lemmata.GF128Rank
