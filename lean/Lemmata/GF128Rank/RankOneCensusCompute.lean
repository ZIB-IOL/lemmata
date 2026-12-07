module

public import Lemmata.GF128Rank.FieldWordOps

@[expose] public section

namespace Lemmata.GF128Rank

/-- XOR sums retaining both their projected words and their input forms. -/
def taggedXors : List (BitVec 49 × BitVec 7) → List (BitVec 49 × BitVec 7)
  | [] => [(0, 0)]
  | a :: xs =>
    let ys := taggedXors xs
    ys ++ ys.map (fun b => (a.1 ^^^ b.1, a.2 ^^^ b.2))

def unitForms : List (BitVec 7) :=
  List.ofFn fun j : Fin 7 => (1 : BitVec 7) <<< j.val

/-- Enumerate the exterior rank-one words for one fixed nonzero output
column. The images of just seven covectors suffice for the search. -/
def exteriorAtomsAt (small large : List (Pivot 49)) (a : BitVec 7) : List (BitVec 49) :=
  let images := unitForms.map fun b => (reduceEchelon large (packedAtom a b), b)
  (taggedXors images).filterMap fun (image, form) =>
    if image == 0 then
      let w := packedAtom a form
      if reduceEchelon small w != 0 then some w else none
    else none

/-- The exact rank-one census in a difference of two packed spans. -/
def rankOneCensus (small large : List (BitVec 49)) : List (BitVec 49) :=
  let smallBasis := buildEchelon small
  let largeBasis := buildEchelon large
  allFieldWords.flatMap (exteriorAtomsAt smallBasis largeBasis)

end Lemmata.GF128Rank
