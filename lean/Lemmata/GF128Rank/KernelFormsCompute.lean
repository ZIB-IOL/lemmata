module

public import Lemmata.GF128Rank.RankOneCensusCompute

@[expose] public section

namespace Lemmata.GF128Rank

abbrev TaggedWord := BitVec 49 × BitVec 7

def xorTagged (a b : TaggedWord) : TaggedWord := (a.1 ^^^ b.1, a.2 ^^^ b.2)

def eliminateTagged (a : TaggedWord) (i : Nat) (x : TaggedWord) : TaggedWord :=
  if x.1.getLsbD i then xorTagged a x else x

/-- The form tags of the zero-projected words. Eliminating a projected pivot
removes its generator, while a generator with zero projection is free. -/
def kernelFormTags : Nat → List TaggedWord → List (BitVec 7)
  | 0, xs => (taggedXors xs).filterMap fun p => if p.1 == 0 then some p.2 else none
  | _ + 1, [] => [0]
  | fuel + 1, a :: xs =>
    if a.1 == 0 then
      let tags := kernelFormTags fuel xs
      tags ++ tags.map (a.2 ^^^ ·)
    else kernelFormTags fuel (xs.map (eliminateTagged a a.1.toNat.log2))

/-- The faster census uses only tags in the kernel of the quotient map for
this column, computed by elimination on seven covectors. -/
def exteriorAtomsFastAt (small large : List (Pivot 49)) (a : BitVec 7) : List (BitVec 49) :=
  let images := unitForms.map fun b => (reduceEchelon large (packedAtom a b), b)
  (kernelFormTags 7 images).filterMap fun b =>
    let w := packedAtom a b
    if reduceEchelon small w != 0 then some w else none

def rankOneCensusFast (small large : List (BitVec 49)) : List (BitVec 49) :=
  let smallBasis := buildEchelon small
  let largeBasis := buildEchelon large
  allFieldWords.flatMap (exteriorAtomsFastAt smallBasis largeBasis)

end Lemmata.GF128Rank
