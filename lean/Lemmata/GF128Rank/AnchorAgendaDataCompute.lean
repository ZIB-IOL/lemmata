module

public import Lemmata.GF128Rank.AnchorAgendaCompute
public import Lemmata.GF128Rank.PlaneOrbitDataCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- At each plane fix one vertex order and generate all eligible common forms. -/
def generatedAnchorAgenda (b c : BitVec 7) : List Rank13Anchor :=
  (allFieldWords.filter (checkAnchorCommon (wordPlane b c))).map fun f =>
    ⟨1, b, c, 1 ^^^ b ^^^ c, f⟩

def anchorRecords : List ((BitVec 7 × BitVec 7) × List Rank13Anchor) :=
  planeRepresentatives.map fun (b,c) => ((b,c), generatedAnchorAgenda b c)

end Lemmata.GF128Rank
