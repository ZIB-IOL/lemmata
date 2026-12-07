module

public import Lemmata.GF128Rank.PlaneOrbitCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- The proposed normalized affine-plane representatives in search order. -/
def planeRepresentatives : List (BitVec 7 × BitVec 7) := [
  (2, 4), (2, 5), (2, 8), (2, 12), (2, 13), (2, 16), (2, 24), (2, 25),
  (2, 28), (2, 29), (2, 32), (2, 33), (2, 36), (2, 40), (2, 41), (2, 44),
  (2, 45), (2, 48), (2, 49), (2, 52), (2, 53), (2, 56), (2, 57), (2, 61),
  (2, 64), (2, 68), (2, 69), (2, 73), (2, 76), (2, 77), (2, 80), (2, 81),
  (2, 84), (2, 85), (2, 88), (2, 92), (2, 93), (2, 96), (2, 101), (2, 104),
  (2, 105), (2, 108), (2, 109), (2, 112), (2, 116), (2, 117), (2, 120), (2, 124),
  (3, 5), (3, 13), (3, 24), (3, 28), (3, 29), (3, 33), (3, 36), (3, 40),
  (3, 41), (3, 44), (3, 45), (3, 49), (3, 69), (3, 72), (3, 76), (3, 77),
  (3, 80), (3, 81), (3, 85), (3, 89), (3, 93), (3, 96), (3, 100), (3, 104),
  (3, 105), (3, 116), (3, 117), (3, 120), (8, 36), (8, 38), (8, 52), (8, 67),
  (8, 70), (8, 71), (8, 81), (8, 82), (8, 98), (8, 100), (8, 101), (8, 114),
  (8, 115), (12, 34), (12, 82), (12, 118), (24, 98)]

def planeOrbitIndex (b c : BitVec 7) : Nat := b.toNat * 128 + c.toNat

/-- Propose one witness per normalized plane. Every nonzero vertex of a
Frobenius image can be rescaled to one. The checker validates the actual
action independently. -/
def generatedPlaneOrbitTable : Array (Option PlaneOrbitWitness) :=
  planeRepresentatives.zipIdx.foldl (fun tab ((p,q), i) =>
    (List.range 7).foldl (fun tab n =>
      let plane := (wordPlane p q).map (frobeniusPowerWord n)
      plane.foldl (fun tab vertex =>
        let s := invWord vertex
        match sortMasks (plane.map (mulWord s)) with
        | [_,b,c,_] => tab.set! (planeOrbitIndex b c) (some ⟨c,i,s,n⟩)
        | _ => tab) tab) tab) (Array.replicate (128 * 128) none)

def generatedOrbitShard (b : BitVec 7) : List PlaneOrbitWitness :=
  (normalizedPairSeconds b).filterMap fun c => generatedPlaneOrbitTable[planeOrbitIndex b c]?.join

def checkGeneratedOrbit : Bool :=
  allFieldWords.all fun b => checkOrbitShard planeRepresentatives b (generatedOrbitShard b)

end Lemmata.GF128Rank
