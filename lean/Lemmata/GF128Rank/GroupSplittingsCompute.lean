module

public import Lemmata.GF128Rank.TypeThreeTrianglesCompute
public import Lemmata.GF128Rank.FastGroupFactorsCompute
public import Lemmata.GF128Rank.GroupedZeroCompute
public import Lemmata.GF128Rank.PackedCodesCompute

@[expose] public section

namespace Lemmata.GF128Rank

def orderedGroupSplittings (rank : Nat) (w : BitVec 49) : List (List (BitVec 49)) :=
  match rank with
  | 1 => [[w]]
  | 2 => (fastGroupRankTwoFactors w).map fun (x,y) => [x,y]
  | 3 => (fastGroupRankThreeFactors w).map fun (x,y,z) => [x,y,z]
  | _ => []

/-- An image basis is enough to recover every factor up to order. Iterate
once in increasing order and keep only tuples that sum to the input word. -/
def unorderedGroupSplittings (rank : Nat) (w : BitVec 49) : List (List (BitVec 49)) :=
  let cols := Array.ofFn (packedColumn w)
  let image := (spanWords ((buildEchelon (List.ofFn (packedColumn w))).map Pivot.row)).filter (· != 0)
  match rank with
  | 1 => [[w]]
  | 2 => image.flatMap fun a => image.filterMap fun b =>
    if a.toNat < b.toNat then
      let x := packedAtomFast a (cachedFirstFormTwo cols a b)
      let y := packedAtomFast b (cachedFirstFormTwo cols b a)
      if x ^^^ y == w then some [x,y] else none
    else none
  | 3 => image.flatMap fun a => image.flatMap fun b =>
    if a.toNat < b.toNat then image.filterMap fun c =>
      if b.toNat < c.toNat && a ^^^ b != c then
        let x := packedAtomFast a (cachedFirstFormThree cols a b c)
        let y := packedAtomFast b (cachedFirstFormThree cols b c a)
        let z := packedAtomFast c (cachedFirstFormThree cols c a b)
        if x ^^^ y ^^^ z == w then some [x,y,z] else none
      else none
    else []
  | _ => []

def typeThreeGroupWord (a : Rank13Anchor) (t : Rank13Triangle) (g : Fin 7) : BitVec 49 :=
  if g = 6 then packedAtom 1 a.common else (t.edges a)[g.val]?.getD 0

def typeThreeGroupBox (a : Rank13Anchor) (t : Rank13Triangle) : List (List (List (BitVec 49))) :=
  List.ofFn fun g : Fin 7 => unorderedGroupSplittings (([2, 2, 2, 1, 3, 3, 1] : List Nat)[g.val]?.getD 0) (typeThreeGroupWord a t g)

end Lemmata.GF128Rank
