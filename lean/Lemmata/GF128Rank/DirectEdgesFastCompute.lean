module

public import Lemmata.GF128Rank.DirectEdgesCompute
public import Lemmata.GF128Rank.FastAtomCompute
public import Lemmata.GF128Rank.SmallMatrixCompute

@[expose] public section

namespace Lemmata.GF128Rank

structure PreimageTable where
  representatives : Array (Option (BitVec 7))
  kernel : BitVec 128

@[inline] def updatePreimageMasks (tab : PreimageTable) (p : BitVec 7 × BitVec 7) : PreimageTable :=
  let (x,y) := p
  if y == 0 then { tab with kernel := tab.kernel &&& ~~~(evaluatingForms x) }
  else { tab with representatives := tab.representatives.set! y.toNat (some x) }

def doubleActionTable (wt : UInt64) (ps : List (BitVec 7 × BitVec 7))
    (i : Fin 7) : List (BitVec 7 × BitVec 7) :=
  let v := (1 : BitVec 7) <<< i.val
  let c := applyTransposedFast wt v
  ps ++ ps.map fun (x,y) => (x ^^^ v,y ^^^ c)

/-- Build all actions by adjoining one binary coordinate at a time. -/
def generatedActionTable (w : BitVec 49) : List (BitVec 7 × BitVec 7) :=
  let wt := matrixTranspose (matrixWord w)
  (List.finRange 7).foldl (doubleActionTable wt) [(0,0)]

def operatorPreimageMasks (w : BitVec 49) : PreimageTable :=
  (generatedActionTable w).foldl updatePreimageMasks ⟨Array.replicate 128 none, ~~~0⟩

@[inline] def positiveMask (x : Option (BitVec 7)) : BitVec 128 :=
  (x.map evaluatingForms).getD (~~~0)

@[inline] def negativeMask (x : Option (BitVec 7)) : BitVec 128 :=
  (x.map (fun x => ~~~(evaluatingForms x))).getD (~~~0)

def directFormMask (tab : PreimageTable) (a b : BitVec 7) : BitVec 128 :=
  tab.kernel &&& positiveMask tab.representatives[a.toNat]! &&&
    negativeMask tab.representatives[b.toNat]!

def maskForms (mask : BitVec 128) : List (BitVec 7) :=
  (bitsetIndices 7 mask.toNat).map (BitVec.ofNat 7)

structure DirectEdgeCache where
  preimages : PreimageTable
  image : List (BitVec 7)

def prepareDirectEdges (word : BitVec 49) : DirectEdgeCache :=
  ⟨operatorPreimageMasks word, packedImage word⟩

/-- The extra endpoint, if present, constrains the image and covectors of
an edge that must strictly lower its rank. -/
structure RankDropCache where
  columns : BitVec 128
  covectors : BitVec 128

@[inline] def insertImageWord (mask : BitVec 128) (w : BitVec 7) : BitVec 128 :=
  mask ||| ((1 : BitVec 128) <<< w.toNat)

def prepareRankDrop (cache : DirectEdgeCache) : RankDropCache :=
  ⟨cache.image.foldl insertImageWord 0, cache.preimages.kernel⟩

@[inline] def RankDropCache.hasColumn (Q : RankDropCache) (a : BitVec 7) : Bool :=
  Q.columns.getLsbD a.toNat

def rankDropImage (Q : RankDropCache) (a b : BitVec 7) : Bool :=
  Q.hasColumn a || Q.hasColumn b || Q.hasColumn (a ^^^ b)

def rankDropFormMask (Q : RankDropCache) (a b : BitVec 7) : BitVec 128 :=
  if Q.hasColumn a && Q.hasColumn b then ~~~0 else Q.covectors

/-- Cache the preimage constraints once per operator. The optional second
operator requires the edge to be direct at both endpoints. -/
def rankTwoEdgesConstrained (P : DirectEdgeCache) (Q W : Option DirectEdgeCache) : List (BitVec 49) :=
  let tab := P.preimages
  let other := Q.map DirectEdgeCache.preimages
  let otherImage := Q.map DirectEdgeCache.image
  let weak := W.map prepareRankDrop
  let img := (P.image.filter (· != 0)).filter fun a =>
    otherImage.all fun img => img.contains a
  img.flatMap fun a => img.flatMap fun b =>
    if b ≤ a || a ^^^ b ≤ b then [] else
    if !(weak.all fun target => rankDropImage target a b) then [] else
    let permit := (weak.map fun target => rankDropFormMask target a b).getD (~~~0)
    let mask (x y : BitVec 7) :=
      directFormMask tab x y &&& ((other.map fun ot => directFormMask ot x y).getD (~~~0)) &&& permit
    let fs := maskForms (mask a b)
    if fs.isEmpty then [] else
    let gs := maskForms (mask b a)
    fs.flatMap fun f => gs.map fun g => packedAtomFast a f ^^^ packedAtomFast b g

@[inline] def rankTwoEdgesCached (P : DirectEdgeCache) (Q : Option DirectEdgeCache) : List (BitVec 49) :=
  rankTwoEdgesConstrained P Q none

def rankTwoEdgesFast (P : BitVec 49) (Q : Option (BitVec 49)) : List (BitVec 49) :=
  rankTwoEdgesCached (prepareDirectEdges P) (Q.map prepareDirectEdges)

end Lemmata.GF128Rank
