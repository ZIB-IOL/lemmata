module

public import Lemmata.GF128Rank.NativeWords
public import Lemmata.GF128Rank.NativeResidualCodes
public import Std.Data.HashSet.Basic
public import Std.Data.HashMap.Lemmas

/-! Rank13StarCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Fixed labels for the four vertices and the form of the normalized common term. -/
structure Rank13Anchor where
  x0 : BitVec 7
  x1 : BitVec 7
  x2 : BitVec 7
  x3 : BitVec 7
  common : BitVec 7

/-- Edges within the first three vertices determine the other three edges. -/
structure Rank13Triangle where
  edge01 : BitVec 49
  edge02 : BitVec 49
  edge12 : BitVec 49
  deriving DecidableEq

def residualWord (x common : BitVec 7) : BitVec 49 :=
  sliceWord x ^^^ packedAtom 1 common

def Rank13Triangle.edge03 (tri : Rank13Triangle) (x : Rank13Anchor) : BitVec 49 :=
  residualWord x.x0 x.common ^^^ tri.edge01 ^^^ tri.edge02

def Rank13Triangle.edge13 (tri : Rank13Triangle) (x : Rank13Anchor) : BitVec 49 :=
  residualWord x.x1 x.common ^^^ tri.edge01 ^^^ tri.edge12

def Rank13Triangle.edge23 (tri : Rank13Triangle) (x : Rank13Anchor) : BitVec 49 :=
  residualWord x.x2 x.common ^^^ tri.edge02 ^^^ tri.edge12

def Rank13Triangle.edges (tri : Rank13Triangle) (x : Rank13Anchor) : List (BitVec 49) :=
  [tri.edge01, tri.edge02, tri.edge03 x, tri.edge12, tri.edge13 x, tri.edge23 x]

/-- Enumerate each word of a candidate list once, using its fixed-width trie. -/
def distinctEdges (xs : List (BitVec 49)) : List (BitVec 49) :=
  (WordTrie.fromList xs).words.map (BitVec.ofNat 49)

/-- Enumerate stars by solving the first three vertex identities. Membership
at each of the six endpoints uses the exact common-summand enumerator. -/
def rank13Triangles (x : Rank13Anchor) : List Rank13Triangle :=
  let c01 := distinctEdges (commonRankTwoEdges x.x0 x.x1 x.common)
  let c02 := distinctEdges (commonRankTwoEdges x.x0 x.x2 x.common)
  let c12 := distinctEdges (commonRankTwoEdges x.x1 x.x2 x.common)
  let c03 := WordTrie.fromList (commonRankTwoEdges x.x0 x.x3 x.common)
  let c13 := WordTrie.fromList (commonRankTwoEdges x.x1 x.x3 x.common)
  let c23 := WordTrie.fromList (commonRankTwoEdges x.x2 x.x3 x.common)
  let r0 := residualWord x.x0 x.common
  c01.flatMap fun a =>
    c02.flatMap fun b =>
      if c03.contains ((r0 ^^^ a ^^^ b).toNat) then
        c12.filterMap fun d =>
          let tri : Rank13Triangle := ⟨a, b, d⟩
          if c13.contains ((tri.edge13 x).toNat) && c23.contains ((tri.edge23 x).toNat)
          then some tri else none
      else []

end Lemmata.GF128Rank

end

/-! AnchorAgendaCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The order on the four words is the one used by the edge search. -/
def Rank13Anchor.vertexWords (a : Rank13Anchor) : List (BitVec 7) :=
  [a.x0, a.x1, a.x2, a.x3]

def checkAnchorCommon (plane : List (BitVec 7)) (common : BitVec 7) : Bool :=
  plane.all fun x => paritySeven (common &&& invWord x)

/-- A shard covers all common covectors eligible on the representative. -/
def checkAnchorAgenda (p q : BitVec 7) (agenda : List Rank13Anchor) : Bool :=
  let plane : List (BitVec 7) := [1, p, q, 1 ^^^ p ^^^ q]
  allFieldWords.all fun common =>
    !checkAnchorCommon plane common || agenda.any (fun a =>
      a.common == common && sortMasks a.vertexWords == sortMasks plane)

end Lemmata.GF128Rank

end

/-! PlaneOrbitCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- An affine plane containing one, sorted in increasing mask order. -/
def wordPlane (b c : BitVec 7) : List (BitVec 7) := [1, b, c, 1 ^^^ b ^^^ c]

def normalizedPlanePair (b c : BitVec 7) : Prop :=
  1 < b.toNat ∧ b.toNat < c.toNat ∧ c.toNat < (1 ^^^ b ^^^ c).toNat

instance (b c : BitVec 7) : Decidable (normalizedPlanePair b c) := by
  unfold normalizedPlanePair
  infer_instance

/-- The mask action of the Frobenius powers used in the orbit data. -/
def frobeniusPowerWord : Nat → BitVec 7 → BitVec 7
  | 0, w => w
  | n + 1, w => squareWord (frobeniusPowerWord n w)

/-- The combined field-dilation and Frobenius action. -/
def wordPlaneAction (s : BitVec 7) (n : Nat) (p : List (BitVec 7)) : List (BitVec 7) :=
  p.map fun w => mulWord s (frobeniusPowerWord n w)

/-- Compare the vertex sets of two word lists. -/
def samePlaneWords (p q : List (BitVec 7)) : Bool :=
  p.all (fun w => q.contains w) && q.all (fun w => p.contains w)

/-- A witness maps a representative to the target normalized plane. -/
structure PlaneOrbitWitness where
  second : BitVec 7
  representative : Nat
  dilation : BitVec 7
  power : Nat

/-- The candidates for the second member of a normalized pair with prescribed
first member. -/
def normalizedPairSeconds (b : BitVec 7) : List (BitVec 7) :=
  ((List.range 128).map (BitVec.ofNat 7)).filter (fun c => decide (normalizedPlanePair b c))

def checkOrbitWitness (reps : List (BitVec 7 × BitVec 7)) (b : BitVec 7)
    (w : PlaneOrbitWitness) : Bool :=
  match reps[w.representative]? with
  | none => false
  | some (p, q) =>
    decide (normalizedPlanePair p q) && w.dilation != 0 && decide (w.power < 7) &&
      samePlaneWords (wordPlane b w.second) (wordPlaneAction w.dilation w.power (wordPlane p q))

/-- The candidate seconds must be listed in order, and every witness must
be valid. -/
def checkOrbitShard (reps : List (BitVec 7 × BitVec 7)) (b : BitVec 7)
    (ws : List PlaneOrbitWitness) : Bool :=
  (normalizedPairSeconds b == ws.map PlaneOrbitWitness.second) &&
    ws.all (checkOrbitWitness reps b)

end Lemmata.GF128Rank

end

/-! PlaneOrbitDataCompute -/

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

end

/-! AnchorAgendaDataCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- At each plane fix one vertex order and generate all eligible common forms. -/
def generatedAnchorAgenda (b c : BitVec 7) : List Rank13Anchor :=
  (allFieldWords.filter (checkAnchorCommon (wordPlane b c))).map fun f =>
    ⟨1, b, c, 1 ^^^ b ^^^ c, f⟩

def anchorRecords : List ((BitVec 7 × BitVec 7) × List Rank13Anchor) :=
  planeRepresentatives.map fun (b,c) => ((b,c), generatedAnchorAgenda b c)

end Lemmata.GF128Rank

end

/-! ProjectedTagsCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

@[inline] def lowSearchIndex (indices : UInt64) : Nat := (indices &&& 63).toNat

def projectIndices : List PrefixBlock → UInt64 → UInt64
  | [.one xs], indices =>
    if (indices >>> 6) == 1 then xs[lowSearchIndex indices]?.getD 0 else 0
  | .two rows :: blocks, indices =>
    if indices < 4096 then 0 else
    let i := lowSearchIndex indices
    let j := lowSearchIndex (indices >>> 6)
    ((rows[i]?.getD #[])[j]?.getD 0) ^^^ projectIndices blocks (indices >>> 12)
  | _, _ => 0

@[inline] def anyCompletionChoices (step : ActiveSearchStep) (indices : UInt64)
    (test : (Nat × SearchWord) → Bool) : Bool :=
  if step.completions.isEmpty then step.choices.any test else
    let keep := step.completions.foldl (fun keep (start,batch) =>
      keep &&& batch.filter.mask (start ^^^ projectIndices batch.projection.choices indices)) (~~~0)
    if keep == 0 then false else
      step.choices.any fun p =>
        wordMaskHas keep (if step.small then 8 * p.1 + 7 else p.1) && test p

def anyRankTwo : List ActiveSearchStep → UInt64 → UInt64 → Bool
  | [], _, word => searchWordRank 2 word
  | step :: steps, indices, word =>
    step.tests.all (fun (start, p) => searchWordRank 2 (start ^^^ projectIndices p indices)) &&
      anyCompletionChoices step indices (fun p =>
        anyRankTwo steps ((indices <<< 6) + p.1.toUInt64) (word ^^^ matrixWord p.2))


def tagRankAtMostTwo (test : SearchWord → Bool) : List SearchWord → SearchWord → SearchWord → Bool
  | [], _, _ => true
  | f :: rest, a, b =>
    if inSpanTwo a b f || !test f then tagRankAtMostTwo test rest a b
    else if a == 0 then tagRankAtMostTwo test rest f b
    else if b == 0 then tagRankAtMostTwo test rest a f
    else false

def checkProjectedTagsWith (groups : SplitBox) (shifts : List SearchWord)
    (steps : List CompletionPlanStep) : Bool :=
  groups.length ≤ 10 && steps.all (fun step => step.step.choices.all fun p => p.1 < 64) &&
    tagRankAtMostTwo (fun f => anyRankTwo (activateSearch steps f) 1 (matrixWord f))
      ((spanWords shifts).filter (· != 0)) 0 0

/-- Early exclusion by the span of the shifts of all low-rank words.
Only one hit per shift is needed, and shifts in the span can be skipped. -/
def checkProjectedTags (groups : SplitBox) (shifts : List SearchWord) : Bool :=
  checkProjectedTagsWith groups shifts (prepareCompletionPlan 2 (groups.map projectionSpace) [] [])

end Lemmata.GF128Rank

end

/-! NearRankTwoCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def pullbackWord (P : BitVec 49) (h : BitVec 7) : BitVec 7 :=
  packBits fun j => codeDot h (packedColumn P j)

def nearEdgeEquations (P : BitVec 49) (a b : BitVec 7) :
    List (Bool × Bool × BitVec 7) :=
  (allFieldWords.filterMap fun h =>
    let rhs := pullbackWord P h
    let x := codeDot h a
    let y := codeDot h b
    if rhs == 0 || !(x || y) then none else some (x, y, rhs)).eraseDups

def checkRankThreeSplit (P E : BitVec 49) : Bool :=
  matrixRankTwoExactly E && matrixRankTwoExactly (P ^^^ E)

/-- Enumerate rank-two summands of a rank-three word with image contained
in the image of the word. One linear equation determines one form. -/
def rankThreeImageSplits (P : BitVec 49) : List (BitVec 49) :=
  let image := (packedImage P).filter (· != 0)
  image.flatMap fun a => image.flatMap fun b =>
    if a == b then [] else (nearEdgeEquations P a b).flatMap fun (x,y,rhs) =>
      allFieldWords.filterMap fun w =>
        let f := if x then (if y then rhs ^^^ w else rhs) else w
        let g := if x then w else rhs
        let E := packedAtom a f ^^^ packedAtom b g
        if checkRankThreeSplit P E then some E else none

/-- Both image orientations cover every sum of two rank-two operators
whose sum has rank three. -/
def rankThreeTwoSplits (P : BitVec 49) : List (BitVec 49) :=
  (rankThreeImageSplits P ++
    (rankThreeImageSplits (traceExchangeWord 1 P)).map (traceExchangeWord 1)).eraseDups

end Lemmata.GF128Rank

end

/-! TypeThreeEdgesCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The rank-one edge form must kill the two kernels and take the value one
on both preimages of its column. -/
def edgeOneEquations (x y a : BitVec 7) : List (BitVec 7 × Bool) :=
  let k := invWord x
  let l := invWord y
  [(k, false), (l, false), (mulWord k a, true), (mulWord l a, true)]

def commonRankOneEdges (x y common : BitVec 7) : List (BitVec 49) :=
  (edgeColumns x y common).flatMap fun a =>
    (formsSolving (edgeOneEquations x y a)).map (packedAtom a)

end Lemmata.GF128Rank

end

/-! TypeThreeTrianglesCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- In type 3 the third inner edge has rank one, and the exterior
edges have ranks two, three and three. -/
def typeThreeTriangleRanks (a : Rank13Anchor) (t : Rank13Triangle) : Bool :=
  packedExactRank (t.edge03 a) == 2 && packedExactRank (t.edge13 a) == 3 &&
    packedExactRank (t.edge23 a) == 3

def typeThreeTriangles (a : Rank13Anchor) : List Rank13Triangle :=
  let c01 := distinctEdges (commonRankTwoEdges a.x0 a.x1 a.common)
  let c02 := distinctEdges (commonRankTwoEdges a.x0 a.x2 a.common)
  let c12 := distinctEdges (commonRankOneEdges a.x1 a.x2 a.common)
  let r0 := residualWord a.x0 a.common
  let r1 := residualWord a.x1 a.common
  let r2 := residualWord a.x2 a.common
  c01.flatMap fun p =>
    let s0 := r0 ^^^ p
    let s1 := r1 ^^^ p
    let remaining := c12.filter fun r => matrixRankNative (s1 ^^^ r) == 3
    c02.flatMap fun q =>
      if matrixRankTwoExactly (s0 ^^^ q) then
        let s2 := r2 ^^^ q
        remaining.filterMap fun r =>
          if matrixRankNative (s2 ^^^ r) == 3 then some ⟨p,q,r⟩ else none
      else []

end Lemmata.GF128Rank

end

/-! RankThreeFactorsCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The selected coefficient of an image vector is one exactly when adding
that vector gives a point in the span of the other two. -/
def packedFirstFormThree (w : BitVec 49) (a b c : BitVec 7) : BitVec 7 :=
  packBits fun j : Fin 7 => inSpanTwo b c (packedColumn w j ^^^ a)

/-- Enumerate each ordered factorization using a basis of the column image. -/
def packedRankThreeFactors (w : BitVec 49) : List (BitVec 49 × BitVec 49 × BitVec 49) :=
  let img := packedImage w
  img.flatMap fun a => img.flatMap fun b => img.filterMap fun c =>
    if a == 0 || b == 0 || a == b || inSpanTwo a b c then none
    else
      let x := packedAtom a (packedFirstFormThree w a b c)
      let y := packedAtom b (packedFirstFormThree w b c a)
      let z := packedAtom c (packedFirstFormThree w c a b)
      if x ^^^ y ^^^ z == w then some (x, y, z) else none

end Lemmata.GF128Rank

end

/-! FastGroupFactorsCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def readFactorColumn (cols : Array (BitVec 7)) (j : Fin 7) : BitVec 7 :=
  cols[j.val]!

def cachedFirstFormTwo (cols : Array (BitVec 7)) (u v : BitVec 7) : BitVec 7 :=
  packBits fun j : Fin 7 => decide (readFactorColumn cols j = u ∨ readFactorColumn cols j = u ^^^ v)

def cachedFirstFormThree (cols : Array (BitVec 7)) (a b c : BitVec 7) : BitVec 7 :=
  packBits fun j : Fin 7 => inSpanTwo b c (readFactorColumn cols j ^^^ a)

def fastGroupRankTwoFactors (w : BitVec 49) : List (BitVec 49 × BitVec 49) :=
  let cols := Array.ofFn (packedColumn w)
  let image := packedImage w
  image.flatMap fun u => image.filterMap fun v =>
    if u = 0 ∨ v = 0 ∨ u = v then none
    else
      let x := packedAtomFast u (cachedFirstFormTwo cols u v)
      let y := packedAtomFast v (cachedFirstFormTwo cols v u)
      if x ^^^ y = w then some (x, y) else none

def fastGroupRankThreeFactors (w : BitVec 49) : List (BitVec 49 × BitVec 49 × BitVec 49) :=
  let cols := Array.ofFn (packedColumn w)
  let image := packedImage w
  image.flatMap fun a => image.flatMap fun b => image.filterMap fun c =>
    if a == 0 || b == 0 || a == b || inSpanTwo a b c then none
    else
      let x := packedAtomFast a (cachedFirstFormThree cols a b c)
      let y := packedAtomFast b (cachedFirstFormThree cols b c a)
      let z := packedAtomFast c (cachedFirstFormThree cols c a b)
      if x ^^^ y ^^^ z == w then some (x, y, z) else none

end Lemmata.GF128Rank

end

/-! GroupSplittingsCompute -/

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

end

/-! TypeFiveTrianglesCompute -/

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
    ⟨fun _ => rankTwoEdgesFast q none⟩,
    ⟨fun _ => rankThreeTwoSplits q⟩⟩

def typeFiveRemainingEdgesFrom (cache : RemainingEdgeCache) (r : BitVec 49) : List (BitVec 49) :=
  if cache.rank.get == 4 then cache.direct.get
  else if matrixRankNative r == 4 then rankTwoEdgesFast r none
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
  (rankTwoEdgesAtNeighbor (matrixRankNative q)
    (prepareDirectEdges p) (prepareDirectEdges q)).filter fun e => matrixRankNative (q ^^^ e) ≤ 4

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

end

/-! TypeFiveCommonCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The residual-rank condition at one vertex as an equation for the
second form of the common group. -/
def typeFiveCommonEquation (vertex secondColumn firstForm : BitVec 7) : BitVec 7 × Bool :=
  let a := invWord vertex
  let b := mulWord a secondColumn
  let l := paritySeven (firstForm &&& a)
  let m := paritySeven (firstForm &&& b)
  ((if l then 0 else b) ^^^ (if m then a else 0), !l)

def typeFiveSecondForms (vertices : List (BitVec 7)) (secondColumn firstForm : BitVec 7) :
    List (BitVec 7) :=
  formsSolving (vertices.map fun u => typeFiveCommonEquation u secondColumn firstForm)

end Lemmata.GF128Rank

end

/-! TypeThreeTraceCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def Rank13Triangle.traceExchanged (t : Rank13Triangle) (common : BitVec 7) : Rank13Triangle :=
  ⟨traceExchangeWord common t.edge01,traceExchangeWord common t.edge02,traceExchangeWord common t.edge12⟩

def Rank13Triangle.orderKey (t : Rank13Triangle) : Nat :=
  (t.edge01.toNat * 2^49 + t.edge02.toNat) * 2^49 + t.edge12.toNat

def typeThreeTraceFirst (a : Rank13Anchor) (t : Rank13Triangle) : Bool :=
  if traceCovectorInv a.common == 0 then true
  else t.orderKey ≤ (t.traceExchanged a.common).orderKey

def typeThreeTraceFirstLex (a : Rank13Anchor) (t : Rank13Triangle) : Bool :=
  if traceCovectorInv a.common == 0 then true else
  let p := traceExchangeWord a.common t.edge01
  if t.edge01 == p then
    let q := traceExchangeWord a.common t.edge02
    if t.edge02 == q then t.edge12.toNat ≤ (traceExchangeWord a.common t.edge12).toNat
    else t.edge02.toNat < q.toNat
  else t.edge01.toNat < p.toNat

private theorem lexThree_lt (a b c d e f : Nat)
    (hb : b < 562949953421312) (hc : c < 562949953421312)
    (he : e < 562949953421312) (hf : f < 562949953421312) :
    (a * 316912650057057350374175801344 + b * 562949953421312 + c ≤
      d * 316912650057057350374175801344 + e * 562949953421312 + f) ↔
      (if a = d then if b = e then c ≤ f else b < e else a < d) := by
  split
  · rename_i h
    subst d
    split
    · rename_i h
      subst e
      exact Nat.add_le_add_iff_left
    · omega
  · omega

set_option maxRecDepth 4096 in
@[csimp] theorem typeThreeTraceFirst_lex :
    @typeThreeTraceFirst = @typeThreeTraceFirstLex := by
  funext a t
  unfold typeThreeTraceFirst typeThreeTraceFirstLex
  split
  · rfl
  · dsimp only [Rank13Triangle.traceExchanged, Rank13Triangle.orderKey]
    rename_i h
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, BitVec.toNat_inj.symm]
    apply Iff.trans decide_eq_true_iff
    simp only [Nat.add_mul, Nat.mul_assoc]
    have hb := t.edge02.isLt
    have hc := t.edge12.isLt
    have he := (traceExchangeWord a.common t.edge02).isLt
    have hf := (traceExchangeWord a.common t.edge12).isLt
    rw [lexThree_lt _ _ _ _ _ _ hb hc he hf]
    split <;> (try split) <;> exact decide_eq_true_iff.symm

end Lemmata.GF128Rank

end

/-! TypeFiveTraceCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def imagePlaneRepresentatives : List (BitVec 7) :=
  [2,4,6,8,10,12,14,16,22,24,28,30,32,38,40,44,48,50,58,66,88]

def typeFiveCommonWord (r f g : BitVec 7) : BitVec 49 :=
  packedAtom 1 f ^^^ packedAtom r g

structure TypeFiveCommonPeer where
  traceParameter : BitVec 7
  image : BitVec 7
  first : BitVec 7
  second : BitVec 7

/-- Propose the normalization of the adjoint's image by taking each
nonzero image word in turn to one. -/
def typeFiveCommonPeers (r f g : BitVec 7) : List TypeFiveCommonPeer :=
  let a := traceCovectorInv f
  let b := traceCovectorInv g
  [a,b,a ^^^ b].filterMap fun d =>
    if d == 0 then none
    else
      let x := mulWord (invWord d) a
      let y := mulWord (invWord d) b
      let F := traceCovector d
      let G := traceCovector (mulWord d r)
      (((imagePlaneRepresentatives.find? fun q => (x == q || y == q || x ^^^ y == q)))).map fun q =>
        let f' := (if x != q then F else 0) ^^^ (if y != q then G else 0)
        let g' := (if x != 1 then F else 0) ^^^ (if y != 1 then G else 0)
        ⟨F,q,f',g'⟩

def checkTypeFiveCommonPeer (common : BitVec 49) (p : TypeFiveCommonPeer) : Bool :=
  if traceCovectorInv p.traceParameter == 0 || !imagePlaneRepresentatives.contains p.image then false
  else
    let other := typeFiveCommonWord p.image p.first p.second
    other.toNat < common.toNat && traceExchangeWord p.traceParameter common == other

def typeFiveTraceFirst (r f g : BitVec 7) : Bool :=
  let common := typeFiveCommonWord r f g
  !(typeFiveCommonPeers r f g).any (checkTypeFiveCommonPeer common)

end Lemmata.GF128Rank

end

/-! TypeFiveLowerCompute -/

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

end

/-! Rank14EnumerationCompute -/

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

end

/-! TypeFivePlaneFeasibleCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def typeFivePlaneVertex (b c : BitVec 7) (i : Fin 4) : BitVec 7 :=
  (typeFiveLowerPlaneWords b c)[i.val]?.getD 0

def typeFiveOutsideGroups (i : Fin 3) (j : Fin 4) : Fin 6 :=
  let rows : List (List (Fin 6)) := [[1,2,3,4],[0,2,3,5],[0,1,4,5]]
  ((rows[i.val]?.getD [])[j.val]?).getD 0

def typeFivePlaneFeasible (b c : BitVec 7) : Bool :=
  let x := typeFivePlaneVertex b c
  (List.finRange 3).all fun i => (List.finRange 4).any fun j =>
    !(typeFiveLowestEdgeWords b c x (typeFiveOutsideGroups i j)).isSome

end Lemmata.GF128Rank

end

/-! TypeFiveTrianglesQuickCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def typeFiveCachedFirstEdges (q : BitVec 49) (pCache qCache : DirectEdgeCache) : List (BitVec 49) :=
  let rank := matrixRankNative q
  let edges := rankTwoEdgesAtNeighbor rank pCache qCache
  if rank == 6 then edges else edges.filter fun e => matrixRankNative (q ^^^ e) ≤ 4

def typeFiveQuickFirstEdges (p q : BitVec 49) : List (BitVec 49) :=
  typeFiveCachedFirstEdges q (prepareDirectEdges p) (prepareDirectEdges q)

/-- When the second vertex has rank six, calculate the third common-edge
list once and filter it before traversing the second edge. -/
def typeFiveTrianglesQuick (x : Fin 4 → BitVec 7) (common : BitVec 49)
    (allowed : Fin 6 → BitVec 49 → Bool) : List Rank13Triangle :=
  let p0 := typeFiveResidual x common 0
  let p1 := typeFiveResidual x common 1
  let p2 := typeFiveResidual x common 2
  let p3 := typeFiveResidual x common 3
  if matrixRankNative p1 == 6 then
    let cache0 := prepareDirectEdges p0
    let cache1 := prepareDirectEdges p1
    let e01 := (typeFiveCachedFirstEdges p1 cache0 cache1).filter (allowed 0)
    if e01.isEmpty then [] else
    let cache2 := prepareDirectEdges p2
    let e02 := (typeFiveCachedFirstEdges p2 cache0 cache2).filter (allowed 1)
    if e02.isEmpty then [] else
    let e12 := (typeFiveCachedFirstEdges p2 cache1 cache2).filter (allowed 3)
    if e12.isEmpty then [] else
    e01.flatMap fun a =>
      let q := p1 ^^^ a
      let ds := e12.filter fun d =>
        let e := q ^^^ d
        matrixRankTwoExactly e && matrixRankNative (p3 ^^^ e) ≤ 4 && allowed 4 e
      if ds.isEmpty then [] else
      e02.flatMap fun b =>
        let c := p0 ^^^ a ^^^ b
        if matrixRankTwoExactly c && matrixRankNative (p3 ^^^ c) ≤ 4 && allowed 2 c then
          let r := p2 ^^^ b
          ds.filterMap fun d =>
            let e := r ^^^ d
            if matrixRankTwoExactly e && allowed 5 e then some ⟨a,b,d⟩ else none
        else []
  else typeFiveTrianglesFiltered x common allowed

end Lemmata.GF128Rank

end

/-! ProjectedRank14Compute -/

@[expose] public section

namespace Lemmata.GF128Rank

def sortTypeThreeBox {α : Type} (groups : List α) : List α :=
  match groups with
  | [g0,g1,g2,g3,g4,g5,g6] => [g0,g1,g2,g3,g6,g4,g5]
  | _ => groups

def retainSplitHits (atoms : List SearchWord) (hits : List ProjectedHit) : List ProjectedHit :=
  let subsums := spanWords atoms
  hits.filterMap fun hit =>
    match hit.contributions with
    | [] => none
    | v :: vs =>
      if subsums.contains v then some {hit with contributions := vs} else none

/-- Each compatible contribution keeps its field shift. Once these shifts
span at most two dimensions, no refinement can supply three quotient tags. -/
def checkRank14ProjectedHits (fixed : List SearchWord) (hits : List ProjectedHit) :
    SplitBox → Bool
  | [] => checkRank14Census fixed (hits.map ProjectedHit.word)
  | g :: gs =>
    packedRankLETwo (hits.map ProjectedHit.shift) ||
      g.all fun atoms => checkRank14ProjectedHits (fixed ++ atoms) (retainSplitHits atoms hits) gs

def checkRank14ProjectedBox (groups : SplitBox) (field : List (BitVec 7)) : Bool :=
  let shifts := field.map sliceWord
  checkGroupSumComplement groups shifts &&
    (checkProjectedTags groups shifts || checkRank14ProjectedHits [] (projectedHits 2 groups shifts) groups)

def typeThreeProjectedAnchor (a : Rank13Anchor) (field : List (BitVec 7)) : Bool :=
  (typeThreeTriangles a).all fun t => !typeThreeTraceFirst a t ||
    checkRank14ProjectedBox (sortTypeThreeBox (typeThreeGroupBox a t)) field

abbrev GroupKey := Nat × SearchWord
abbrev PreparedGroup := List (List SearchWord) × ProjectionSpace

def prepareGroup (key : GroupKey) : PreparedGroup :=
  let splits := unorderedGroupSplittings key.1 key.2
  (splits, projectionSpace splits)

def typeThreeGroupKeys (a : Rank13Anchor) (t : Rank13Triangle) : List GroupKey :=
  List.ofFn fun g : Fin 7 =>
    ((([2, 2, 2, 1, 3, 3, 1] : List Nat)[g.val]?).getD 0, typeThreeGroupWord a t g)

def cacheGroup (cache : Std.HashMap GroupKey PreparedGroup) (key : GroupKey) :
    Std.HashMap GroupKey PreparedGroup :=
  if cache.contains key then cache else cache.insert key (prepareGroup key)

def getPreparedGroup (cache : Std.HashMap GroupKey PreparedGroup) (key : GroupKey) : PreparedGroup :=
  match cache[key]? with
  | none => prepareGroup key
  | some group => group

private theorem cacheGroup_sound (cache : Std.HashMap GroupKey PreparedGroup)
    (h : ∀ key v, cache[key]? = some v → v = prepareGroup key) (key : GroupKey) :
    ∀ q v, (cacheGroup cache key)[q]? = some v → v = prepareGroup q := by
  intro q v hv
  unfold cacheGroup at hv
  split at hv
  · exact h _ _ hv
  · rw [Std.HashMap.getElem?_insert] at hv
    split at hv
    · rename_i he
      obtain rfl := beq_iff_eq.mp he
      exact (Option.some.inj hv).symm
    · exact h _ _ hv

private theorem foldCache_sound (keys : List GroupKey) (cache : Std.HashMap GroupKey PreparedGroup)
    (h : ∀ key v, cache[key]? = some v → v = prepareGroup key) :
    ∀ q v, (keys.foldl cacheGroup cache)[q]? = some v → v = prepareGroup q := by
  induction keys generalizing cache with
  | nil => exact h
  | cons key keys ih => exact ih _ (cacheGroup_sound _ h key)

private theorem getPreparedGroup_eq (cache : Std.HashMap GroupKey PreparedGroup)
    (h : ∀ key v, cache[key]? = some v → v = prepareGroup key)
    (key : GroupKey) : getPreparedGroup cache key = prepareGroup key := by
  unfold getPreparedGroup
  split
  · rfl
  · exact h _ _ (by assumption)

def checkPreparedRank14Box (groups : List PreparedGroup) (shifts : List SearchWord) : Bool :=
  let splits := groups.map Prod.fst
  checkGroupSumComplement splits shifts &&
    (let steps := prepareCompletionPlan 2 (groups.map Prod.snd) [] []
     checkProjectedTagsWith splits shifts steps ||
      checkRank14ProjectedHits [] (projectedHitsWith 2 steps shifts) splits)

private theorem checkPreparedRank14Box_eq (keys : List GroupKey) (field : List (BitVec 7)) :
    checkPreparedRank14Box (keys.map prepareGroup) (field.map sliceWord) =
      checkRank14ProjectedBox (keys.map fun (rank,w) => unorderedGroupSplittings rank w) field := by
  simp only [checkPreparedRank14Box,checkRank14ProjectedBox,checkProjectedTags,projectedHits,
    List.map_map,Function.comp_def,prepareGroup]

/-- The same grouped operator can occur in many triangles at an anchor.
Share its splits and projection data, and build one search plan per box. -/
def checkRank14KeysCached (triangles : List Rank13Triangle)
    (keys : Rank13Triangle → List GroupKey) (field : List (BitVec 7)) : Bool :=
  let cache := (triangles.flatMap keys).foldl cacheGroup ∅
  let shifts := field.map sliceWord
  triangles.all fun t =>
    checkPreparedRank14Box ((keys t).map (getPreparedGroup cache)) shifts

private theorem checkRank14KeysCached_eq (triangles : List Rank13Triangle)
    (keys : Rank13Triangle → List GroupKey) (field : List (BitVec 7)) :
    checkRank14KeysCached triangles keys field = triangles.all (fun t =>
      checkRank14ProjectedBox ((keys t).map fun (rank,w) => unorderedGroupSplittings rank w) field) := by
  let cache := (triangles.flatMap keys).foldl cacheGroup ∅
  have hc : ∀ key, getPreparedGroup cache key = prepareGroup key :=
    getPreparedGroup_eq _ (foldCache_sound _ _ (by simp))
  unfold checkRank14KeysCached
  refine List.all_congr rfl ?_
  intro t
  change checkPreparedRank14Box ((keys t).map (getPreparedGroup cache)) (field.map sliceWord) = _
  rw [show (getPreparedGroup cache) = prepareGroup from funext hc, checkPreparedRank14Box_eq]

def typeThreeProjectedAnchorCached (a : Rank13Anchor) (field : List (BitVec 7)) : Bool :=
  checkRank14KeysCached ((typeThreeTriangles a).filter (typeThreeTraceFirst a))
    (fun t => sortTypeThreeBox (typeThreeGroupKeys a t)) field

@[csimp] theorem typeThreeProjectedAnchor_cache :
    @typeThreeProjectedAnchor = @typeThreeProjectedAnchorCached := by
  funext a field
  unfold typeThreeProjectedAnchor typeThreeProjectedAnchorCached
  simp only [checkRank14KeysCached_eq, List.all_filter]
  refine List.all_congr rfl ?_
  intro t
  cases typeThreeTraceFirst a t <;> rfl

def typeThreeProjectedPlane (vertices : List (BitVec 7)) : Bool :=
  let field := rank14FieldShifts vertices
  (typeThreeAnchors vertices).all fun a => typeThreeProjectedAnchor a field

def typeFiveProjectedAnchor (vertices : List (BitVec 7)) (r f g : BitVec 7)
    (field : List (BitVec 7)) (filters : EdgeFilterCache) : Bool :=
  let common := typeFiveCommonWord r f g
  if !typeFiveTraceFirst r f g then true else
  let x := typeFiveOrderedVertex vertices common
  if matrixRankTwoExactly common && rankSixVertex common (x 0) then
    let data := edgeFilterFromCache vertices filters x
    (typeFiveTrianglesQuick x common (typeFiveAllowedFrom data)).all fun t =>
      checkRank14ProjectedBox (typeFiveGroupBox x common t) field
  else true

def typeFiveProjectedAnchorCached (vertices : List (BitVec 7)) (r f g : BitVec 7)
    (field : List (BitVec 7)) (filters : EdgeFilterCache) : Bool :=
  let common := typeFiveCommonWord r f g
  if !typeFiveTraceFirst r f g then true else
  let x := typeFiveOrderedVertex vertices common
  if matrixRankTwoExactly common && rankSixVertex common (x 0) then
    let data := edgeFilterFromCache vertices filters x
    checkRank14KeysCached (typeFiveTrianglesQuick x common (typeFiveAllowedFrom data))
      (fun t => List.ofFn fun i : Fin 7 => (2, typeFiveGroupWord x common t i)) field
  else true

@[csimp] theorem typeFiveProjectedAnchor_cache :
    @typeFiveProjectedAnchor = @typeFiveProjectedAnchorCached := by
  funext vertices r f g field filters
  simp only [typeFiveProjectedAnchor, typeFiveProjectedAnchorCached, checkRank14KeysCached_eq,
    List.map_ofFn, typeFiveGroupBox, Function.comp_def]

def typeFiveProjectedPlane (vertices : List (BitVec 7)) : Bool :=
  if typeFivePlaneFeasible (vertices[1]?.getD 0) (vertices[2]?.getD 0) then
    let field := rank14FieldShifts vertices
    let filters := cacheEdgeFilters vertices
    imagePlaneRepresentatives.all fun r =>
      allFieldWords.all fun f =>
        (typeFiveSecondForms vertices r f).all fun g => typeFiveProjectedAnchor vertices r f g field filters
  else true

end Lemmata.GF128Rank

end

/-! Rank13LineGraphCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- In the trie of ordered pairs, fix the low bits and retain the high bits. -/
def WordTrie.atPrefix {n : Nat} : (k : Nat) → WordTrie (n + k) → Nat → WordTrie n
  | 0, t, _ => t
  | _ + 1, .empty, _ => .empty
  | k + 1, .branch a b, x =>
    if x % 2 = 0 then a.atPrefix k (x / 2) else b.atPrefix k (x / 2)

def linePairKey (a b : BitVec 49) : BitVec 98 := b ++ a

/-- An ordered pair comes from a nonzero three-term relation in the
quotient by the slice space. -/
def rank13LinePairs (seed : List (BitVec 49)) (w : BitVec 49) : List (BitVec 98) :=
  let pivots := buildEchelon (addPackedSlices seed)
  (packedRankThreeFactors w).map fun (a,b,_) =>
    linePairKey (reduceEchelon pivots a) (reduceEchelon pivots b)

def checkRank13LinePairs (seed low : List (BitVec 49)) (pairs : List (BitVec 98)) : Bool :=
  let t := WordTrie.fromList pairs
  low.all fun w => (rank13LinePairs seed w).all fun p => t.contains p.toNat

def validFanoBasis (a b c : BitVec 49) : Bool :=
  a != 0 && b != 0 && c != 0 && a != b && a != c && b != c && a ^^^ b != c

def fanoLinePairs (a b c : BitVec 49) : List (BitVec 98) :=
  [linePairKey a b, linePairKey a c, linePairKey a (b ^^^ c), linePairKey b c,
    linePairKey b (a ^^^ c), linePairKey c (a ^^^ b), linePairKey (a ^^^ b) (a ^^^ c)]

/-- The first two lines of each plane have a common first point.
The trie enumerates the second line only through that point. -/
def checkNoFanoPlane (pairs : List (BitVec 98)) : Bool :=
  let trie := WordTrie.fromList pairs
  trie.words.all fun ab =>
    let a := BitVec.ofNat 49 ab
    let b := BitVec.ofNat 49 (ab / 2 ^ 49)
    (trie.atPrefix 49 a.toNat).words.all fun c =>
      let c := BitVec.ofNat 49 c
      !(validFanoBasis a b c && (fanoLinePairs a b c).all fun p => trie.contains p.toNat)

end Lemmata.GF128Rank

end

/-! RelationMasksCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Sorted multisets of nonzero projection masks. -/
def sortedProjectionWords : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | length + 1, lower =>
    (List.range' lower (8 - lower)).flatMap fun head =>
      (sortedProjectionWords length head).map (List.cons head)

def relationMasks (columns : List (BitVec 3)) (weight : Nat) : List (BitVec 7) :=
  (List.ofFn fun i : Fin 128 => (⟨i⟩ : BitVec 7)).filter fun w =>
    let bits := List.ofFn (fun j : Fin 7 => w.getLsbD j.val)
    bits.count true == weight &&
      (xorOfFn fun j : Fin 7 => if w.getLsbD j.val then columns[j.val]?.getD 0 else 0) == 0

def checkRepeatedProjectionCounts (columns : List (BitVec 3)) : Bool :=
  let n₂ := (relationMasks columns 2).length
  let n₃ := (relationMasks columns 3).length
  (n₂ != 1 || decide (6 ≤ n₃)) && (n₂ != 2 || decide (4 ≤ n₃))

def repeatedProjectionShard (a : Nat) : Bool :=
  (sortedProjectionWords 6 a).all fun rest =>
    checkRepeatedProjectionCounts ((a :: rest).map (BitVec.ofNat 3))

end Lemmata.GF128Rank

end

/-! Rank13CensusCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def rank13CensusTags (seed low : List (BitVec 49)) (r : Nat) : List (BitVec 49) :=
  (censusTags seed (low.filter (packedSmallRank r))).eraseDups

/-- Fixed-length sublists, accumulating the results without repeated appends. -/
def tagSublistsAux {α β : Type} : Nat → List α → (List α → β) → List β → List β
  | 0, _, f, rest => f [] :: rest
  | _ + 1, [], _, rest => rest
  | k + 1, a :: as, f, rest => tagSublistsAux (k + 1) as f
    (tagSublistsAux k as (f ∘ List.cons a) rest)

def tagSublists {α : Type} (length : Nat) (xs : List α) : List (List α) :=
  tagSublistsAux length xs id []

/-- An odd zero-sum subset precludes a linear functional that is one
on all seven classes. Appending a low bit records the parity. -/
def checkNoAffineSeven (tags : List (BitVec 49)) : Bool :=
  (tagSublists 7 tags).all fun xs =>
    (spanWords (xs.map (· ++ 1#1))).contains 1#50

/-- Dimensions alone discard all repeated cases except the single-pair
case, which additionally tests the relation among four triples. -/
def permitsOnePair {n : Nat} (t : BitVec n) (tags : List (BitVec n)) : Bool :=
  tags.any fun a => tags.contains (a ^^^ t) &&
    tags.any fun b => tags.contains (b ^^^ t) &&
      tags.any fun x =>
        let y := a ^^^ b ^^^ x
        [y, y ^^^ t].any fun v => tags.contains v &&
          decide ([t, a, a ^^^ t, b, b ^^^ t, x, v].Nodup)

def onePairProjectionTest (columns : List (BitVec 3)) : Bool :=
  match relationMasks columns 2 with
  | [t] => permitsOnePair t (relationMasks columns 3)
  | _ => true

def onePairProjectionShard (a : Nat) : Bool :=
  (sortedProjectionWords 6 a).all fun rest =>
    onePairProjectionTest ((a :: rest).map (BitVec.ofNat 3))

def checkNoRepeatedRank13 (pairs triples : List (BitVec 49)) : Bool :=
  match pairs with
  | [] => true
  | [t] => triples.length < 7 || !permitsOnePair t triples
  | [_, _] => triples.length < 6
  | _ => false

def checkRank13Census (seed census : List (BitVec 49)) : Bool :=
  let low := filterSplitCensus seed census
  let pairs := rank13CensusTags seed low 2
  let triples := rank13CensusTags seed low 3
  checkNoRepeatedRank13 pairs triples &&
    (checkNoAffineSeven triples ||
      (pairs.isEmpty &&
        checkNoFanoPlane (low.flatMap (rank13LinePairs seed))))

end Lemmata.GF128Rank

end

/-! Rank13BoxesCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Canonically order the two atoms of a rank-two splitting. -/
def orderedPair (a b : BitVec 49) : List (BitVec 49) :=
  if a.toNat ≤ b.toNat then [a, b] else [b, a]

def edgeSplits (w : BitVec 49) : List (List (BitVec 49)) :=
  ((packedRankTwoFactors w).map fun p => orderedPair p.1 p.2).eraseDups

def rank13SplitBox (anchor : Rank13Anchor) (tri : Rank13Triangle) : SplitBox :=
  (tri.edges anchor).map edgeSplits ++ [[[packedAtom 1 anchor.common]]]

end Lemmata.GF128Rank

end

/-! TracePeerCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- A trace peer is compared on all six edges in the same anchor order. -/
def checkTracePeer (a : Rank13Anchor) (t s : Rank13Triangle) : Bool :=
  traceCovectorInv a.common != 0 && (t.edges a).map (traceExchangeWord a.common) == s.edges a

end Lemmata.GF128Rank

end

/-! ProjectedRank13Compute -/

@[expose] public section

namespace Lemmata.GF128Rank

def rank13TrianglesHash (x : Rank13Anchor) : List Rank13Triangle :=
  let edge a b := Std.HashSet.ofList (commonRankTwoEdges a b x.common)
  let c01 := (edge x.x0 x.x1).toList
  let c02 := (edge x.x0 x.x2).toList
  let c12 := (edge x.x1 x.x2).toList
  let c03 := edge x.x0 x.x3
  let c13 := edge x.x1 x.x3
  let c23 := edge x.x2 x.x3
  let r0 := residualWord x.x0 x.common
  let r1 := residualWord x.x1 x.common
  let r2 := residualWord x.x2 x.common
  c01.flatMap fun a =>
    let q0 := r0 ^^^ a
    let q1 := r1 ^^^ a
    c02.flatMap fun b =>
      if c03.contains (q0 ^^^ b) then
        let q2 := r2 ^^^ b
        c12.filterMap fun d =>
          if c13.contains (q1 ^^^ d) && c23.contains (q2 ^^^ d) then some ⟨a,b,d⟩ else none
      else []

def normalizeRank13Triangle (a : Rank13Anchor) (t : Rank13Triangle) : Rank13Triangle :=
  let s := t.traceExchanged a.common
  if s.orderKey < t.orderKey && checkTracePeer a t s then s else t

def rank13ProjectedTriangles (a : Rank13Anchor) : List Rank13Triangle :=
  ((rank13TrianglesHash a).map (normalizeRank13Triangle a)).eraseDups

def checkRank13ProjectedSplits (fixed : List SearchWord) (hits : List ProjectedHit) :
    SplitBox → Bool
  | [] => checkRank13Census fixed (hits.map ProjectedHit.word)
  | g :: gs =>
    g.all fun atoms => checkRank13ProjectedSplits (fixed ++ atoms) (retainSplitHits atoms hits) gs

def checkRank13ProjectedBox (a : Rank13Anchor) (t : Rank13Triangle) : Bool :=
  let groups := rank13SplitBox a t
  let shifts := (rank14FieldShifts [a.x0,a.x1,a.x2,a.x3]).map sliceWord
  let hits := projectedHits 3 groups shifts
  checkGroupSumComplement groups shifts &&
    hits.all (fun h => !packedSmallRank 1 h.word) &&
    checkRank13ProjectedSplits [] hits groups

def checkRank13ProjectedAnchor (a : Rank13Anchor) : Bool :=
  (rank13ProjectedTriangles a).all (checkRank13ProjectedBox a)

end Lemmata.GF128Rank

end

/-! ClosedChecks.PlanesCompute -/

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks

inductive PlaneShape
  | thirteen
  | three
  | five
  deriving BEq, ReflBEq, LawfulBEq

abbrev PlaneTask := PlaneShape × Nat

def PlaneTask.check (task : PlaneTask) : Bool :=
  match anchorRecords[task.2]? with
  | none => false
  | some ((b,c), rows) =>
    match task.1 with
    | .thirteen => rows.all checkRank13ProjectedAnchor
    | .three => typeThreeProjectedPlane [1,b,c,1 ^^^ b ^^^ c]
    | .five => typeFiveProjectedPlane [1,b,c,1 ^^^ b ^^^ c]

end Lemmata.GF128Rank.ClosedChecks

end
