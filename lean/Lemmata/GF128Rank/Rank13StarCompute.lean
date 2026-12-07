module

public import Lemmata.GF128Rank.EdgeCompute
public import Lemmata.GF128Rank.WordTrie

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
