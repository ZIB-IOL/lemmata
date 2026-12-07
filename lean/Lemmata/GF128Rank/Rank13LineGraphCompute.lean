module

public import Lemmata.GF128Rank.PackedOperators
public import Lemmata.GF128Rank.RankThreeFactorsCompute
public import Lemmata.GF128Rank.WordTrie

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
