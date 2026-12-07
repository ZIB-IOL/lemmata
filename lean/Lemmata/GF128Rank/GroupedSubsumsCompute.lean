module

public import Lemmata.GF128Rank.RankOneCensusCompute
public import Lemmata.GF128Rank.WordTrie

@[expose] public section

namespace Lemmata.GF128Rank

/-- XOR sums choosing one word from each of the listed groups. -/
def xorChoices {n : Nat} : List (List (BitVec n)) → List (BitVec n)
  | [] => [0]
  | xs :: xss => xs.flatMap fun x => (xorChoices xss).map (fun y => x ^^^ y)

/-- Choose one atom splitting per group, preserving the grouping. -/
def chooseSplittings {n : Nat} : List (List (List (BitVec n))) → List (List (List (BitVec n)))
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (chooseSplittings xss).map (List.cons x)

/-- Materialize one side of an XOR matching check as a fixed-width set. -/
def noGroupedSumHit {n : Nat} (targets left right : List (BitVec n)) : Bool :=
  let trie := WordTrie.fromList right
  targets.all fun t => left.all fun l => !trie.contains (t ^^^ l).toNat

/-- Shift each external rank-one word by its possible field tags in the
relaxed quotient. The resulting words would have to be group subsums. -/
def rankOneGroupedTargets (relaxed field : List (BitVec 49)) : List (BitVec 49) :=
  let reducer := buildEchelon relaxed
  let tags := spanWords field
  (rankOneCensus relaxed (addPackedSlices relaxed)).flatMap fun w =>
    tags.filterMap fun v =>
      let candidate := w ^^^ v
      if reduceEchelon reducer candidate == 0 then some candidate else none

def checkGroupedZero (relaxed field left right : List (BitVec 49)) : Bool :=
  noGroupedSumHit (rankOneGroupedTargets relaxed field) left right

end Lemmata.GF128Rank
