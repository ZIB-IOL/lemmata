module

public import Lemmata.GF128Rank.GroupExclusionCompute
public import Lemmata.GF128Rank.Rank13LineGraphCompute
public import Lemmata.GF128Rank.RelationMasksCompute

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
