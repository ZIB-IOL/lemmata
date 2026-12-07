module

public import Lemmata.GF128Rank.ProjectedSearchCompute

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

/-- Early exclusion by the span of the shifts of all low-rank words.
Only one hit per shift is needed, and shifts in the span can be skipped. -/
def checkProjectedTags (groups : SplitBox) (shifts : List SearchWord) : Bool :=
  let steps := prepareCompletionPlan 2 (groups.map projectionSpace) [] []
  groups.length ≤ 10 && steps.all (fun step => step.step.choices.all fun p => p.1 < 64) &&
    tagRankAtMostTwo (fun f => anyRankTwo (activateSearch steps f) 1 (matrixWord f))
      ((spanWords shifts).filter (· != 0)) 0 0

end Lemmata.GF128Rank
