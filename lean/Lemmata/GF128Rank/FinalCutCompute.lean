module

public import Lemmata.GF128Rank.Residual13Compute
public import Init.Data.UInt.Bitwise

@[expose] public section

namespace Lemmata.GF128Rank

/-- The mask of a column on a three-dimensional message subspace. -/
def cutColumnMask (x y z a : BitVec 7) : Nat :=
  labelCount (codeDot x a) false + 2 * labelCount (codeDot y a) false + 4 * labelCount (codeDot z a) false

def packedCutCounts (columns : List (BitVec 7)) (x y z : BitVec 7) : List Nat :=
  let masks := columns.map (cutColumnMask x y z)
  (List.range' 1 7).map masks.count

def sortSmallCounts (xs : List Nat) : List Nat := (sortMasks (xs.map (BitVec.ofNat 5))).map BitVec.toNat

structure CutWitness where
  x : BitVec 7
  y : BitVec 7
  z : BitVec 7

/-- Exact test of the three allowed profiles for a proposed cut witness. -/
def checkCutWitness (columns : List (BitVec 7)) (cut : CutWitness) : Bool :=
  let counts := packedCutCounts columns cut.x cut.y cut.z
  cut.x != 0 && cut.y != 0 && cut.x != cut.y && !inSpanTwo cut.x cut.y cut.z &&
    (counts.sum ≤ 13 || (counts.sum == 14 &&
      (sortSmallCounts counts == [1, 1, 2, 2, 2, 3, 3] || counts == [2, 2, 2, 2, 2, 2, 2])))

structure ResidualLine where
  x : BitVec 6
  y : BitVec 6
  hasTwoTight : Bool

def residualLines (cols : List (BitVec 6)) : List ResidualLine :=
  let weights := (maskWords 6).map (codeWordWeight cols)
  (maskWords 6).flatMap fun x => (maskWords 6).filterMap fun y =>
    if x == 0 || !(x.toNat < y.toNat) || (x ^^^ y).toNat < y.toNat then none
    else
      let a := weights[x.toNat]?.getD 0
      let b := weights[y.toNat]?.getD 0
      let c := weights[(x ^^^ y).toNat]?.getD 0
      if a + b + c == 14 then some ⟨x, y, labelCount (a == 4) (b == 4) + (if c == 4 then 1 else 0) == 2⟩
      else none

def checkAnchoredPattern (line : ResidualLine) (labels : List (BitVec 6)) : Bool :=
  let inside := labels.map fun a => labelCount (codeDot line.x a) false + 2 * labelCount (codeDot line.y a) false
  let counts := sortSmallCounts ((List.range 4).map inside.count)
  if line.hasTwoTight then counts == [0, 1, 3, 3] || counts == [1, 1, 2, 3]
  else counts == [0, 2, 2, 3] || counts == [1, 2, 2, 2]

/-- Parallel binary counters for the evaluations of the 64 messages. -/
structure EvalCounts where
  one : BitVec 64
  two : BitVec 64
  four : BitVec 64

def EvalCounts.increase (c : EvalCounts) (mask : BitVec 64) : EvalCounts :=
  ⟨c.one ^^^ mask, c.two ^^^ (c.one &&& mask), c.four ^^^ (c.one &&& c.two &&& mask)⟩

def EvalCounts.enough (c : EvalCounts) (needOne needTwo needThree : BitVec 64) (left : Nat) : Bool :=
  (3 ≤ left || (([needOne, needTwo, needThree] : List (BitVec 64))[left]?.getD 0 &&&
      ~~~(c.one ||| c.two ||| c.four)) == 0) &&
  (2 ≤ left || (([needTwo, needThree] : List (BitVec 64))[left]?.getD 0 &&& ~~~(c.two ||| c.four)) == 0) &&
  (1 ≤ left || (needThree &&& ~~~(c.four ||| (c.one &&& c.two))) == 0)

/-- Capacity checks on both the one and zero evaluations. -/
def ResidualNeeds := BitVec 64 × BitVec 64 × BitVec 64

def makeResidualNeeds (residual : List (BitVec 6)) : ResidualNeeds :=
  let table := (maskWords 6).map (codeWordWeight residual)
  let need (k : Nat) : BitVec 64 := packBits fun j : Fin 64 =>
    j.val != 0 && (table[j.val]?.getD 0 + k ≤ 7)
  (need 1, need 2, need 3)

def labelEvaluations (label : BitVec 6) : BitVec 64 :=
  (evaluatingForms (label.setWidth 7)).setWidth 64

/-- The same short list of proposed cuts is tried at every leaf of a residual.
Acceptance still checks the exact profile against the actual lifted columns. -/
def checkFinalLiftLeaf (residual : List (BitVec 6)) (lines : List ResidualLine)
    (cuts : List CutWitness) (labels : List (BitVec 6)) : Bool :=
  !(lines.all (fun line => checkAnchoredPattern line (0 :: labels))) ||
    let columns := liftColumns residual labels
    cuts.any (checkCutWitness columns)

def checkFinalLiftSearch (residual : List (BitVec 6)) (lines : List ResidualLine)
    (need : ResidualNeeds) (cuts : List CutWitness) :
    Nat → Nat → EvalCounts → EvalCounts → List (BitVec 6) → Bool
  | left, least, ones, zeros, labels =>
    if ones.enough need.1 need.2.1 need.2.2 left && zeros.enough need.1 need.2.1 need.2.2 left then
      match left with
      | 0 => checkFinalLiftLeaf residual lines cuts labels.reverse
      | n + 1 => (List.range' least (64 - least)).all fun a =>
          let x := BitVec.ofNat 6 a
          let mask := labelEvaluations x
          checkFinalLiftSearch residual lines need cuts n a (ones.increase mask)
            (zeros.increase (~~~mask)) (x :: labels)
    else true

/-- Keep each collection of 64 simultaneous counters in three machine words. -/
structure EvalWords where
  one : UInt64
  two : UInt64
  four : UInt64

def EvalCounts.words (c : EvalCounts) : EvalWords :=
  ⟨UInt64.ofBitVec c.one, UInt64.ofBitVec c.two, UInt64.ofBitVec c.four⟩

@[inline] def EvalWords.increase (c : EvalWords) (mask : UInt64) : EvalWords :=
  ⟨c.one ^^^ mask, c.two ^^^ (c.one &&& mask), c.four ^^^ (c.one &&& c.two &&& mask)⟩

@[inline] def EvalWords.enough (c : EvalWords) (needOne needTwo needThree : UInt64) (left : Nat) : Bool :=
  match left with
  | 0 => (needOne &&& ~~~(c.one ||| c.two ||| c.four)) == 0 &&
      (needTwo &&& ~~~(c.two ||| c.four)) == 0 &&
      (needThree &&& ~~~(c.four ||| (c.one &&& c.two))) == 0
  | 1 => (needTwo &&& ~~~(c.one ||| c.two ||| c.four)) == 0 &&
      (needThree &&& ~~~(c.two ||| c.four)) == 0
  | 2 => (needThree &&& ~~~(c.one ||| c.two ||| c.four)) == 0
  | _ => true

private theorem evalWords_increase (c : EvalCounts) (mask : BitVec 64) :
    c.words.increase (UInt64.ofBitVec mask) = (c.increase mask).words := by
  rfl

private theorem evalWords_enough (c : EvalCounts) (a b d : BitVec 64) (left : Nat) :
    c.words.enough (UInt64.ofBitVec a) (UInt64.ofBitVec b) (UInt64.ofBitVec d) left =
      c.enough a b d left := by
  apply Bool.eq_iff_iff.mpr
  match left with
  | 0 | 1 | 2 =>
    simp [EvalCounts.words,EvalCounts.enough, EvalWords.enough, beq_iff_eq, ← UInt64.toBitVec_inj]
  | left + 3 => simp [EvalCounts.enough, EvalWords.enough]

def labelEvaluationWords : Array UInt64 :=
  Array.ofFn fun a : Fin 64 => UInt64.ofBitVec (labelEvaluations ⟨a⟩)

@[inline] def labelEvaluationWord (a : BitVec 6) : UInt64 :=
  labelEvaluationWords[a.toNat]!

private theorem labelEvaluationWord_eq (a : BitVec 6) :
    labelEvaluationWord a = UInt64.ofBitVec (labelEvaluations a) := by
  simp [labelEvaluationWord,labelEvaluationWords,getElem!_pos, a.isLt]

def labelCandidateLists : Array (List Nat) :=
  Array.ofFn fun i : Fin 65 => List.range' i.val (64 - i.val)

@[inline] def labelCandidates (i : Nat) : List Nat :=
  labelCandidateLists[i]?.getD []

private theorem labelCandidates_eq (i : Nat) : labelCandidates i = List.range' i (64 - i) := by
  by_cases hi : i < 65
  · simp [labelCandidates,labelCandidateLists,getElem?_pos,hi]
  · have he : 64 - i = 0 := by omega
    simp [labelCandidates,labelCandidateLists,getElem?_neg,hi,he]

def checkFinalLiftSearchWords (residual : List (BitVec 6)) (lines : List ResidualLine)
    (needOne needTwo needThree : UInt64) (cuts : List CutWitness) :
    Nat → Nat → EvalWords → EvalWords → List (BitVec 6) → Bool
  | left, least, ones, zeros, labels =>
    if ones.enough needOne needTwo needThree left && zeros.enough needOne needTwo needThree left then
      match left with
      | 0 => checkFinalLiftLeaf residual lines cuts labels.reverse
      | n + 1 => (labelCandidates least).all fun a =>
          let x := BitVec.ofNat 6 a
          let mask := labelEvaluationWord x
          checkFinalLiftSearchWords residual lines needOne needTwo needThree cuts n a
            (ones.increase mask) (zeros.increase (~~~mask)) (x :: labels)
    else true

private theorem checkFinalLiftSearchWords_eq (residual : List (BitVec 6)) (lines : List ResidualLine)
    (need : ResidualNeeds) (cuts : List CutWitness) (left least : Nat)
    (ones zeros : EvalCounts) (labels : List (BitVec 6)) :
    checkFinalLiftSearchWords residual lines (UInt64.ofBitVec need.1) (UInt64.ofBitVec need.2.1)
      (UInt64.ofBitVec need.2.2) cuts left least ones.words zeros.words labels =
    checkFinalLiftSearch residual lines need cuts left least ones zeros labels := by
  induction left generalizing least ones zeros labels with
  | zero =>
    simp only [checkFinalLiftSearchWords,checkFinalLiftSearch,evalWords_enough]
  | succ left ih =>
    simp only [checkFinalLiftSearchWords,checkFinalLiftSearch,evalWords_enough,labelCandidates_eq,
      labelEvaluationWord_eq, evalWords_increase, ← UInt64.ofBitVec_not, ih]

def checkFinalLiftSearchFast (residual : List (BitVec 6)) (lines : List ResidualLine)
    (need : ResidualNeeds) (cuts : List CutWitness) (left least : Nat)
    (ones zeros : EvalCounts) (labels : List (BitVec 6)) : Bool :=
  checkFinalLiftSearchWords residual lines (UInt64.ofBitVec need.1) (UInt64.ofBitVec need.2.1)
    (UInt64.ofBitVec need.2.2) cuts left least ones.words zeros.words labels

@[csimp] theorem checkFinalLiftSearch_words : @checkFinalLiftSearch = @checkFinalLiftSearchFast := by
  funext residual lines need cuts left least ones zeros labels
  exact (checkFinalLiftSearchWords_eq residual lines need cuts left least ones zeros labels).symm

/-- A shard fixes the first free label. The normalized zero pivot is already
counted on the zero axis. -/
def checkFinalLiftShard (residual : List (BitVec 6)) (cuts : List CutWitness) (first : BitVec 6) : Bool :=
  let mask := labelEvaluations first
  let ones : EvalCounts := ⟨mask, 0, 0⟩
  let zeros := (⟨~~~0, 0, 0⟩ : EvalCounts).increase (~~~mask)
  checkFinalLiftSearch residual (residualLines residual) (makeResidualNeeds residual) cuts
    5 first.toNat ones zeros [first]

/-- A residual representative and the cut witnesses checked on its lifts. -/
structure FinalLiftTask where
  residual : List (BitVec 6)
  cuts : List CutWitness

def FinalLiftTask.check (task : FinalLiftTask) : Bool :=
  checkFinalLiftSearch task.residual (residualLines task.residual)
    (makeResidualNeeds task.residual) task.cuts 6 0 ⟨0, 0, 0⟩ ⟨~~~0, 0, 0⟩ []

end Lemmata.GF128Rank
