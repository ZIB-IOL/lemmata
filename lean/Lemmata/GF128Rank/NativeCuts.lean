module

public import Lemmata.GF128Rank.NativeResidualCodes
public import Init.Data.UInt.Bitwise
public import Std.Data.HashMap.Basic

/-! FinalCutCompute -/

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

/-- Propose lifts of residual three-spaces with outside support at most
eleven. A proposed cut is accepted only after checking its actual profile. -/
def shortResidualCuts (residual : List (BitVec 6)) : List CutWitness :=
  let messages := (maskWords 6).drop 1
  let supports := (maskWords 6).map (fun x =>
    residual.zipIdx.foldl (fun (bits : UInt64) (column, i) =>
      if codeDot x column then bits ||| (1 <<< i.toUInt64) else bits) 0)
  let support (x : BitVec 6) := supports[x.toNat]?.getD 0
  let planes := messages.flatMap fun x => messages.flatMap fun y =>
    if !(x < y && y < (x ^^^ y)) then [] else messages.filterMap fun z =>
      if !((x ^^^ y) < z && z < (z ^^^ x) && z < (z ^^^ y) && z < (z ^^^ x ^^^ y)) then none
      else
        let bits := support x ||| support y ||| support z
        let w := (List.range residual.length).countP (fun i => (bits >>> i.toUInt64) &&& 1 != 0)
        if w ≤ 11 then some (w, x, y, z) else none
  let planes := planes.mergeSort fun a b => a.1 ≤ b.1
  planes.flatMap fun (_, x, y, z) =>
    (maskWords 3).map fun q =>
      ⟨liftMask (q.getLsbD 0) x, liftMask (q.getLsbD 1) y, liftMask (q.getLsbD 2) z⟩

/-- A residual representative and the cut witnesses checked on its lifts. -/
structure FinalLiftTask where
  residual : List (BitVec 6)
  cuts : List CutWitness

def FinalLiftTask.check (task : FinalLiftTask) : Bool :=
  checkFinalLiftSearch task.residual (residualLines task.residual)
    (makeResidualNeeds task.residual) task.cuts 6 0 ⟨0, 0, 0⟩ ⟨~~~0, 0, 0⟩ []

end Lemmata.GF128Rank

end

/-! ParityOrbitCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- A supplied parity-check equivalence and its inverse. Each four-bit field
encodes the image of one basis vector. -/
structure ParityOrbitRow where
  tail : List Nat
  index : Nat
  map : BitVec 16
  inverse : BitVec 16

def unpackMaskMap (a : BitVec 16) (i : Fin 4) : BitVec 4 :=
  a.extractLsb' (4 * i.val) 4

def checkParityOrbitRow (reps : List (List Nat)) (row : ParityOrbitRow) : Bool :=
  match reps[row.index]? with
  | none => false
  | some dst => checkColumnEquivalence (parityColumns (row.tail.map (BitVec.ofNat 4)))
      (parityColumns (dst.map (BitVec.ofNat 4))) (unpackMaskMap row.map) (unpackMaskMap row.inverse)

def checkParityOrbitShard (reps : List (List Nat)) (a b : Nat) (rows : List ParityOrbitRow) : Bool :=
  rows.map ParityOrbitRow.tail == (sortedMask 3 16 b).map (fun xs => a :: b :: xs) &&
    rows.all (checkParityOrbitRow reps)

end Lemmata.GF128Rank

end

/-! ParityGenerateCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def mapFour (x : BitVec 16) (y : Nat) : Nat :=
  (if y.testBit 0 then x.toNat &&& 15 else 0) ^^^
  (if y.testBit 1 then (x.toNat >>> 4) &&& 15 else 0) ^^^
  (if y.testBit 2 then (x.toNat >>> 8) &&& 15 else 0) ^^^
  (if y.testBit 3 then (x.toNat >>> 12) &&& 15 else 0)

def invertFour (word : BitVec 16) : BitVec 16 :=
  BitVec.ofNat 16 ((List.range 16).foldl (fun inv x =>
    let y := mapFour word x
    if y == 1 then inv ||| x
    else if y == 2 then inv ||| (x <<< 4)
    else if y == 4 then inv ||| (x <<< 8)
    else if y == 8 then inv ||| (x <<< 12)
    else inv) 0)

def fourMaps : List (BitVec 16 × BitVec 16) :=
  let values := List.range' 1 15
  values.flatMap fun a => values.flatMap fun b =>
    if b == a then [] else
    let ab := a ^^^ b
    values.flatMap fun c =>
      if c == a || c == b || c == ab then [] else
      values.filterMap fun d =>
        if d == a || d == b || d == c || d == ab || d == a ^^^ c || d == b ^^^ c || d == ab ^^^ c
        then none else
          let word := BitVec.ofNat 16 (a ||| (b <<< 4) ||| (c <<< 8) ||| (d <<< 12))
          some (word,invertFour word)

def tailKey (tail : List Nat) : Nat :=
  tail.foldl (fun n x => (n <<< 4) ||| x) 0

def generateParityRows (reps : List (List Nat)) : Std.HashMap Nat ParityOrbitRow :=
  let maps := fourMaps
  reps.zipIdx.foldl (fun rows (rep,i) =>
    let cols := [1,2,4,8] ++ rep
    maps.foldl (fun rows (inverse, forward) =>
      let img := cols.map (mapFour inverse)
      if img.contains 1 && img.contains 2 && img.contains 4 && img.contains 8 then
        let tail := ((((img.erase 1).erase 2).erase 4).erase 8).mergeSort
        let key := tailKey tail
        if rows.contains key then rows
        else rows.insert key ⟨tail,i,forward,inverse⟩
      else rows) rows) (Std.HashMap.emptyWithCapacity 12000)

def checkGeneratedParity (reps : List (List Nat)) : Bool :=
  let rows := generateParityRows reps
  (sortedMask 5 16 1).all fun tail =>
    match rows[tailKey tail]? with
    | none => false
    | some row => row.tail == tail && checkParityOrbitRow reps row

end Lemmata.GF128Rank

end

/-! ResidualCatalogueCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

abbrev ResidualWord := BitVec 6

/-- Count a column's occurrences and its incidences with the minimum-weight
words. These counts guide the search for coordinate maps. -/
structure ResidualProfile where
  colors : Array Nat
  points : List ResidualWord
  signature : List Nat

def residualProfile (columns : List ResidualWord) : ResidualProfile :=
  let words := maskWords 6
  let weights := (words.drop 1).map fun w => (w, codeWordWeight columns w)
  let distance := weights.foldl (fun low (_, w) => min low w) columns.length
  let tight := (weights.filter (fun (_, w) => w == distance)).map Prod.fst
  let count := (words.map columns.count).toArray
  let points := words.filter fun w => w != 0 && count[w.toNat]! != 0
  let colors := points.foldl (fun arr w =>
    arr.set! w.toNat (128 * count[w.toNat]! + (tight.filter (codeDot w ·)).length))
    (Array.replicate 64 0)
  let signature := count[0]! :: (points.map fun w => colors[w.toNat]!).mergeSort
  ⟨colors, points, signature⟩

abbrev ResidualBasisStep := Nat × List Nat

/-- Take independent columns of the source, favoring rarer colors. Each
step records the colors of the new half of the source span. -/
def residualBasis (profile : ResidualProfile) : List ResidualWord × List ResidualBasisStep :=
  let color (w : ResidualWord) : Nat := profile.colors[w.toNat]!
  let key (w : ResidualWord) := (profile.signature.drop 1).count (color w) * 2048 + color w
  let points := profile.points.mergeSort fun a b => key a ≤ key b
  let (span, steps) := points.foldl (fun (span, steps) w =>
    if span.contains w then (span, steps)
    else
      let extra := span.map (· ^^^ w)
      (span ++ extra, (color w, extra.map color) :: steps))
    (([0] : List ResidualWord), ([] : List ResidualBasisStep))
  (span, steps.reverse)

/-- Match a basis one column at a time, checking the color throughout
each newly reached coset. -/
def matchResidualBasis (target : ResidualProfile) :
    List ResidualBasisStep → List ResidualWord → Option (List ResidualWord)
  | [], images => some images
  | (color, required) :: steps, images =>
    target.points.findSome? fun w =>
      if target.colors[w.toNat]! != color || images.contains w then none
      else
        let extra := images.map (· ^^^ w)
        if extra.map (fun v => target.colors[v.toNat]!) == required then
          matchResidualBasis target steps (images ++ extra)
        else none

def residualUnitImages (inputs outputs : List ResidualWord) (i : Fin 6) : ResidualWord :=
  outputs[inputs.idxOf ((1 : ResidualWord) <<< i.val)]?.getD 0

/-- The basis search only proposes a map. Its inverse equations and its
action on the two column multisets are checked explicitly. -/
def checkResidualEquivalence (input output : List ResidualWord) (source target : ResidualProfile)
    (basis : List ResidualWord × List ResidualBasisStep) : Bool :=
  if source.signature != target.signature then false else
  match matchResidualBasis target basis.2 [0] with
  | none => false
  | some images =>
    checkColumnEquivalence input output (residualUnitImages basis.1 images) (residualUnitImages images basis.1)

def checkResidualCoverage (tails : List (List Nat)) (reps : List (List ResidualWord)) : Bool :=
  let profiled := reps.map fun rep => (rep, residualProfile rep)
  tails.all fun values =>
    let tail := fun i : Fin 5 => BitVec.ofNat 4 (values[i.val]?.getD 0)
    (maskWords 5).all fun a =>
      (retainedResidual13 tail a).all fun (b,c) =>
        let columns := normalizeResidual13 tail a b c
        let profile := residualProfile columns
        let basis := residualBasis profile
        profiled.any fun (rep, target) => checkResidualEquivalence columns rep profile target basis

end Lemmata.GF128Rank

end
