module

public import Lemmata.GF128Rank.RowBatchCompute
public import Lemmata.GF128Rank.FastRankTwoCompute
public import Lemmata.GF128Rank.MatrixRankNativeCompute

@[expose] public section

namespace Lemmata.GF128Rank

structure ActiveSearchStep where
  choices : List (Nat × SearchWord)
  tests : List (UInt64 × List PrefixBlock)
  completions : List (UInt64 × LastGroupBatch)
  small : Bool

structure CompletionPlanStep where
  step : SearchStep
  completions : List LastGroupBatch
  small : Bool

def prepareCompletionPlan (budget : Nat) :
    List ProjectionSpace → List (List SearchWord) → List SearchProjection → List CompletionPlanStep
  | [], _, _ => []
  | g :: gs, preceding, omitted =>
    let projections := searchProjections ((g :: gs).map Prod.fst) ((g :: gs).map Prod.snd)
    let tests := (projections.filter fun p => !(omitted.contains p)).map fun p => prepareProjection p preceding
    let completions := if budget == 2 then prepareCompletions g gs preceding else []
    ⟨⟨g.1.zipIdx.map Prod.swap, tests⟩, completions, decide (g.1.length ≤ 8)⟩ ::
      prepareCompletionPlan budget gs (g.1 :: preceding) (completions.map fun b => b.projection.projection)

/-- The projections used for the next step are also the candidates for
batching completions at the present step. Compute them only once. -/
def prepareCompletionPlanWith (budget : Nat) :
    List ProjectionSpace → List (List SearchWord) → List SearchProjection →
      List SearchProjection → List CompletionPlanStep
  | [], _, _, _ => []
  | g :: gs, preceding, omitted, current =>
    let next := searchProjections (gs.map Prod.fst) (gs.map Prod.snd)
    let tests := (current.filter fun p => !(omitted.contains p)).map fun p => prepareProjection p preceding
    let completions := if budget == 2 then prepareCompletionsWith g gs preceding next else []
    ⟨⟨g.1.zipIdx.map Prod.swap, tests⟩, completions, decide (g.1.length ≤ 8)⟩ ::
      prepareCompletionPlanWith budget gs (g.1 :: preceding)
        (completions.map fun b => b.projection.projection) next

def prepareCompletionPlanShared (budget : Nat) (groups : List ProjectionSpace)
    (preceding : List (List SearchWord)) (omitted : List SearchProjection) : List CompletionPlanStep :=
  prepareCompletionPlanWith budget groups preceding omitted
    (searchProjections (groups.map Prod.fst) (groups.map Prod.snd))

@[csimp] theorem prepareCompletionPlan_share :
    @prepareCompletionPlan = @prepareCompletionPlanShared := by
  funext budget groups preceding omitted
  induction groups generalizing preceding omitted with
  | nil => rfl
  | cons g gs ih =>
    simp only [prepareCompletionPlan, prepareCompletionPlanShared, prepareCompletionPlanWith,
      prepareCompletions]
    congr 1
    exact ih _ _

def activateSearch (steps : List CompletionPlanStep) (f : SearchWord) : List ActiveSearchStep :=
  steps.map fun step => {
    choices := step.step.choices
    tests := step.step.tests.map fun p => (p.projection.run f, p.choices)
    completions := step.completions.map fun batch => (batch.projection.projection.run f, batch)
    small := step.small
  }

def completionChoices (step : ActiveSearchStep) (chosen : List (Nat × SearchWord)) :
    List (Nat × SearchWord) :=
  if step.completions.isEmpty then step.choices else
    let keep := step.completions.foldl (fun keep (start,batch) =>
      keep &&& batch.filter.mask (start ^^^ projectedPrefix batch.projection.choices chosen)) (~~~0)
    step.choices.filter fun p => keep.toBitVec.getLsbD (if step.small then 8 * p.1 + 7 else p.1)

@[inline] def wordMaskHas (w : UInt64) (i : Nat) : Bool :=
  if i < 64 then (w >>> i.toUInt64) &&& 1 != 0 else false

private theorem lowBit_eq (w : UInt64) :
    (w &&& 1 != 0) = w.toBitVec.getLsbD 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq, ← UInt64.toBitVec_inj, UInt64.toBitVec_and]
  change (w.toBitVec &&& 1#64 ≠ 0#64) ↔ _
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases w.toBitVec.getLsbD 0 <;> decide

theorem wordMaskHas_eq (w : UInt64) (i : Nat) :
    wordMaskHas w i = w.toBitVec.getLsbD i := by
  unfold wordMaskHas
  split
  · rename_i hi
    rw [lowBit_eq]
    change (w >>> i.toUInt64).toNat.testBit 0 = w.toNat.testBit i
    have hn : i.toUInt64.toNat = i :=
      UInt64.toNat_ofNat_of_lt' (by change i < 2 ^ 64; omega)
    rw [UInt64.toNat_shiftRight, hn, Nat.mod_eq_of_lt hi, Nat.testBit_shiftRight, Nat.add_zero]
  · rename_i hi
    exact (BitVec.getLsbD_of_ge w.toBitVec i (by omega)).symm

def foldCompletionChoices {α : Type} (step : ActiveSearchStep)
    (chosen : List (Nat × SearchWord)) (visit : α → (Nat × SearchWord) → α) (out : α) : α :=
  if step.completions.isEmpty then step.choices.foldl visit out else
    let keep := step.completions.foldl (fun keep (start,batch) =>
      keep &&& batch.filter.mask (start ^^^ projectedPrefix batch.projection.choices chosen)) (~~~0)
    if keep == 0 then out else
      step.choices.foldl (fun acc p =>
        if wordMaskHas keep (if step.small then 8 * p.1 + 7 else p.1) then visit acc p else acc) out

private theorem foldCompletionChoices_eq {α : Type} (step : ActiveSearchStep)
    (chosen : List (Nat × SearchWord)) (visit : α → (Nat × SearchWord) → α) (out : α) :
    foldCompletionChoices step chosen visit out = (completionChoices step chosen).foldl visit out := by
  unfold foldCompletionChoices completionChoices
  split
  · rfl
  · dsimp only
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
      simp only [UInt64.toBitVec_zero, BitVec.getLsbD_zero, List.foldl_filter, Bool.false_eq_true, ite_false]
      have hid (xs : List (Nat × SearchWord)) : xs.foldl (fun (acc : α) _ => acc) out = out := by
        induction xs with
        | nil => rfl
        | cons p xs ih => exact ih
      exact (hid step.choices).symm
    · rw [List.foldl_filter]
      simp only [wordMaskHas_eq]

/-- A low-rank word, its field shift, and the group contributions that
produce it. Contributions are kept in group order for split refinement. -/
structure ProjectedHit where
  word : SearchWord
  shift : SearchWord
  contributions : List SearchWord

/-- Scan a shared census with rank-nonincreasing prefix tests. -/
def searchSmallRank (budget : Nat) (w : SearchWord) : Bool :=
  if budget == 2 then packedRankTwoFast w
  else if budget == 3 then packedRankThreeFast w
  else packedSmallRank budget w

@[inline] def searchWordRank (budget : Nat) (word : UInt64) : Bool :=
  if budget == 2 then matrixRankTwoWord (word &&& 0x1FFFFFFFFFFFF)
  else searchSmallRank budget (ofMatrixWord word)

def searchLowRank (budget : Nat) (f : SearchWord) : List ActiveSearchStep →
    List (Nat × SearchWord) → UInt64 → List ProjectedHit
  | [], chosen, w =>
    if searchWordRank budget w then
      [⟨ofMatrixWord w, f, (chosen.map Prod.snd).reverse⟩]
    else []
  | step :: steps, chosen, w =>
    if step.tests.all (fun (start, choices) =>
        searchWordRank budget (start ^^^ projectedPrefix choices chosen)) then
      (completionChoices step chosen).flatMap fun p => searchLowRank budget f steps (p :: chosen) (w ^^^ matrixWord p.2)
    else []

/-- Carry one output list through the whole depth-first traversal. Failed
branches return it unchanged, and only successful leaves allocate a hit. -/
def searchLowRankInto (budget : Nat) (f : SearchWord) : List ActiveSearchStep →
    List (Nat × SearchWord) → UInt64 → List ProjectedHit → List ProjectedHit
  | [], chosen, w, out =>
    if searchWordRank budget w then
      ⟨ofMatrixWord w, f, (chosen.map Prod.snd).reverse⟩ :: out
    else out
  | step :: steps, chosen, w, out =>
    if step.tests.all (fun (start, choices) =>
        searchWordRank budget (start ^^^ projectedPrefix choices chosen)) then
      foldCompletionChoices step chosen (fun acc p =>
        searchLowRankInto budget f steps (p :: chosen) (w ^^^ matrixWord p.2) acc) out
    else out

private theorem foldl_reverse_flatMap {α β : Type} (f : α → List β) (xs : List α) (out : List β) :
    xs.foldl (fun acc x => (f x).reverse ++ acc) out = (xs.flatMap f).reverse ++ out := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => simp [ih, List.append_assoc]

theorem searchLowRankInto_eq (budget : Nat) (f : SearchWord) (steps : List ActiveSearchStep)
    (chosen : List (Nat × SearchWord)) (w : UInt64) (out : List ProjectedHit) :
    searchLowRankInto budget f steps chosen w out =
      (searchLowRank budget f steps chosen w).reverse ++ out := by
  induction steps generalizing chosen w out with
  | nil =>
    simp only [searchLowRankInto, searchLowRank]
    split <;> rfl
  | cons step steps ih =>
    simp only [searchLowRankInto, searchLowRank]
    split
    · simp only [foldCompletionChoices_eq, ih, foldl_reverse_flatMap]
    · rfl

def searchLowRankAccumulated (budget : Nat) (f : SearchWord) (steps : List ActiveSearchStep)
    (chosen : List (Nat × SearchWord)) (w : UInt64) : List ProjectedHit :=
  (searchLowRankInto budget f steps chosen w []).reverse

@[csimp] theorem searchLowRank_accumulate : @searchLowRank = @searchLowRankAccumulated := by
  funext budget f steps chosen w
  simp [searchLowRankAccumulated, searchLowRankInto_eq]


def projectedHits (budget : Nat) (groups : SplitBox) (shifts : List SearchWord) : List ProjectedHit :=
  let spaces := groups.map projectionSpace
  let steps := prepareCompletionPlan budget spaces [] []
  (spanWords shifts).flatMap fun f =>
    if f == 0 then [] else searchLowRank budget f (activateSearch steps f) [] (matrixWord f)

end Lemmata.GF128Rank
