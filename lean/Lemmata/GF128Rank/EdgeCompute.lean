module

public import Lemmata.GF128Rank.FieldWordOps

@[expose] public section

namespace Lemmata.GF128Rank

/-- At each packed form index, test the corresponding coordinate bit. -/
def evaluationColumns (i : Fin 7) : BitVec 128 :=
  ([226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840,
    338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] : List (BitVec 128))[i.val]?.getD 0

/-- Bitset of forms that evaluate to one on a word. -/
def evaluatingForms (a : BitVec 7) : BitVec 128 :=
  xorOfFn fun i : Fin 7 => if a.getLsbD i.val then evaluationColumns i else 0

/-- Memoize the small packed lookup while retaining its defining formula for proofs. -/
def evaluatingFormsTable : Array (BitVec 128) :=
  Array.ofFn fun a : Fin 128 => evaluatingForms ⟨a⟩

def evaluatingFormsCached (a : BitVec 7) : BitVec 128 :=
  evaluatingFormsTable[a.toNat]!

@[csimp] theorem evaluatingForms_cache : @evaluatingForms = @evaluatingFormsCached := by
  funext a
  simp [evaluatingFormsCached, evaluatingFormsTable, getElem!_pos, a.isLt]

def equationMask (equation : BitVec 7 × Bool) : BitVec 128 :=
  if equation.2 then evaluatingForms equation.1 else ~~~ (evaluatingForms equation.1)

/-- Intersection of the allowed form sets of a list of linear equations. -/
def allowedForms : List (BitVec 7 × Bool) → BitVec 128
  | [] => ~~~ 0
  | eq :: rest => equationMask eq &&& allowedForms rest

def formsSolving (eqs : List (BitVec 7 × Bool)) : List (BitVec 7) :=
  (bitsetIndices 7 (allowedForms eqs).toNat).map (BitVec.ofNat 7)

/-- Column vectors lying in both rank-six residual images. -/
def edgeColumns (x y common : BitVec 7) : List (BitVec 7) :=
  let k := invWord x
  let l := invWord y
  allFieldWords.filter fun a =>
    a != 0 && !paritySeven (common &&& mulWord k a) && !paritySeven (common &&& mulWord l a)

/-- The form of the first image vector must vanish on the two reciprocal
vectors, fix the first image coordinate, and vanish on the second. -/
def edgeFormEquations (x y a b : BitVec 7) : List (BitVec 7 × Bool) :=
  let k := invWord x
  let l := invWord y
  [(k, false), (l, false), (mulWord k a, true), (mulWord l a, true),
    (mulWord k b, false), (mulWord l b, false)]

/-- Rank-two edges that are direct at both normalized endpoints. Each edge
can occur more than once through different image bases. -/
def commonRankTwoEdges (x y common : BitVec 7) : List (BitVec 49) :=
  let cs := edgeColumns x y common
  cs.flatMap fun a =>
    cs.flatMap fun b =>
      if a == b then []
      else
        let formsA := formsSolving (edgeFormEquations x y a b)
        let formsB := formsSolving (edgeFormEquations x y b a)
        formsA.flatMap fun f => formsB.map fun g => packedAtom a f ^^^ packedAtom b g

end Lemmata.GF128Rank
