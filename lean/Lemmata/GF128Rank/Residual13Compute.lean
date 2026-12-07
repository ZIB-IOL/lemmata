module

public import Lemmata.GF128Rank.PackedCodesCompute
public import Lemmata.GF128Rank.EdgeCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- The mask evaluations for the seven-bit arithmetic used in the code
certificates. -/
def codeDot {d : Nat} (a b : BitVec d) : Bool := paritySeven ((a &&& b).setWidth 7)

def codeWordWeight {d : Nat} (columns : List (BitVec d)) (x : BitVec d) : Nat :=
  (columns.filter (codeDot x ·)).length

def residualNineWeights (tail : Fin 5 → BitVec 4) : List (BitVec 5 × Nat) :=
  let cols := systematicGenerator tail
  (maskWords 5).map fun x => (x, codeWordWeight cols x)

def labelCount (a b : Bool) : Nat := (if a then 1 else 0) + (if b then 1 else 0)

/-- A mask for the last column of a length-thirteen lift, using both residual
weight inequalities. The pivot column is normalized to zero. -/
def residualThirdMask (w : BitVec 5 × Nat) (a b : BitVec 5) : BitVec 128 :=
  let v := labelCount (codeDot w.1 a) (codeDot w.1 b)
  let lo := 4 - w.2
  let valid0 := decide (lo ≤ v ∧ v ≤ w.2)
  let valid1 := decide (lo ≤ v + 1 ∧ v + 1 ≤ w.2)
  let eval := evaluatingForms (w.1.setWidth 7)
  if valid0 then (if valid1 then ~~~0 else ~~~eval) else (if valid1 then eval else 0)

def remainingResidualLabels (weights : List (BitVec 5 × Nat)) (a b : BitVec 5) : List (BitVec 5) :=
  let constraints := weights.filter (fun w => w.1 != 0 && w.2 < 4)
  let allowed := constraints.foldr (fun w mask => residualThirdMask w a b &&& mask) (~~~0)
  ((bitsetIndices 5 allowed.toNat).map (BitVec.ofNat 5)).filter fun c => b.toNat ≤ c.toNat

/-- Weight-four words among the sixty-four messages of a normalized lift. -/
def tightLiftWords (weights : List (BitVec 5 × Nat)) (a b c : BitVec 5) : List (BitVec 6) :=
  weights.flatMap fun (x, w) =>
    let v := labelCount (codeDot x a) (codeDot x b) + (if codeDot x c then 1 else 0)
    let x0 := liftMask false x
    let x1 := liftMask true x
    (if w + v == 4 then [x0] else []) ++ (if w + (4 - v) == 4 then [x1] else [])

/-- A six-coordinate two-dimensional restriction has three words of
weight four, so it is found as a line in the list of tight messages. -/
def containsTightLine (tight : List (BitVec 6)) : Bool :=
  let keys := tight.foldl (fun w x => w ||| ((1 : BitVec 64) <<< x.toNat)) 0
  tight.any fun a => tight.any fun b => a.toNat < b.toNat && keys.getLsbD (a ^^^ b).toNat

def normalizeResidual13 (tail : Fin 5 → BitVec 4) (a b c : BitVec 5) : List (BitVec 6) :=
  liftColumns (systematicGenerator tail) [a, b, c]

/-- The three free columns are sorted, and small two-dimensional cuts are
removed before taking another residual lift. -/
def retainedResidual13 (tail : Fin 5 → BitVec 4) (a : BitVec 5) : List (BitVec 5 × BitVec 5) :=
  let weights := residualNineWeights tail
  (maskWords 5).flatMap fun b =>
    if a.toNat ≤ b.toNat then
      (remainingResidualLabels weights a b).filterMap fun c =>
        if containsTightLine (tightLiftWords weights a b c) then none else some (b, c)
    else []

def checkResidual13Shard (tail : Fin 5 → BitVec 4) (a : BitVec 5)
    (rows : List (BitVec 5 × BitVec 5)) : Bool := retainedResidual13 tail a == rows

end Lemmata.GF128Rank
