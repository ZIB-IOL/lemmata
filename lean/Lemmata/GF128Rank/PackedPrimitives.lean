module

public import Init.Data.BitVec
public import Init.Data.List.FinRange

@[expose] public section

namespace Lemmata.GF128Rank

def inSpanTwo {n : Nat} (a b x : BitVec n) : Bool :=
  x == 0 || x == a || x == b || x == (a ^^^ b)

/-- Finds the first two independent rows and tests membership of every row in
their span. It handles zero and rank-one matrices as well. -/
def packedRankLETwo {n : Nat} (rows : List (BitVec n)) : Bool :=
  match rows.find? (fun row => !(row == 0)) with
  | none => true
  | some a =>
    match rows.find? (fun row => !(row == 0 || row == a)) with
    | none => true
    | some b => rows.all (inSpanTwo a b)

def packedRows {m n : Nat} (word : BitVec (m * n)) (i : Fin m) : BitVec n :=
  word.extractLsb' (i.val * n) n

/-- A binary echelon row and the coordinate eliminated by that row. -/
structure Pivot (n : Nat) where
  column : Fin n
  row : BitVec n

/-- The order of rows is the elimination order. A pivot coordinate is one in
its own row and zero in each later row. -/
def echelonCheck {n : Nat} : List (Pivot n) → Bool
  | [] => true
  | p :: ps => p.row.getLsbD p.column.val &&
      ps.all (fun q => !q.row.getLsbD p.column.val) && echelonCheck ps

/-- Eliminate a single pivot coordinate. -/
def eliminate {n : Nat} (p : Pivot n) (x : BitVec n) : BitVec n :=
  if x.getLsbD p.column.val then x ^^^ p.row else x

/-- Reduce a packed vector modulo an echelon span. -/
def reduceEchelon {n : Nat} : List (Pivot n) → BitVec n → BitVec n
  | [], x => x
  | p :: ps, x => reduceEchelon ps (eliminate p x)

/-- Every input row reduces to zero exactly when its span is contained in the
checked echelon span. -/
def echelonContainsRows {n : Nat} (ps : List (Pivot n)) (rows : List (BitVec n)) : Bool :=
  rows.all fun row => reduceEchelon ps row == 0

/-- Add a row to an echelon span by reducing it and choosing a nonzero coordinate
of its remainder. -/
def addPackedRow {n : Nat} (ps : List (Pivot n)) (x : BitVec n) : List (Pivot n) :=
  let r := reduceEchelon ps x
  match (List.finRange n).find? (fun j => r.getLsbD j.val) with
  | none => ps
  | some j => ps ++ [Pivot.mk j r]

/-- Build an echelon span of the given binary rows. -/
def buildEchelon {n : Nat} : List (BitVec n) → List (Pivot n)
  | [] => []
  | x :: rows => addPackedRow (buildEchelon rows) x

/-- All binary sums of a list of packed generators. -/
def spanWords {n : Nat} : List (BitVec n) → List (BitVec n)
  | [] => [0]
  | x :: xs =>
    let ws := spanWords xs
    ws ++ ws.map (fun y => x ^^^ y)

/-- XOR of a finite family of packed words in increasing index order. -/
def xorOfFn {n : Nat} : {d : Nat} → (Fin d → BitVec n) → BitVec n
  | 0, _ => 0
  | _ + 1, f => f 0 ^^^ xorOfFn (f ∘ Fin.succ)

/-- Sum the indexed words without rebuilding the indexing function at each step. -/
def xorOfFnFold {n d : Nat} (f : Fin d → BitVec n) : BitVec n :=
  Fin.foldr d (fun i out => f i ^^^ out) 0

@[csimp] theorem xorOfFn_fold : @xorOfFn = @xorOfFnFold := by
  funext n d f
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [xorOfFn, ih, xorOfFnFold, Fin.foldr_succ, Function.comp_apply]

/-- Parity of the seven bits, by a table whose 128 entries are checked. -/
def paritySeven (w : BitVec 7) : Bool :=
  (199931532107794273605284333428918544790 : BitVec 128).getLsbD w.toNat

/-- Left multiplication over the binary field sums a selected set of rows. -/
def packedLeftRow {l : Nat} (p : BitVec (l * 7)) (w : BitVec 49) (i : Fin l) : BitVec 7 :=
  xorOfFn fun k : Fin 7 =>
    if p.getLsbD (i.val * 7 + k.val) then packedRows (m := 7) (n := 7) w k else 0

end Lemmata.GF128Rank
