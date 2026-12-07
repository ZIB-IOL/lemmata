module

public import Init.Data.BitVec
public import Init.Data.List.FinRange
public import Init.Data.UInt.Bitwise
public import Std.Tactic.BVDecide
public meta import Std.Tactic.BVDecide
public import Std.Data.HashSet.Lemmas

/-! PackedPrimitives -/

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

end

/-! PackedOperators -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Pack the values of a Boolean family from low to high bits. -/
def packBits : {n : Nat} → (Fin n → Bool) → BitVec n
  | 0, _ => 0
  | _ + 1, f => (packBits (f ∘ Fin.succ)).concat (f 0)

theorem getLsbD_packBits {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (packBits f).getLsbD i.val = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [packBits]
    · simpa only [packBits, Fin.val_succ, BitVec.getLsbD_concat_succ, Function.comp_apply]
        using ih (f ∘ Fin.succ) j

/-- Compile a packed Boolean family with one conversion at the end. -/
def packBitsFold {n : Nat} (f : Fin n → Bool) : BitVec n :=
  BitVec.ofNat n (Fin.foldr n (fun i word => word * 2 + (f i).toNat) 0)

private theorem packBits_value {n : Nat} (f : Fin n → Bool) :
    (packBits f).toNat = Fin.foldr n (fun i word => word * 2 + (f i).toNat) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packBits, Fin.foldr_succ, BitVec.toNat_concat, ih]
    rfl

@[csimp] theorem packBits_fold : @packBits = @packBitsFold := by
  funext n f
  apply BitVec.eq_of_toNat_eq
  rw [packBitsFold, BitVec.toNat_ofNat, ← packBits_value f, Nat.mod_eq_of_lt (packBits f).isLt]

/-- Row-major packing of the outer product of two binary words. -/
def packedAtom (a b : BitVec 7) : BitVec 49 :=
  packBits fun k => a.getLsbD (k.val / 7) && b.getLsbD (k.val % 7)

/-- Memoize the small packed lookup while retaining its defining formula for proofs. -/
def packedAtomTable : Array (Array (BitVec 49)) :=
  Array.ofFn fun a : Fin 128 => Array.ofFn fun b : Fin 128 => packedAtom ⟨a⟩ ⟨b⟩

def packedAtomCached (a : BitVec 7) (b : BitVec 7) : BitVec 49 :=
  packedAtomTable[a.toNat]![b.toNat]!

@[csimp] theorem packedAtom_cache : @packedAtom = @packedAtomCached := by
  funext a b
  simp [packedAtomCached, packedAtomTable, getElem!_pos, a.isLt, b.isLt]

/-- The seven multiplication slices in the fixed tensor basis. -/
def packedSlice (i : Fin 7) : BitVec 49 :=
  ([282578800148737, 141289400082624, 70644701098016, 35322485807120,
      17678555941896, 11055346877956, 289184493536002] : List (BitVec 49))[i.val]?.getD 0

/-- The selected column of a packed operator, in output coordinates. -/
def packedColumn (w : BitVec 49) (j : Fin 7) : BitVec 7 :=
  packBits fun i => w.getLsbD (i.val * 7 + j.val)

/-- Gather the low bits of the seven packed rows. -/
@[inline] def gatherColumnDirect (w : UInt64) : UInt64 :=
  (w &&& (1 : UInt64)) ||| ((w >>> 6) &&& (2 : UInt64)) ||| ((w >>> 12) &&& (4 : UInt64)) |||
  ((w >>> 18) &&& (8 : UInt64)) ||| ((w >>> 24) &&& (16 : UInt64)) ||| ((w >>> 30) &&& (32 : UInt64)) |||
  ((w >>> 36) &&& (64 : UInt64))

private theorem gatherColumnDirect_bit (w : UInt64) (i : Fin 7) :
    (gatherColumnDirect w).toNat.testBit i.val = w.toNat.testBit (7 * i.val) := by
  have hb (k : Nat) : (w.toNat % 2).testBit k = (decide (k < 1) && w.toNat.testBit k) :=
    Nat.testBit_mod_two_pow _ 1 _
  rcases i with ⟨i, hi⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  all_goals
    simp (config := { ground := true }) [hb, gatherColumnDirect, UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_shiftRight,
      Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]

@[inline] def packedColumnWord (w : BitVec 49) (j : Fin 7) : BitVec 7 :=
  (gatherColumnDirect (w.toNat.toUInt64 >>> j.val.toUInt64)).toBitVec.setWidth 7

@[csimp] theorem packedColumn_word : @packedColumn = @packedColumnWord := by
  funext w j
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [packedColumn, getLsbD_packBits _ ⟨i,hi⟩]
  unfold packedColumnWord
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  change w.toNat.testBit (i * 7 + j.val) =
    (gatherColumnDirect (w.toNat.toUInt64 >>> j.val.toUInt64)).toNat.testBit i
  rw [gatherColumnDirect_bit _ ⟨i,hi⟩, UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
  have hw : w.toNat < 2 ^ 64 := by have := w.isLt; omega
  have hj : j.val < 2 ^ 64 := by have := j.isLt; omega
  have hj' : j.val < 64 := by have := j.isLt; omega
  rw [UInt64.toNat_ofNat_of_lt' hw, UInt64.toNat_ofNat_of_lt' hj, Nat.mod_eq_of_lt hj']
  simp only [Nat.mul_comm i 7, Nat.add_comm]

/-- Coefficients of the first vector of an ordered image basis. -/
def packedFirstForm (w : BitVec 49) (u v : BitVec 7) : BitVec 7 :=
  packBits fun j => decide (packedColumn w j = u ∨ packedColumn w j = u ^^^ v)

/-- A column of the right-hand projection matrix as a seven-bit word. -/
def packedRightColumn {r : Nat} (q : BitVec (7 * r)) (j : Fin r) : BitVec 7 :=
  packBits fun k => q.getLsbD (k.val * r + j.val)

/-- Compute a projection by selected row XORs followed by packed dot products. -/
def projectPacked {l r : Nat} (p : BitVec (l * 7)) (q : BitVec (7 * r)) (w : BitVec 49) :
    BitVec (l * r) :=
  let rows := List.ofFn (packedLeftRow p w)
  let cols := List.ofFn (packedRightColumn q)
  packBits fun k => paritySeven (rows[k.val / r]?.getD 0 &&& cols[k.val % r]?.getD 0)

/-- Extend the list of restricted generators by the fixed field slices. -/
def addPackedSlices (seed : List (BitVec 49)) : List (BitVec 49) :=
  seed ++ List.ofFn packedSlice

/-- A rank-one summand and its complementary summand give this direction and
tag in the two packed quotients. -/
def packedPairEntry (seed : List (BitVec 49)) (x y : BitVec 49) : BitVec 49 × BitVec 49 :=
  (reduceEchelon (buildEchelon (addPackedSlices seed)) x,
    reduceEchelon (buildEchelon seed) (x ^^^ y))

/-- Check the functional dependence of tags on directions, and the rank of the
three tags above every represented line. The input is a covering incidence
list, whose coverage is a separate obligation. -/
def checkIncidences {n m : Nat} (entries : List (BitVec n × BitVec m)) : Bool :=
  entries.all fun a => entries.all fun b =>
    (if a.1 = b.1 then a.2 == b.2 else true) &&
    entries.all fun c => if a.1 ^^^ b.1 = c.1 then
      packedRankLETwo [a.2, b.2, c.2] else true

/-- Enumerate the image from an echelon basis of the columns. -/
def packedImage (w : BitVec 49) : List (BitVec 7) :=
  spanWords ((buildEchelon (List.ofFn (packedColumn w))).map Pivot.row)

/-- Enumerate both orders of the two rank-one parts. The equality test makes
every returned pair a valid splitting, even on a word of the wrong rank. -/
def packedRankTwoFactors (w : BitVec 49) : List (BitVec 49 × BitVec 49) :=
  let image := packedImage w
  image.flatMap fun u => image.filterMap fun v =>
    if u = 0 ∨ v = 0 ∨ u = v then none
    else
      let x := packedAtom u (packedFirstForm w u v)
      let y := packedAtom v (packedFirstForm w v u)
      if x ^^^ y = w then some (x, y) else none

/-- Compute exact rank by echelon elimination on the packed columns. -/
def packedExactRank (w : BitVec 49) : Nat :=
  (buildEchelon (List.ofFn (packedColumn w))).length

/-- Recover incidence records from a covering list of the external words. -/
def incidenceEntriesFromWords (seed words : List (BitVec 49)) : List (BitVec 49 × BitVec 49) :=
  (words.flatMap fun w =>
    (packedRankTwoFactors w).map fun (x,y) => packedPairEntry seed x y).eraseDups

def affineWords (base : BitVec 49) (xs : List (BitVec 49)) : List (BitVec 49) :=
  (spanWords xs).map (fun x => base ^^^ x)

def testPackedRankTwo (w : BitVec 49) : Bool :=
  packedRankLETwo (List.ofFn (packedRows (m := 7) (n := 7) w))

/-- Two packed generator lists span the same subspace exactly when each reduces
to zero against the other's computed echelon basis. -/
def checkSamePackedSpan {n : Nat} (xs ys : List (BitVec n)) : Bool :=
  echelonContainsRows (buildEchelon xs) ys &&
    echelonContainsRows (buildEchelon ys) xs

end Lemmata.GF128Rank

end

/-! FieldWordOps -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Multiplication by a basis element. In the 13-bit polynomial product all
terms of degree at least seven are reduced using t^7 = t + 1. -/
def mulWordBasis (w : BitVec 7) (i : Fin 7) : BitVec 7 :=
  let raw := w.setWidth 13 <<< i.val
  let high := (raw >>> 7).setWidth 7
  (raw.setWidth 7) ^^^ high ^^^ (high <<< 1)

/-- Field multiplication on the packed words. -/
def mulWord (a b : BitVec 7) : BitVec 7 :=
  xorOfFn fun i : Fin 7 => if b.getLsbD i.val then mulWordBasis a i else 0

/-- Memoize the small packed lookup while retaining its defining formula for proofs. -/
def mulWordTable : Array (Array (BitVec 7)) :=
  Array.ofFn fun a : Fin 128 => Array.ofFn fun b : Fin 128 => mulWord ⟨a⟩ ⟨b⟩

def mulWordCached (a : BitVec 7) (b : BitVec 7) : BitVec 7 :=
  mulWordTable[a.toNat]![b.toNat]!

@[csimp] theorem mulWord_cache : @mulWord = @mulWordCached := by
  funext a b
  simp [mulWordCached, mulWordTable, getElem!_pos, a.isLt, b.isLt]

/-- Squaring a word computes the common Frobenius symmetry. -/
def squareWord (a : BitVec 7) : BitVec 7 := mulWord a a

/-- All field words, in increasing mask order. -/
def allFieldWords : List (BitVec 7) := (List.range 128).map (BitVec.ofNat 7)

/-- Packed reciprocals, with zero at the zero index. -/
def invWord (w : BitVec 7) : BitVec 7 :=
  (264252238146710305686257804470189294039446833338504738521568942703256017040196207439977050044113394829708057840587717427058799594228919048759295394502336677537786530372450569960354381098982887015449730425007973075532082081760329979763345169896354208108983718432188940416 : BitVec 896).extractLsb' (7 * w.toNat) 7

/-- Evaluate a packed matrix on a packed vector. -/
def applyWord (a : BitVec 49) (x : BitVec 7) : BitVec 7 :=
  packBits fun i : Fin 7 => paritySeven (packedRows (m := 7) (n := 7) a i &&& x)

/-- The slice word of an arbitrary field word, as a linear combination of the
seven checked basis slices. -/
def sliceWord (a : BitVec 7) : BitVec 49 :=
  xorOfFn fun i : Fin 7 => if a.getLsbD i.val then packedSlice i else 0

def sliceWordTable : Array (BitVec 49) :=
  Array.ofFn fun a : Fin 128 => sliceWord ⟨a⟩

@[inline] def sliceWordCached (a : BitVec 7) : BitVec 49 :=
  sliceWordTable[a.toNat]!

@[csimp] theorem sliceWord_cache : @sliceWord = @sliceWordCached := by
  funext a
  simp [sliceWordCached, sliceWordTable, getElem!_pos, a.isLt]

def invWordTable : Array (BitVec 7) :=
  Array.ofFn fun a : Fin 128 => invWord ⟨a⟩

@[inline] def invWordCached (a : BitVec 7) : BitVec 7 :=
  invWordTable[a.toNat]!

@[csimp] theorem invWord_cache : @invWord = @invWordCached := by
  funext a
  simp [invWordCached, invWordTable, getElem!_pos, a.isLt]

/-- Enumerate the set indices in a block of length `2^depth`. Empty halves
are skipped by a zero test. -/
def bitsetIndices : Nat → Nat → List Nat
  | 0, word => if word.testBit 0 then [0] else []
  | depth + 1, word =>
    if word = 0 then [] else
      let width := 2 ^ depth
      bitsetIndices depth (word % (2 ^ width)) ++
        (bitsetIndices depth (word >>> width)).map (width + ·)

/-- Use a single output list and native shifts and masks for the two halves. -/
def bitsetIndicesInto : Nat → Nat → Nat → List Nat → List Nat
  | 0, word, offset, out => if word.testBit 0 then offset :: out else out
  | depth + 1, word, offset, out =>
    if word = 0 then out else
      let width := 1 <<< depth
      let upper := bitsetIndicesInto depth (word >>> width) (offset + width) out
      bitsetIndicesInto depth (word &&& ((1 <<< width) - 1)) offset upper

private theorem bitsetIndicesInto_eq (depth word offset : Nat) (out : List Nat) :
    bitsetIndicesInto depth word offset out = (bitsetIndices depth word).map (offset + ·) ++ out := by
  induction depth generalizing word offset out with
  | zero =>
    simp only [bitsetIndicesInto, bitsetIndices]
    split <;> simp
  | succ depth ih =>
    simp only [bitsetIndicesInto, bitsetIndices]
    split
    · rfl
    · simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, ih, List.map_append,
        List.map_map, List.append_assoc, Function.comp_def, Nat.add_assoc]

def bitsetIndicesFast (depth word : Nat) : List Nat := bitsetIndicesInto depth word 0 []

@[csimp] theorem bitsetIndices_array : @bitsetIndices = @bitsetIndicesFast := by
  funext depth word
  simp [bitsetIndicesFast, bitsetIndicesInto_eq]

end Lemmata.GF128Rank

end

/-! EdgeCompute -/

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

end

/-! WordTrie -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- A finite set of fixed-width binary words, split by the least significant
remaining bit. -/
inductive WordTrie : Nat → Type where
  | empty {width : Nat} : WordTrie width
  | leaf : WordTrie 0
  | branch {width : Nat} : WordTrie width → WordTrie width → WordTrie (width + 1)

def WordTrie.contains : {width : Nat} → WordTrie width → Nat → Bool
  | _, .empty, _ => false
  | _, .leaf, _ => true
  | _, .branch left right, x =>
    if x % 2 = 0 then left.contains (x / 2) else right.contains (x / 2)

def WordTrie.insert : {width : Nat} → WordTrie width → Nat → WordTrie width
  | 0, _, _ => .leaf
  | _ + 1, .empty, x =>
    if x % 2 = 0 then .branch (WordTrie.empty.insert (x / 2)) .empty
    else .branch .empty (WordTrie.empty.insert (x / 2))
  | _ + 1, .branch left right, x =>
    if x % 2 = 0 then .branch (left.insert (x / 2)) right
    else .branch left (right.insert (x / 2))

def WordTrie.fromList {n : Nat} (xs : List (BitVec n)) : WordTrie n :=
  xs.foldl (fun t w => t.insert w.toNat) .empty

def WordTrie.words : {width : Nat} → WordTrie width → List Nat
  | _, .empty => []
  | _, .leaf => [0]
  | _, .branch a b => (a.words.map (fun x => 2 * x)) ++ (b.words.map (fun x => 2 * x + 1))

end Lemmata.GF128Rank

end

/-! RankOneCensusCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- XOR sums retaining both their projected words and their input forms. -/
def taggedXors : List (BitVec 49 × BitVec 7) → List (BitVec 49 × BitVec 7)
  | [] => [(0, 0)]
  | a :: xs =>
    let ys := taggedXors xs
    ys ++ ys.map (fun b => (a.1 ^^^ b.1, a.2 ^^^ b.2))

def unitForms : List (BitVec 7) :=
  List.ofFn fun j : Fin 7 => (1 : BitVec 7) <<< j.val

/-- Enumerate the exterior rank-one words for one fixed nonzero output
column. The images of just seven covectors suffice for the search. -/
def exteriorAtomsAt (small large : List (Pivot 49)) (a : BitVec 7) : List (BitVec 49) :=
  let images := unitForms.map fun b => (reduceEchelon large (packedAtom a b), b)
  (taggedXors images).filterMap fun (image, form) =>
    if image == 0 then
      let w := packedAtom a form
      if reduceEchelon small w != 0 then some w else none
    else none

/-- The exact rank-one census in a difference of two packed spans. -/
def rankOneCensus (small large : List (BitVec 49)) : List (BitVec 49) :=
  let smallBasis := buildEchelon small
  let largeBasis := buildEchelon large
  allFieldWords.flatMap (exteriorAtomsAt smallBasis largeBasis)

end Lemmata.GF128Rank

end

/-! GroupedSubsumsCompute -/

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

end

/-! KernelFormsCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

abbrev TaggedWord := BitVec 49 × BitVec 7

def xorTagged (a b : TaggedWord) : TaggedWord := (a.1 ^^^ b.1, a.2 ^^^ b.2)

def eliminateTagged (a : TaggedWord) (i : Nat) (x : TaggedWord) : TaggedWord :=
  if x.1.getLsbD i then xorTagged a x else x

/-- The form tags of the zero-projected words. Eliminating a projected pivot
removes its generator, while a generator with zero projection is free. -/
def kernelFormTags : Nat → List TaggedWord → List (BitVec 7)
  | 0, xs => (taggedXors xs).filterMap fun p => if p.1 == 0 then some p.2 else none
  | _ + 1, [] => [0]
  | fuel + 1, a :: xs =>
    if a.1 == 0 then
      let tags := kernelFormTags fuel xs
      tags ++ tags.map (a.2 ^^^ ·)
    else kernelFormTags fuel (xs.map (eliminateTagged a a.1.toNat.log2))

/-- The faster census uses only tags in the kernel of the quotient map for
this column, computed by elimination on seven covectors. -/
def exteriorAtomsFastAt (small large : List (Pivot 49)) (a : BitVec 7) : List (BitVec 49) :=
  let images := unitForms.map fun b => (reduceEchelon large (packedAtom a b), b)
  (kernelFormTags 7 images).filterMap fun b =>
    let w := packedAtom a b
    if reduceEchelon small w != 0 then some w else none

def rankOneCensusFast (small large : List (BitVec 49)) : List (BitVec 49) :=
  let smallBasis := buildEchelon small
  let largeBasis := buildEchelon large
  allFieldWords.flatMap (exteriorAtomsFastAt smallBasis largeBasis)

end Lemmata.GF128Rank

end

/-! ProjectedAtomsCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The basis projections are stored as seven rows of seven matrix words. -/
abbrev AtomProjectionTable := Fin 7 → Fin 7 → BitVec 49

def basisMask (i : Fin 7) : BitVec 7 := (1 : BitVec 7) <<< i.val

def checkAtomProjectionTable (large : List (Pivot 49)) (table : AtomProjectionTable) : Bool :=
  (List.finRange 7).all fun i => (List.finRange 7).all fun j =>
    reduceEchelon large (packedAtom (basisMask i) (basisMask j)) == table i j

def atomProjectedForm (table : AtomProjectionTable) (a : BitVec 7) (j : Fin 7) : BitVec 49 :=
  xorOfFn fun i : Fin 7 => if a.getLsbD i.val then table i j else 0

/-- Search one output column using supplied projected images of the 49
matrix units. The table is checked against the actual echelon span. -/
def exteriorAtomsProjectedAt (small : List (Pivot 49)) (table : AtomProjectionTable) (a : BitVec 7) :
    List (BitVec 49) :=
  let images := List.ofFn fun j : Fin 7 => (atomProjectedForm table a j, basisMask j)
  (kernelFormTags 7 images).filterMap fun b =>
    let w := packedAtom a b
    if reduceEchelon small w != 0 then some w else none

def rankOneCensusProjected (small : List (BitVec 49)) (table : AtomProjectionTable) : List (BitVec 49) :=
  let smallBasis := buildEchelon small
  allFieldWords.flatMap (exteriorAtomsProjectedAt smallBasis table)

end Lemmata.GF128Rank

end

/-! GroupedZeroCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The nonzero quotient tags of the rank-one words, recognized in the fast
census. -/
def fastGroupedTargets (relaxed field : List (BitVec 49)) : List (BitVec 49) :=
  let reducer := buildEchelon relaxed
  let tags := spanWords field
  (rankOneCensusFast relaxed (addPackedSlices relaxed)).flatMap fun w =>
    tags.filterMap fun v =>
      let candidate := w ^^^ v
      if reduceEchelon reducer candidate == 0 then some candidate else none

/-- A box describes allowed atom splits for each group. Its relaxation spans
all atoms occurring in any allowed split. -/
abbrev SplitBox := List (List (List (BitVec 49)))

def splitBoxRelaxation (groups : SplitBox) : List (BitVec 49) :=
  groups.flatten.flatten.eraseDups

def splitBoxWords (groups : SplitBox) : List (BitVec 49) :=
  xorChoices (groups.map (fun xs => (xs.flatMap spanWords).eraseDups))

/-- Exact outside rank-one census in a relaxation, followed by the two lists
of subsums. The dimension test prevents a larger slice intersection. -/
def checkZeroBox (groups : SplitBox) (field : List (BitVec 7)) : Bool :=
  let relaxed := splitBoxRelaxation groups
  let larger := addPackedSlices relaxed
  let extra := field.map sliceWord
  (buildEchelon larger).length == (buildEchelon relaxed).length + 4 &&
    checkSamePackedSpan larger (relaxed ++ extra) &&
    noGroupedSumHit (fastGroupedTargets relaxed extra) (splitBoxWords (groups.take 3))
      (splitBoxWords (groups.drop 3))

def projectedGroupedTargets (relaxed field : List (BitVec 49)) (table : AtomProjectionTable) :
    List (BitVec 49) :=
  let reducer := buildEchelon relaxed
  let tags := spanWords field
  (rankOneCensusProjected relaxed table).flatMap fun w =>
    tags.filterMap fun v =>
      let candidate := w ^^^ v
      if reduceEchelon reducer candidate == 0 then some candidate else none

/-- The same zero-fibre test with a certified projection table for the
matrix units. -/
def checkZeroBoxProjected (groups : SplitBox) (field : List (BitVec 7))
    (table : AtomProjectionTable) : Bool :=
  let relaxed := splitBoxRelaxation groups
  let larger := addPackedSlices relaxed
  let extra := field.map sliceWord
  (buildEchelon larger).length == (buildEchelon relaxed).length + 4 &&
    checkSamePackedSpan larger (relaxed ++ extra) &&
    checkAtomProjectionTable (buildEchelon larger) table &&
    noGroupedSumHit (projectedGroupedTargets relaxed extra table) (splitBoxWords (groups.take 3))
      (splitBoxWords (groups.drop 3))

end Lemmata.GF128Rank

end

/-! SmallRankCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Process the rows from left to right, explicitly storing the small span
of the rows already selected. Stop as soon as the rank budget is exhausted. -/
def checkSmallRowRank {n : Nat} (space : List (BitVec n)) (budget : Nat) :
    List (BitVec n) → Bool
  | [] => true
  | x :: xs =>
    if space.contains x then checkSmallRowRank space budget xs
    else
      match budget with
      | 0 => false
      | k + 1 => checkSmallRowRank (space ++ space.map (x ^^^ ·)) k xs

def packedSmallRank (budget : Nat) (word : BitVec 49) : Bool :=
  checkSmallRowRank [0] budget (List.ofFn (packedRows (m := 7) (n := 7) word))

/-- Eliminate contiguous rows, avoiding the extraction of seven
noncontiguous columns from each packed matrix. -/
def packedRankRows (word : BitVec 49) : Nat :=
  (buildEchelon (List.ofFn (packedRows (m := 7) (n := 7) word))).length

end Lemmata.GF128Rank

end

/-! GroupedLowRankCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Recognize the external words for one actual splitting within a shared
census, provided the chosen fields and the seed span the required sum. -/
def filterSplitCensus (seed : List (BitVec 49)) (census : List (BitVec 49)) : List (BitVec 49) :=
  let small := buildEchelon seed
  let large := buildEchelon (addPackedSlices seed)
  census.filter fun w => reduceEchelon small w != 0 && reduceEchelon large w == 0

def checkSplitComplement (seed field : List (BitVec 49)) : Bool :=
  checkSamePackedSpan (seed ++ field) (addPackedSlices seed)

end Lemmata.GF128Rank

end

/-! GroupExclusionCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def censusTags (seed words : List (BitVec 49)) : List (BitVec 49) :=
  words.map (reduceEchelon (buildEchelon seed))

/-- The first test uses the rank of the low-rank quotient classes.
The incidence test resolves any remaining split. -/
def checkRank14Census (seed census : List (BitVec 49)) : Bool :=
  let low := filterSplitCensus seed census
  decide ((buildEchelon (censusTags seed low)).length ≤ 2) ||
    (low.all (fun w => packedExactRank w == 2) &&
      checkIncidences (incidenceEntriesFromWords seed low))

def sumPackedWords (xs : List (BitVec 49)) : BitVec 49 := xs.foldr (· ^^^ ·) 0

def groupSumWords (groups : SplitBox) : List (BitVec 49) :=
  groups.map (fun opts => sumPackedWords (opts.headD []))

def checkGroupSumComplement (groups : SplitBox) (field : List (BitVec 49)) : Bool :=
  groups.all (fun opts => opts.all (fun atoms => sumPackedWords atoms == sumPackedWords (opts.headD []))) &&
    checkSplitComplement (groupSumWords groups) field

end Lemmata.GF128Rank

end

/-! SmallMatrixCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

@[inline] def matrixRow (w : UInt64) (i : UInt64) : UInt64 :=
  (w >>> (7 * i)) &&& 127

@[inline] def matrixRowSum (w selector : UInt64) : UInt64 :=
  (if selector &&& 1 != 0 then matrixRow w 0 else 0) ^^^
  (if selector &&& 2 != 0 then matrixRow w 1 else 0) ^^^
  (if selector &&& 4 != 0 then matrixRow w 2 else 0) ^^^
  (if selector &&& 8 != 0 then matrixRow w 3 else 0) ^^^
  (if selector &&& 16 != 0 then matrixRow w 4 else 0) ^^^
  (if selector &&& 32 != 0 then matrixRow w 5 else 0) ^^^
  (if selector &&& 64 != 0 then matrixRow w 6 else 0)

def matrixLeftProduct (a w : UInt64) : UInt64 :=
  let r0 := matrixRowSum w (a &&& 127)
  let r1 := matrixRowSum w ((a >>> 7) &&& 127)
  let r2 := matrixRowSum w ((a >>> 14) &&& 127)
  let r3 := matrixRowSum w ((a >>> 21) &&& 127)
  let r4 := matrixRowSum w ((a >>> 28) &&& 127)
  let r5 := matrixRowSum w ((a >>> 35) &&& 127)
  let r6 := matrixRowSum w ((a >>> 42) &&& 127)
  r0 ||| (r1 <<< 7) ||| (r2 <<< 14) ||| (r3 <<< 21) ||| (r4 <<< 28) ||| (r5 <<< 35) ||| (r6 <<< 42)

/-- The selected column contains one bit per seven-bit lane. Multiplying
by one packed row distributes disjoint copies to the selected lanes. -/
@[inline] def spreadMatrixRow (a w k : UInt64) : UInt64 :=
  ((a >>> k) &&& 0x40810204081) * matrixRow w k

def matrixLeftProductPacked (a w : UInt64) : UInt64 :=
  spreadMatrixRow a w 0 ^^^ spreadMatrixRow a w 1 ^^^ spreadMatrixRow a w 2 ^^^
    spreadMatrixRow a w 3 ^^^ spreadMatrixRow a w 4 ^^^ spreadMatrixRow a w 5 ^^^ spreadMatrixRow a w 6

@[csimp] theorem matrixLeftProduct_pack : @matrixLeftProduct = @matrixLeftProductPacked := by
  funext a w
  apply UInt64.toBitVec_inj.mp
  unfold matrixLeftProduct matrixLeftProductPacked spreadMatrixRow matrixRowSum matrixRow
  simp only [bne_iff_ne]
  bv_decide

/-- Transposition in row-major packing. The thirteen masks are the diagonals,
whose entries move by multiples of six bit positions. -/
def matrixTranspose (w : UInt64) : UInt64 :=
  ((w &&& (0x40000000000 : UInt64)) >>> 36) |||
  ((w &&& (0x80800000000 : UInt64)) >>> 30) |||
  ((w &&& (0x101010000000 : UInt64)) >>> 24) |||
  ((w &&& (0x202020200000 : UInt64)) >>> 18) |||
  ((w &&& (0x404040404000 : UInt64)) >>> 12) |||
  ((w &&& (0x808080808080 : UInt64)) >>> 6) |||
  (w &&& (0x1010101010101 : UInt64)) |||
  ((w &&& (0x20202020202 : UInt64)) <<< 6) |||
  ((w &&& (0x404040404 : UInt64)) <<< 12) |||
  ((w &&& (0x8080808 : UInt64)) <<< 18) |||
  ((w &&& (0x101010 : UInt64)) <<< 24) |||
  ((w &&& (0x2020 : UInt64)) <<< 30) |||
  ((w &&& (0x40 : UInt64)) <<< 36)

@[inline] def matrixWord (w : BitVec 49) : UInt64 := w.toNat.toUInt64

@[inline] def ofMatrixWord (w : UInt64) : BitVec 49 := w.toBitVec.setWidth 49

def fastProjectMatrix (p qt w : UInt64) : UInt64 :=
  matrixTranspose (matrixLeftProduct qt (matrixTranspose (matrixLeftProduct p w)))

@[inline] def applyTransposedFast (wt : UInt64) (x : BitVec 7) : BitVec 7 :=
  (matrixRowSum wt x.toNat.toUInt64).toBitVec.setWidth 7

/-- A matrix-vector product is a selected sum of the transposed rows. -/
@[inline] def applyWordFast (w : BitVec 49) (x : BitVec 7) : BitVec 7 :=
  applyTransposedFast (matrixTranspose (matrixWord w)) x

end Lemmata.GF128Rank

end

/-! ProjectedSearchPlanCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

abbrev SearchWord := BitVec 49

/-- All distinct contributions of a single group, over its admissible splittings. -/
def groupContributions (group : List (List SearchWord)) : List SearchWord :=
  (group.flatMap spanWords).eraseDups

def deduplicateContributions (seen : Std.HashSet SearchWord)
    (out : List SearchWord) : List SearchWord → List SearchWord
  | [] => out.reverse
  | x :: xs =>
    if seen.contains x then deduplicateContributions seen out xs
    else deduplicateContributions (seen.insert x) (x :: out) xs

private theorem deduplicateContributions_eq (xs out : List SearchWord)
    (seen : Std.HashSet SearchWord)
    (h : ∀ x, seen.contains x = out.any (x == ·)) :
    deduplicateContributions seen out xs = List.eraseDupsBy.loop (· == ·) xs out := by
  induction xs generalizing out seen with
  | nil => rfl
  | cons x xs ih =>
    rw [deduplicateContributions, List.eraseDupsBy.loop, h x]
    cases out.any (x == ·)
    · apply ih
      intro y
      simp only [Std.HashSet.contains_insert, List.any_cons, h y]
      rw [BEq.comm]
    · exact ih out seen h

def groupContributionsHash (group : List (List SearchWord)) : List SearchWord :=
  let words := group.flatMap spanWords
  if group.length ≤ 3 then words.eraseDups
  else deduplicateContributions ∅ [] words

@[csimp] theorem groupContributions_hash : @groupContributions = @groupContributionsHash := by
  funext group
  unfold groupContributions groupContributionsHash
  split
  · rfl
  · exact (deduplicateContributions_eq _ _ _ (by simp)).symm

structure SearchProjection where
  left : SearchWord
  rightTranspose : SearchWord
  deriving BEq

/-- Solve the pivot equations once for each free coordinate. The callers
check that the resulting projection annihilates the required group words. -/
def annihilatorRows (vectors : List (BitVec 7)) : List (BitVec 7) :=
  let pivots := (buildEchelon vectors).reverse
  let free := (List.finRange 7).filter fun i => !(pivots.any fun p => p.column == i)
  free.map fun i => pivots.foldl
    (fun v p => if paritySeven (p.row &&& v) then v ^^^ (1 <<< p.column.val) else v)
    (1 <<< i.val)

def packSearchRows (rows : List (BitVec 7)) : SearchWord :=
  rows.foldr (fun row rest => row.zeroExtend 49 ||| (rest <<< 7)) 0

def SearchProjection.run (p : SearchProjection) (w : SearchWord) : UInt64 :=
  fastProjectMatrix (matrixWord p.left) (matrixWord p.rightTranspose) (matrixWord w) &&& (0x1ffffffffffff : UInt64)

def rowGenerators (w : SearchWord) : List (BitVec 7) :=
  (buildEchelon (List.ofFn (packedRows (m := 7) (n := 7) w))).map Pivot.row

def columnGenerators (w : SearchWord) : List (BitVec 7) :=
  rowGenerators (ofMatrixWord (matrixTranspose (matrixWord w)))

def projectionSpace (g : List (List SearchWord)) : List SearchWord × List (BitVec 7) × List (BitVec 7) :=
  let word := (g.headD []).foldr (· ^^^ ·) 0
  (groupContributions g, columnGenerators word, rowGenerators word)

def searchPartitions {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs =>
    let rest := searchPartitions xs
    (rest.map fun (p, q) => (x :: p, q)) ++ (rest.map fun (p, q) => (p, x :: q))

/-- Generate only projections with room for at least three surviving rows and
columns. The annihilation test certifies the proposed projections locally. -/
def searchProjections (tail : List (List SearchWord))
    (spaces : List (List (BitVec 7) × List (BitVec 7))) : List SearchProjection :=
  if (spaces.map fun (c, r) => min c.length r.length).sum > 8 then []
  else (searchPartitions spaces).filterMap fun (cols, rows) =>
    let cs := cols.flatMap Prod.fst
    let rs := rows.flatMap Prod.snd
    if cs.length > 4 || rs.length > 4 then none
    else
      let p := packSearchRows (annihilatorRows cs)
      let proj : SearchProjection := ⟨p, packSearchRows (annihilatorRows rs)⟩
      if tail.all (fun g => g.all (fun w => proj.run w == 0)) then
        some proj
      else none

/-- Each lookup table contains the projected choices for one group or the
XOR of choices from two consecutive groups. -/
inductive PrefixBlock where
  | one (words : Array UInt64)
  | two (words : Array (Array UInt64))

def preparePrefixBlocks : List (Array UInt64) → List PrefixBlock
  | [] => []
  | [xs] => [.one xs]
  | xs :: ys :: rest =>
    .two (xs.map (fun x => ys.map (fun y => x ^^^ y))) :: preparePrefixBlocks rest

structure PreparedProjection where
  projection : SearchProjection
  choices : List PrefixBlock

def prepareProjection (p : SearchProjection)
    (preceding : List (List SearchWord)) : PreparedProjection :=
  ⟨p, preparePrefixBlocks (preceding.map (fun xs => (xs.map p.run).toArray))⟩

def projectedPrefix : List PrefixBlock → List (Nat × SearchWord) → UInt64
  | [.one xs], [(i, _)] => xs[i]?.getD 0
  | .two rows :: blocks, (i, _) :: (j, _) :: rest =>
    ((rows[i]?.getD #[])[j]?.getD 0) ^^^ projectedPrefix blocks rest
  | _, _ => 0

/-- One step chooses a contribution. Each attached projection kills every
contribution in this and later steps. -/
structure SearchStep where
  choices : List (Nat × SearchWord)
  tests : List PreparedProjection

end Lemmata.GF128Rank

end

/-! RowLaneCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

structure RowLanes where
  a : UInt64
  b : UInt64
  c : UInt64

@[inline] def packEight (a b c d e f g h : UInt64) : UInt64 :=
  (a &&& (127 : UInt64)) ||| ((b &&& (127 : UInt64)) <<< 8) ||| ((c &&& (127 : UInt64)) <<< 16) ||| ((d &&& (127 : UInt64)) <<< 24) |||
  ((e &&& (127 : UInt64)) <<< 32) ||| ((f &&& (127 : UInt64)) <<< 40) ||| ((g &&& (127 : UInt64)) <<< 48) ||| ((h &&& (127 : UInt64)) <<< 56)

def packRowLanes (choices : List UInt64) : RowLanes :=
  let choices := choices.toArray
  let row (i : UInt64) :=
    packEight (matrixRow (choices[0]?.getD 0) i) (matrixRow (choices[1]?.getD 0) i)
      (matrixRow (choices[2]?.getD 0) i) (matrixRow (choices[3]?.getD 0) i)
      (matrixRow (choices[4]?.getD 0) i) (matrixRow (choices[5]?.getD 0) i)
      (matrixRow (choices[6]?.getD 0) i) (matrixRow (choices[7]?.getD 0) i)
  ⟨row 0,row 1,row 2⟩

@[inline] def laneZeros (w : UInt64) : UInt64 :=
  ~~~(w + 0x7f7f7f7f7f7f7f7f) &&& 0x8080808080808080

@[inline] def repeatByte (row : UInt64) : UInt64 :=
  (row &&& (127 : UInt64)) * 0x0101010101010101

@[inline] def matchRowLanes (rows : RowLanes) (start : UInt64) : UInt64 :=
  if start >>> 21 != 0 then ~~~0 else
    let a := rows.a ^^^ repeatByte (matrixRow start 0)
    let b := rows.b ^^^ repeatByte (matrixRow start 1)
    let c := rows.c ^^^ repeatByte (matrixRow start 2)
    laneZeros a ||| laneZeros b ||| laneZeros c ||| laneZeros (a ^^^ b) |||
      laneZeros (a ^^^ c) ||| laneZeros (b ^^^ c) ||| laneZeros (a ^^^ b ^^^ c)

end Lemmata.GF128Rank

end

/-! FastAtomCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def atomRowStarts : Array UInt64 :=
  Array.ofFn fun a : Fin 128 =>
    ((List.range 7).foldl (fun word i =>
      if a.val.testBit i then word ||| ((1 : UInt64) <<< (7 * i).toUInt64) else word) 0)

def packedAtomFast (a f : BitVec 7) : BitVec 49 :=
  ((atomRowStarts[a.toNat]! * f.toNat.toUInt64).toBitVec).setWidth 49

end Lemmata.GF128Rank

end

/-! FastRankTwoCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def rankTwoUIntLoop (a b : UInt64) (word : UInt64) : Nat → Bool
  | 0 => true
  | n+1 =>
      let x := word &&& 127
      let tail := word >>> (7 : UInt64)
      if x == 0 || x == a || x == b || x == a ^^^ b then rankTwoUIntLoop a b tail n
      else if a == 0 then rankTwoUIntLoop x 0 tail n
      else if b == 0 then rankTwoUIntLoop a x tail n
      else false

def packedRankTwoFast (word : BitVec 49) : Bool :=
  rankTwoUIntLoop 0 0 word.toNat.toUInt64 7

def packedRankTwoExactlyFast (w : BitVec 49) : Bool :=
  packedRankTwoFast w && packedRankRows w == 2

/-- The extra basis vector handles rank-three searches without building row lists. -/
def rankThreeUIntLoop (a b c word : UInt64) : Nat → Bool
  | 0 => true
  | n+1 =>
      let x := word &&& 127
      let tail := word >>> (7 : UInt64)
      let y := x ^^^ c
      let ab := a ^^^ b
      if (x == 0 || x == a || x == b || x == ab) || (y == 0 || y == a || y == b || y == ab) then
        rankThreeUIntLoop a b c tail n
      else if a == 0 then rankThreeUIntLoop x 0 0 tail n
      else if b == 0 then rankThreeUIntLoop a x 0 tail n
      else if c == 0 then rankThreeUIntLoop a b x tail n
      else false

def packedRankThreeFast (word : BitVec 49) : Bool :=
  rankThreeUIntLoop 0 0 0 word.toNat.toUInt64 7

end Lemmata.GF128Rank

end

/-! WordLogCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

@[inline] def wordLogStep (half : UInt64) (low : UInt64 → UInt64) (x : UInt64) : UInt64 :=
  let skip := if x >>> half == 0 then 0 else half
  skip + low (x >>> skip)

@[inline] def wordLogTwoBits (x : UInt64) : UInt64 :=
  if x < 2 then 0 else 1

/-- Fixed-depth search for the highest set bit of a machine word. -/
@[inline] def wordLog (x : UInt64) : UInt64 :=
  wordLogStep 32 (wordLogStep 16 (wordLogStep 8 (wordLogStep 4
    (wordLogStep 2 wordLogTwoBits)))) x

end Lemmata.GF128Rank

end

/-! MatrixRankNativeCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Use one of the first packed rows when available. The highest set bit
provides a nonzero row in the remaining case. -/
@[inline] def selectPivotRow (w : UInt64) : UInt64 :=
  let first := matrixRow w 0
  if first != 0 then first else
  let second := matrixRow w 1
  if second != 0 then second else
  let third := matrixRow w 2
  if third != 0 then third else
  matrixRow w (wordLog w / 7)

/-- Highest set bit of a seven-bit row, with zero mapped to zero. -/
@[inline] def rowLog (r : UInt64) : UInt64 :=
  if r ≥ 16 then
    if r ≥ 64 then 6 else if r ≥ 32 then 5 else 4
  else if r ≥ 4 then if r ≥ 8 then 3 else 2 else if r ≥ 2 then 1 else 0

@[inline] def pivotRowWord (w : BitVec 49) : BitVec 7 :=
  (selectPivotRow (matrixWord w)).toBitVec.setWidth 7

@[inline] def pivotColumnWord (w : BitVec 49) (r : BitVec 7) : BitVec 7 :=
  (matrixRow (matrixTranspose (matrixWord w)) (rowLog r.toNat.toUInt64)).toBitVec.setWidth 7

@[inline] def clearSelectedRow (w r : UInt64) : UInt64 :=
  w ^^^ (((w >>> rowLog r) &&& 0x40810204081) * r)

/-- The selected column is spaced by seven bits. Multiplying by the
selected row places disjoint copies of that row at the selected positions. -/
@[inline] def clearPivotWord (w : UInt64) : UInt64 :=
  clearSelectedRow w (selectPivotRow w)

@[inline] def clearMatrixPivot (w : BitVec 49) : BitVec 49 :=
  ofMatrixWord (clearPivotWord (matrixWord w))

@[inline] def matrixRankTwoWord (word : UInt64) : Bool :=
  if word == 0 then true else
    let next := clearPivotWord word
    next == 0 || clearPivotWord next == 0

@[inline] def rankTwoThreeRows (a b c : UInt64) : Bool :=
  a == 0 || b == 0 || c == 0 || a == b || a == c || b == c || a ^^^ b == c

@[inline] def rankTwoFourRows (a b c d : UInt64) : Bool :=
  if a == 0 || b == 0 || a == b then rankTwoThreeRows (a ||| b) c d
  else
    let ab := a ^^^ b
    (c == 0 || c == a || c == b || c == ab) && (d == 0 || d == a || d == b || d == ab)

/-- The projections often leave at most four nonzero rows. With two
independent leading rows, each remaining row is compared to their span. -/
@[inline] def matrixRankTwoWordPacked (w : UInt64) : Bool :=
  if w >>> 28 = 0 then
    rankTwoFourRows (matrixRow w 0) (matrixRow w 1) (matrixRow w 2) (matrixRow w 3)
  else matrixRankTwoWord w

@[csimp] theorem matrixRankTwoWord_pack : @matrixRankTwoWord = @matrixRankTwoWordPacked := by
  funext w
  unfold matrixRankTwoWordPacked
  split
  · rename_i h
    unfold matrixRankTwoWord clearPivotWord clearSelectedRow selectPivotRow rowLog wordLog wordLogStep
      wordLogTwoBits rankTwoFourRows rankTwoThreeRows matrixRow
    simp only [beq_iff_eq, bne_iff_ne]
    bv_decide
  · rfl

def matrixRankFuel (w : BitVec 49) : Nat → Nat
  | 0 => 0
  | n+1 => if w == 0 then 0 else matrixRankFuel (clearMatrixPivot w) n + 1

def matrixRankWordLoop (w : UInt64) (count : Nat) : Nat → Nat
  | 0 => count
  | n+1 => if w == 0 then count else matrixRankWordLoop (clearPivotWord w) (count + 1) n

@[inline] def matrixRankNative (w : BitVec 49) : Nat :=
  matrixRankWordLoop (matrixWord w) 0 7

def matrixRankTwoExactly (w : BitVec 49) : Bool :=
  let word := matrixWord w
  if word == 0 then false else
    let next := clearPivotWord word
    next != 0 && clearPivotWord next == 0

end Lemmata.GF128Rank

end

/-! RowBatchCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

abbrev CompletionTable := Array UInt64

/-- Each cell contains positions of contributions with the given sum of
selected top rows. At most 64 choices can share the same table. -/
def completionKey (word : UInt64) (selector : Nat) : Nat :=
  128 * selector + (matrixRowSum word selector.toUInt64).toNat

def completionInsert (table : CompletionTable) (word : UInt64) (i selector : Nat) : CompletionTable :=
  let k := completionKey word selector
  table.set! k (table[k]! ||| (1 <<< i.toUInt64))

def completionTable (choices : List UInt64) : CompletionTable :=
  choices.zipIdx.foldl (fun table (word, i) =>
    (List.range' 1 7).foldl (fun table selector => completionInsert table word i selector) table)
    (Array.replicate 1024 0)

def completionMatches (table : CompletionTable) (bottom : List (BitVec 7))
    (start : UInt64) (selector : Nat) : UInt64 :=
  let base := matrixRowSum start selector.toUInt64
  bottom.foldl (fun mask r =>
    mask ||| table[128 * selector + (base ^^^ r.toNat.toUInt64).toNat]!) 0

def bottomRowBasis (word : UInt64) : List (BitVec 7) :=
  (buildEchelon ([3,4,5,6].map fun i : UInt64 =>
    (matrixRow word i).toBitVec.setWidth 7)).map Pivot.row

/-- If the lower rows span zero, one, or two dimensions, respectively try
a dependence of the three upper rows, a dependence of each pair modulo
the lower row, or membership of every upper row in the lower span. -/
def completionMaskFor (table : CompletionTable) (start : UInt64) (basis : List (BitVec 7)) : UInt64 :=
  let test := completionMatches table (spanWords basis) start
  let a := test 1
  let b := test 2
  let c := test 4
  match basis.length with
  | 0 => a ||| b ||| c ||| test 3 ||| test 5 ||| test 6 ||| test 7
  | 1 => (a ||| b ||| test 3) &&& (a ||| c ||| test 5) &&& (b ||| c ||| test 6)
  | 2 => a &&& b &&& c
  | _ => 0

@[inline] def fastCompletionMatches (table : CompletionTable) (startRow : UInt64) (selector : Nat)
    (a b : UInt64) : UInt64 :=
  let k := 128 * selector
  let k0 := table[k + startRow.toNat]!
  if a == 0 then k0 else
    let k1 := k0 ||| table[k+(startRow ^^^ a).toNat]!
    if b == 0 then k1 else
      k1 ||| table[k+(startRow ^^^ b).toNat]! ||| table[k+(startRow ^^^ a ^^^ b).toNat]!

def fastCompletionMask (table : CompletionTable) (start : UInt64) : UInt64 :=
  let bottom := (start >>> 21) &&& 0xfffffff
  let p := selectPivotRow bottom
  let next := clearSelectedRow bottom p
  let q := selectPivotRow next
  if clearSelectedRow next q != 0 then 0 else
    let a := matrixRow start 0
    let b := matrixRow start 1
    let c := matrixRow start 2
    let test := fun i r => fastCompletionMatches table r i p q
    let z1 := test 1 a
    let z2 := test 2 b
    let z4 := test 4 c
    if q != 0 then z1 &&& z2 &&& z4
    else
      let z3 := test 3 (a ^^^ b)
      let z5 := test 5 (a ^^^ c)
      let z6 := test 6 (b ^^^ c)
      if p != 0 then (z1 ||| z2 ||| z3) &&& (z1 ||| z4 ||| z5) &&& (z2 ||| z4 ||| z6)
      else z1 ||| z2 ||| z4 ||| z3 ||| z5 ||| z6 ||| test 7 (a ^^^ b ^^^ c)


inductive CompletionFilter where
  | rows (table : CompletionTable)
  | lanes (packed : RowLanes)

@[inline] def CompletionFilter.mask (filter : CompletionFilter) (start : UInt64) : UInt64 :=
  match filter with
  | .rows table => fastCompletionMask table start
  | .lanes packed => matchRowLanes packed start

def buildCompletionFilter (choices : List UInt64) : CompletionFilter :=
  if choices.length ≤ 8 then .lanes (packRowLanes choices) else .rows (completionTable choices)

structure LastGroupBatch where
  projection : PreparedProjection
  filter : CompletionFilter

abbrev ProjectionSpace := List SearchWord × List (BitVec 7) × List (BitVec 7)

def prepareCompletion (choices tail : List SearchWord) (p : SearchProjection)
    (preceding : List (List SearchWord)) : Option LastGroupBatch :=
  let contributions := choices.map p.run
  if tail.all (fun w => p.run w == 0) && contributions.all (fun w => (w >>> 21) == 0) then
    some ⟨prepareProjection p preceding, buildCompletionFilter contributions⟩
  else none

def adaptCompletion (g : ProjectionSpace) (tail : List SearchWord) (base : SearchProjection)
    (preceding : List (List SearchWord)) : Option LastGroupBatch :=
  let columns := (buildEchelon (g.2.1.map (applyWordFast base.left))).map Pivot.row
  if columns.length > 3 then none else
    let pivots := buildEchelon columns
    let selectors := pivots.map fun p => (1 : BitVec 7) <<< p.column.val
    let top := selectors ++ List.replicate (3 - selectors.length) 0
    let bottom := (annihilatorRows columns).take 4
    let p : SearchProjection := {
      left := ofMatrixWord (matrixLeftProduct (matrixWord (packSearchRows (top ++ bottom))) (matrixWord base.left))
      rightTranspose := base.rightTranspose
    }
    prepareCompletion g.1 tail p preceding

def prepareCompletionsWith (group : ProjectionSpace) (tail : List ProjectionSpace)
    (preceding : List (List SearchWord)) (next : List SearchProjection) : List LastGroupBatch :=
  if group.1.length > 64 then []
  else if group.1.length ≤ 8 then
    if tail.length == 3 || tail.length == 4 then
      next.filterMap fun p =>
        if matrixWord p.left >>> 21 == 0 then prepareCompletion group.1 (tail.flatMap Prod.fst) p preceding
        else none
    else []
  else
    let identity : SearchWord := 0x1010101010101
    match tail with
    | [] => (adaptCompletion group [] ⟨identity, identity⟩ preceding).toList
    | [last] =>
      let leftOnly : SearchProjection := ⟨packSearchRows (annihilatorRows last.2.1), identity⟩
      let rightOnly : SearchProjection := ⟨identity, packSearchRows (annihilatorRows last.2.2)⟩
      [leftOnly,rightOnly].filterMap fun p => adaptCompletion group last.1 p preceding
    | _ => []

def prepareCompletions (group : ProjectionSpace) (tail : List ProjectionSpace)
    (preceding : List (List SearchWord)) : List LastGroupBatch :=
  prepareCompletionsWith group tail preceding
    (searchProjections (tail.map Prod.fst) (tail.map Prod.snd))

end Lemmata.GF128Rank

end

/-! ProjectedSearchCompute -/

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


def projectedHitsWith (budget : Nat) (steps : List CompletionPlanStep)
    (shifts : List SearchWord) : List ProjectedHit :=
  (spanWords shifts).flatMap fun f =>
    if f == 0 then [] else searchLowRank budget f (activateSearch steps f) [] (matrixWord f)

def projectedHits (budget : Nat) (groups : SplitBox) (shifts : List SearchWord) : List ProjectedHit :=
  projectedHitsWith budget (prepareCompletionPlan budget (groups.map projectionSpace) [] []) shifts

end Lemmata.GF128Rank

end

/-! DirectEdgesCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

def operatorActionTable (w : BitVec 49) : List (BitVec 7 × BitVec 7) :=
  List.ofFn (fun x : Fin 128 => (⟨x⟩, applyWord w ⟨x⟩))

def directEdgeEquations (table : List (BitVec 7 × BitVec 7)) (a b : BitVec 7) :
    List (BitVec 7 × Bool) :=
  table.filterMap fun (x,y) =>
    if y == 0 || y == a || y == b || y == a ^^^ b then some (x, y == a || y == a ^^^ b)
    else none

def checkRankTwoDirect (P E : BitVec 49) : Bool :=
  packedExactRank E == 2 && packedExactRank P == 2 + packedExactRank (P ^^^ E)

/-- Candidate rank-two direct summands of any packed binary operator.
The covectors are found by intersecting the preimage constraints. -/
def rankTwoDirectEdges (P : BitVec 49) : List (BitVec 49) :=
  let img := (packedImage P).filter (· != 0)
  let table := operatorActionTable P
  img.flatMap fun a => img.flatMap fun b =>
    if a == b then [] else
    (formsSolving (directEdgeEquations table a b)).flatMap fun f =>
      (formsSolving (directEdgeEquations table b a)).filterMap fun g =>
        let E := packedAtom a f ^^^ packedAtom b g
        if checkRankTwoDirect P E then some E else none

end Lemmata.GF128Rank

end

/-! TraceWordsCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The diagonal of the packed multiplication operator gives the field trace. -/
def traceWord (x : BitVec 7) : Bool :=
  (xorOfFn (n := 1) (fun i : Fin 7 => if (sliceWord x).getLsbD (8 * i.val) then 1 else 0)).getLsbD 0

/-- The form represented by a field element in the trace pairing. -/
def traceCovectorCalc (x : BitVec 7) : BitVec 7 :=
  packBits fun i : Fin 7 => traceWord (mulWord x ((1 : BitVec 7) <<< i.val))

/-- Images of the seven standard covectors under the inverse trace pairing. -/
def traceCovectorInv (f : BitVec 7) : BitVec 7 :=
  xorOfFn fun i : Fin 7 => if f.getLsbD i.val then
    ([1, 64, 32, 16, 8, 4, 2] : List (BitVec 7))[i.val]?.getD 0 else 0

/-- In the fixed basis the trace Gram matrix is a permutation matrix
equal to its inverse. -/
def traceCovector (x : BitVec 7) : BitVec 7 := traceCovectorInv x

def traceScaledMask (d x : BitVec 7) : BitVec 7 :=
  traceCovector (mulWord d x)

def traceScaledMasks : Array (Array (BitVec 7)) :=
  Array.ofFn fun d : Fin 128 => Array.ofFn fun x : Fin 128 => traceScaledMask ⟨d⟩ ⟨x⟩

@[inline] def traceScaledCached (d x : BitVec 7) : BitVec 7 :=
  traceScaledMasks[d.toNat]![x.toNat]!

@[csimp] theorem traceScaled_cache : @traceScaledMask = @traceScaledCached := by
  funext d x
  simp [traceScaledCached, traceScaledMasks, getElem!_pos, d.isLt, x.isLt]

def traceAxisColumn (d : BitVec 7) (j : Fin 7) : BitVec 7 :=
  mulWord (invWord d) (traceCovectorInv ((1 : BitVec 7) <<< j.val))

def traceAxisColumns : Array (Array (BitVec 7)) :=
  Array.ofFn fun d : Fin 128 => Array.ofFn fun j : Fin 7 => traceAxisColumn ⟨d⟩ j

@[inline] def traceAxisCached (d : BitVec 7) (j : Fin 7) : BitVec 7 :=
  traceAxisColumns[d.toNat]![j.val]!

@[csimp] theorem traceAxis_cache : @traceAxisColumn = @traceAxisCached := by
  funext d j
  simp [traceAxisCached, traceAxisColumns, getElem!_pos, d.isLt, j.isLt]

/-- Matrix-axis exchange, followed by conjugation by the reciprocal of the
normalized common term's trace representative. -/
def traceExchangeWord (common : BitVec 7) (w : BitVec 49) : BitVec 49 :=
  let d := traceCovectorInv common
  xorOfFn fun j : Fin 7 =>
    let originalColumn := packedColumn w j
    let column := traceAxisColumn d j
    let form := traceScaledMask d originalColumn
    packedAtom column form

end Lemmata.GF128Rank

end

/-! DirectEdgesFastCompute -/

@[expose] public section

namespace Lemmata.GF128Rank

structure PreimageTable where
  representatives : Array (Option (BitVec 7))
  kernel : BitVec 128

@[inline] def updatePreimageMasks (tab : PreimageTable) (p : BitVec 7 × BitVec 7) : PreimageTable :=
  let (x,y) := p
  if y == 0 then { tab with kernel := tab.kernel &&& ~~~(evaluatingForms x) }
  else { tab with representatives := tab.representatives.set! y.toNat (some x) }

def doubleActionTable (wt : UInt64) (ps : List (BitVec 7 × BitVec 7))
    (i : Fin 7) : List (BitVec 7 × BitVec 7) :=
  let v := (1 : BitVec 7) <<< i.val
  let c := applyTransposedFast wt v
  ps ++ ps.map fun (x,y) => (x ^^^ v,y ^^^ c)

/-- Build all actions by adjoining one binary coordinate at a time. -/
def generatedActionTable (w : BitVec 49) : List (BitVec 7 × BitVec 7) :=
  let wt := matrixTranspose (matrixWord w)
  (List.finRange 7).foldl (doubleActionTable wt) [(0,0)]

def operatorPreimageMasks (w : BitVec 49) : PreimageTable :=
  (generatedActionTable w).foldl updatePreimageMasks ⟨Array.replicate 128 none, ~~~0⟩

@[inline] def positiveMask (x : Option (BitVec 7)) : BitVec 128 :=
  (x.map evaluatingForms).getD (~~~0)

@[inline] def negativeMask (x : Option (BitVec 7)) : BitVec 128 :=
  (x.map (fun x => ~~~(evaluatingForms x))).getD (~~~0)

def directFormMask (tab : PreimageTable) (a b : BitVec 7) : BitVec 128 :=
  tab.kernel &&& positiveMask tab.representatives[a.toNat]! &&&
    negativeMask tab.representatives[b.toNat]!

def byteBitIndices : Array (List Nat) :=
  Array.ofFn fun b : Fin 256 => bitsetIndices 3 b.val

def maskFormsWord (word : UInt64) (offset : Nat) : Nat → List (BitVec 7)
  | 0 => []
  | n + 1 =>
    if word == 0 then []
    else
      (byteBitIndices[(word &&& 255).toNat]!.map (fun i => BitVec.ofNat 7 (offset + i))) ++
        maskFormsWord (word >>> 8) (offset + 8) n

def maskForms (mask : BitVec 128) : List (BitVec 7) :=
  maskFormsWord mask.toNat.toUInt64 0 8 ++ maskFormsWord (mask.toNat >>> 64).toUInt64 64 8

structure DirectEdgeCache where
  preimages : PreimageTable
  image : List (BitVec 7)

def prepareDirectEdges (word : BitVec 49) : DirectEdgeCache :=
  ⟨operatorPreimageMasks word, packedImage word⟩

/-- The extra endpoint, if present, constrains the image and covectors of
an edge that must strictly lower its rank. -/
structure RankDropCache where
  columns : BitVec 128
  covectors : BitVec 128

@[inline] def insertImageWord (mask : BitVec 128) (w : BitVec 7) : BitVec 128 :=
  mask ||| ((1 : BitVec 128) <<< w.toNat)

def prepareRankDrop (cache : DirectEdgeCache) : RankDropCache :=
  ⟨cache.image.foldl insertImageWord 0, cache.preimages.kernel⟩

@[inline] def RankDropCache.hasColumn (Q : RankDropCache) (a : BitVec 7) : Bool :=
  Q.columns.getLsbD a.toNat

def rankDropImage (Q : RankDropCache) (a b : BitVec 7) : Bool :=
  Q.hasColumn a || Q.hasColumn b || Q.hasColumn (a ^^^ b)

def rankDropFormMask (Q : RankDropCache) (a b : BitVec 7) : BitVec 128 :=
  if Q.hasColumn a && Q.hasColumn b then ~~~0 else Q.covectors

/-- Cache the preimage constraints once per operator. The optional second
operator requires the edge to be direct at both endpoints. -/
def rankTwoEdgesConstrained (P : DirectEdgeCache) (Q W : Option DirectEdgeCache) : List (BitVec 49) :=
  let tab := P.preimages
  let other := Q.map DirectEdgeCache.preimages
  let otherImage := Q.map DirectEdgeCache.image
  let weak := W.map prepareRankDrop
  let img := (P.image.filter (· != 0)).filter fun a =>
    otherImage.all fun img => img.contains a
  img.flatMap fun a => img.flatMap fun b =>
    if b ≤ a || a ^^^ b ≤ b then [] else
    if !(weak.all fun target => rankDropImage target a b) then [] else
    let permit := (weak.map fun target => rankDropFormMask target a b).getD (~~~0)
    let mask (x y : BitVec 7) :=
      directFormMask tab x y &&& ((other.map fun ot => directFormMask ot x y).getD (~~~0)) &&& permit
    let fs := maskForms (mask a b)
    if fs.isEmpty then [] else
    let gs := maskForms (mask b a)
    fs.flatMap fun f => gs.map fun g => packedAtomFast a f ^^^ packedAtomFast b g

@[inline] def rankTwoEdgesCached (P : DirectEdgeCache) (Q : Option DirectEdgeCache) : List (BitVec 49) :=
  rankTwoEdgesConstrained P Q none

def rankTwoEdgesFast (P : BitVec 49) (Q : Option (BitVec 49)) : List (BitVec 49) :=
  rankTwoEdgesCached (prepareDirectEdges P) (Q.map prepareDirectEdges)

end Lemmata.GF128Rank

end
