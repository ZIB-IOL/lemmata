module

public import Lemmata.GF128Rank.PackedPrimitives
public import Init.Data.UInt.Bitwise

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

/-- At most four packed output vectors for a matrix of rank two. -/
def packedImage (w : BitVec 49) : List (BitVec 7) :=
  (spanWords (List.ofFn (packedColumn w))).eraseDups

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
