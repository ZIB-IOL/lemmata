module

public import Lemmata.GF128Rank.PackedOperators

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
