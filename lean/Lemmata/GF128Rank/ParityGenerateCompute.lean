module

public import Lemmata.GF128Rank.ParityOrbitCompute
public import Std.Data.HashMap.Basic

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
