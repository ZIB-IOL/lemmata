module

public import Lemmata.GF128Rank.ResidualCatalogueCompute

@[expose] public section

namespace Lemmata.GF128Rank

structure ResidualShardRecord where
  tail : List Nat
  witnesses : List Nat

/-- The witness alphabet is A–Z, a–z, 0–9, + and /. Each word uses ten
six-bit digits, least significant digit first. -/
def residualDigit (c : UInt8) : UInt64 :=
  let n := c.toUInt64
  if 65 ≤ n && n ≤ 90 then n - 65
  else if 97 ≤ n && n ≤ 122 then n - 71
  else if 48 ≤ n && n ≤ 57 then n + 4
  else if n == 43 then 62 else 63

def decodeResidualWords (encoded : String) : List Nat :=
  let (words, _, _) := encoded.toUTF8.foldl (fun (words, word, shift) byte =>
    let next := word ||| (residualDigit byte <<< shift)
    if shift == 54 then (next.toNat :: words, 0, 0)
    else (words, next, shift + 6)) (([] : List Nat), (0 : UInt64), (0 : UInt64))
  words.reverse

/-- Propose inverse images by enumerating the graph of the supplied map.
The equivalence test still checks the inverse on each basis vector. -/
def residualInverse (images : List (BitVec 6)) : List (BitVec 6) :=
  let graph := images.zipIdx.foldl (fun pairs (image, i) =>
    let u : BitVec 6 := 1 <<< i
    pairs ++ pairs.map (fun (x, y) => (x ^^^ u, y ^^^ image)))
    ([(0, 0)] : List (BitVec 6 × BitVec 6))
  let table := graph.foldl (fun tbl (x, y) => tbl.set! y.toNat x) (Array.replicate 64 0)
  (List.finRange 6).map fun i => table[1 <<< i.val]!

/-- Pack the three five-bit lift labels, a six-bit representative index, and
the six column images of a coordinate map, in low-to-high order. -/
def unpackResidualWitness (record : Nat) : ResidualLiftRecord :=
  let forward := (List.range 6).map fun i => BitVec.ofNat 6 (record >>> (21 + 6 * i))
  ⟨BitVec.ofNat 5 record, BitVec.ofNat 5 (record >>> 5), BitVec.ofNat 5 (record >>> 10),
    (record >>> 15) &&& 63, forward, residualInverse forward⟩

def checkResidualShard (reps : List (List (BitVec 6))) (records : List ResidualShardRecord) : Bool :=
  records.all fun row =>
    checkResidualCatalogue (fun i => BitVec.ofNat 4 (row.tail[i.val]?.getD 0))
      reps (row.witnesses.map unpackResidualWitness)

end Lemmata.GF128Rank
