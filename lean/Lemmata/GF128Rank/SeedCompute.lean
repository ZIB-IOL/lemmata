module

public import Lemmata.GF128Rank.PackedOperators

@[expose] public section

namespace Lemmata.GF128Rank

/-- A three-by-three projection and its proposed images on all generators. -/
structure ProjectionEntry where
  left : BitVec 21
  right : BitVec 21
  images : List (BitVec 9)

def checkProjectionEntry (generators : List (BitVec 49)) (e : ProjectionEntry) : Bool :=
  e.images == generators.map (projectPacked (l := 3) (r := 3) e.left e.right)

/-- Apply the choices choices to a sequence of packed words. -/
def chosenXor {n : Nat} : List Bool → List (BitVec n) → BitVec n
  | b :: bs, x :: xs => (if b then x else 0) ^^^ chosenXor bs xs
  | _, _ => 0

/-- The suffix images certify annihilation, while the choices XOR gives the
projected affine base. -/
def checkSharedPrune (e : ProjectionEntry) (choices : List Bool) : Bool :=
  (e.images.drop choices.length).all (fun w => w == 0) &&
    !packedRankLETwo (List.ofFn (packedRows (m := 3) (n := 3) (chosenXor choices e.images)))

/-- The tree refers to reusable projections by index and uses direct leaves
where a projection does not suffice. -/
inductive SharedLowRankCover where
  | direct
  | project (index : Nat)
  | split (zero one : SharedLowRankCover)

def runSharedTree (gs : List (BitVec 49)) (table : List ProjectionEntry) :
    SharedLowRankCover → List Bool → List (BitVec 49) → Option (List (BitVec 49))
  | .direct, choices, rest => some ((affineWords (chosenXor choices gs) rest).filter testPackedRankTwo)
  | .project i, choices, _ => do
    let entry ← table[i]?
    if checkSharedPrune entry choices then some [] else none
  | .split t0 t1, choices, _ :: rest => do
    let r0 ← runSharedTree gs table t0 (choices ++ [false]) rest
    let r1 ← runSharedTree gs table t1 (choices ++ [true]) rest
    pure (r0 ++ r1)
  | .split _ _, _, [] => none

/-- A shared projection certificate for an external rank census. -/
structure SharedCoverCertificate where
  generators : List (BitVec 49)
  table : List ProjectionEntry
  tree : SharedLowRankCover

def runSharedExternalCover (small large : List (BitVec 49))
    (cert : SharedCoverCertificate) : Option (List (BitVec 49)) :=
  if checkSamePackedSpan large cert.generators &&
     cert.table.all (checkProjectionEntry cert.generators) then
    (runSharedTree cert.generators cert.table cert.tree [] cert.generators).map fun out =>
      out.filter (fun w => reduceEchelon (buildEchelon small) w != 0)
  else none

/-- Prefix encoding of a shared coverage tree. Tokens zero and one stand for
a direct leaf and a binary split. Higher values index the projection table. -/
def SharedLowRankCover.tokens : SharedLowRankCover → List Nat
  | .direct => [0]
  | .split a b => 1 :: (a.tokens ++ b.tokens)
  | .project i => [i + 2]

def readSharedTree : Nat → List Nat → Option (SharedLowRankCover × List Nat)
  | 0, _ | _, [] => none
  | _ + 1, 0 :: rest => some (.direct, rest)
  | fuel + 1, 1 :: rest => do
    let (a, rest) ← readSharedTree fuel rest
    let (b, rest) ← readSharedTree fuel rest
    pure (.split a b, rest)
  | _ + 1, (i + 2) :: rest => some (.project i, rest)

/-- Raw input for one seed check. The matrix word list is the lookup key for
using the checked exclusions in later enumeration proofs. -/
structure PackedSeedCertificate where
  rows : List (BitVec 49)
  generators : List (BitVec 49)
  words : List (BitVec 49)
  table : List ProjectionEntry
  tokens : List Nat

def checkSeedCensus (cert : PackedSeedCertificate) : Bool :=
  match readSharedTree cert.tokens.length cert.tokens with
  | some (t, []) =>
    match runSharedExternalCover cert.rows (addPackedSlices cert.rows)
      ⟨cert.generators, cert.table, t⟩ with
    | some found => found.all (fun w => cert.words.contains w)
    | none => false
  | _ => false

/-- Check the exact seed and slice-span dimensions, the rank-two census, and
its fibre incidences. -/
def checkPackedSeed (cert : PackedSeedCertificate) : Bool :=
  cert.rows.length == 14 &&
  (buildEchelon cert.rows).length == 14 &&
  (buildEchelon (addPackedSlices cert.rows)).length == 18 &&
  cert.words.all (fun w => packedExactRank w == 2) &&
  checkIncidences (incidenceEntriesFromWords cert.rows cert.words) &&
  checkSeedCensus cert

end Lemmata.GF128Rank
