module

public import Lemmata.GF128Rank.Residual13Compute

@[expose] public section

namespace Lemmata.GF128Rank

structure ResidualLiftRecord where
  a : BitVec 5
  b : BitVec 5
  c : BitVec 5
  target : Nat
  forward : List (BitVec 6)
  backward : List (BitVec 6)

def checkResidualRecord (tail : Fin 5 → BitVec 4) (reps : List (List (BitVec 6)))
    (r : ResidualLiftRecord) : Bool :=
  if h : r.target < reps.length then
    checkColumnEquivalence (normalizeResidual13 tail r.a r.b r.c) (reps[r.target]'h)
      (fun i => r.forward[i.val]?.getD 0) (fun i => r.backward[i.val]?.getD 0)
  else false

def checkResidualCatalogue (tail : Fin 5 → BitVec 4) (reps : List (List (BitVec 6)))
    (rows : List ResidualLiftRecord) : Bool :=
  (maskWords 5).all (fun a =>
    checkResidual13Shard tail a ((rows.filter (·.a == a)).map fun r => (r.b,r.c))) &&
    rows.all (checkResidualRecord tail reps)

end Lemmata.GF128Rank
