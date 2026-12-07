module

public import Lemmata.GF128Rank.SmallRankCompute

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
