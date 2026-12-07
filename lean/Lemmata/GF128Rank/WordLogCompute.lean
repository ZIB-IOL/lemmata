module

public import Init.Data.UInt.Bitwise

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
