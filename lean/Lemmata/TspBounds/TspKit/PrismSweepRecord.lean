module

public import Lemmata.TspBounds.TspKit.PrismSweepHead

@[expose] public section

namespace Lemmata.TspBounds

/-! A checked row stores an exact packed integer, including counts.
Search order is immaterial to this certificate. -/
namespace Prism.Tensor.Pack

structure Checked where
  code : ℕ
  storage : ℕ
  ok : result code = storage

def earlier (i pivot : ℕ) (x y : Checked) :=
  bif Nat.ble (Nat.add i 1) pivot then x else y

end Prism.Tensor.Pack
