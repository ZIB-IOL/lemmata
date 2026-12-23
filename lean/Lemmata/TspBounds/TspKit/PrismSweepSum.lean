module

public import Lemmata.TspBounds.TspKit.PrismSweepRecord

@[expose] public section

namespace Lemmata.TspBounds

/-! Add completed branches, leaving the full sweep opaque. -/
namespace Prism.Tensor.Pack

theorem assemble {m r a0 a1 a2 a3 a4 a5 a6 a7 : ℕ}
    (h0 : branch m 0 = a0)
    (h1 : branch m 1 = a1)
    (h2 : branch m 2 = a2)
    (h3 : branch m 3 = a3)
    (h4 : branch m 4 = a4)
    (h5 : branch m 5 = a5)
    (h6 : branch m 6 = a6)
    (h7 : branch m 7 = a7)
    (z : Nat.add (Nat.add (Nat.add a0 a1) (Nat.add a2 a3))
        (Nat.add (Nat.add a4 a5) (Nat.add a6 a7)) = r) :
    result m = r := by
  rw [result_eq,eight,h0,h1,h2,h3,h4,h5,h6,h7]
  exact z

end Prism.Tensor.Pack
