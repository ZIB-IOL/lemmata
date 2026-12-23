module

public import Lemmata.TspBounds.TspKit.PrismIndex
public import Lemmata.TspBounds.TspKit.HomogeneousBox

@[expose] public section

namespace Lemmata.TspBounds

/-! Generated constants for the row Fourier estimates.
They are inputs to the two inequalities and have no trusted status. -/
namespace Prism.Strata.Walsh
open Tensor
def down : Fin 6 → ℕ := ![
  0x84cb684cb6,
  0x79c4d84cb6,
  0x79c4d84cb6,
  0x79c4d85466,
  0x79c4d85466,
  0x79c4d79c4d]
def up : Fin 6 → ℕ := ![
  0x8bf2d69c4069c406021073bad6a2556a25573bad0000000000000000000000000000000000000000000000000000000000000000000000000000000096d3389e6a89e6a975fc7cba88a5038a503b665d,
  0x8bf2d69c40000000000073bad6a305000000000073bad69e3300000000005fcd46a4170000000000000000000089c6e7d20b00000000008a31c96d33000000000089e6a975fc00000000008a503b66a7,
  0x8bf2d0000069c400000073bad000006a305000000000089c6e000007d20b000008a31c0000096d3373bad0000069e33000005fcd4000006a417000000000089e6a00000975fc000008a50300000b66a7,
  0x8c41d6973f000000000000000000008a16f96820740c069a28000000000000000000007000696ad6740c055843000000000000000000008a31c96a747439669bc0000000000000000000008a503b6282,
  0x8c41d000006973f00000000008a16f0000096820740c0000005584300000000008a31c0000096a74740c00000069a280000000000700060000096ad6743960000069bc000000000008a50300000b6282,
  0x8c43700000000007d0b2736a3000000000096829740b800000000007d20b5f7c9000000000096ac9740b800000000007d20b5f7c9000000000096ac9743430000000000975fc5f9240000000000b6199]

def lower (i : Fin 6) (j : Bool) := Nat.land (Nat.shiftRight (down i) (Nat.mul 20 j.toNat)) 1048575
def upper (i : Fin 6) (s : Signs) := Nat.land (Nat.shiftRight (up i) (Nat.mul 20 (address s))) 1048575

def endpoint (i : Fin 6) (j : Bool) : Signs := fun r => decide (r = leg i j)
def cross (i : Fin 6) (s : Signs) := s (leg i false) ^^ s (leg i true)
def external (j : Weave.Color) (s : Signs) := s (outlet j)
def partner (i : Fin 6) (s : Signs) := shift s (shift (endpoint i false) (endpoint i true))
def join (s t : Signs) : Role → Bool := fun r => active s r || active t r
def triple (i : Fin 6) (s t : Signs) : Role → Bool :=
  fun r => join s t r || active (partner i s) r
end Prism.Strata.Walsh
