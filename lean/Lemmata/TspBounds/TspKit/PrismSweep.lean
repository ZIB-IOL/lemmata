module

public import Lemmata.TspBounds.TspKit.PrismShortProduct
public import Lemmata.TspBounds.TspKit.PrismTangentGroup

@[expose] public section

namespace Lemmata.TspBounds

/-! Compact enumeration of a histogram. The three exterior
coordinates are accumulated in 35 fields, each carrying a count. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev J := Fin 35
def rimTag (i j k : C) :=
  let pos := Nat.add (Nat.mul 25 i.val) (Nat.add (Nat.mul 5 j.val) k.val)
  Nat.land (Nat.shiftRight 3194668694909478472970256133653446279002416094946086579457495719777265545349119006913129778322616649366058689982782632768753692894051569673988541503865597626612960256706826531125613364562962537054418892321545551612654775967808 (Nat.mul 6 pos)) 63
def mark : ℕ := 4722366482869645213696
def bits : ℕ := 104
def space : ℕ := 2^104
def eight (f : A → ℕ) :=
  (Nat.add (Nat.add (Nat.add (f 0)
    (f 1))
    (Nat.add (f 2)
    (f 3)))
    (Nat.add (Nat.add (f 4)
    (f 5))
    (Nat.add (f 6)
    (f 7))))

def one (i : A) := Nat.shiftLeft 1 (Nat.mul 3 i.val)
def absent (m : ℕ) (i : A) := Nat.beq (Nat.land m (Nat.mul 7 (one i))) 0

end Prism.Tensor.Pack
