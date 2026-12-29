module

public import Lemmata.PolyhedralPPAD.Complexity.BitCode.Encoding

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
The bit-stack clock already certifies a Mathlib TM2 computation on the same
self-delimiting codes. FinTM2 supplies finite control, labels and stack indices.
The block certificate additionally gives finiteness of every stack alphabet.
-/

namespace Lemmata.PolyhedralPPAD
open Superstring.BitCode

variable {α β : Type} [Coded α] [Coded β]

/-- A polynomial-time TM2 witness with finite alphabets on all stacks. -/
def FiniteTM (f : α → β) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime bits bits f, ∀ k : M.tm.K, Finite (M.tm.Γ k)

/-- No simulation hypothesis or change of encoding is needed. -/
theorem Superstring.BitCode.Poly.finiteTM {f : α → β} (h : Poly f) : FiniteTM f :=
  RunsInPolyTime.certificate h

end Lemmata.PolyhedralPPAD
