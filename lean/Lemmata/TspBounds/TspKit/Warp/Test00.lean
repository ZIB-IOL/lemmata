module

public import Lemmata.TspBounds.TspKit.PrismWarpTest

@[expose] public section

namespace Lemmata.TspBounds

/-! Produced by Envelope/testgen.py. -/
namespace Prism.Warp.Basis
open Tensor
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 8192
lemma pass0 : ∀ i, run ![false,false,false,false,false] i = true := by decide +kernel
lemma pass1 : ∀ i, run ![false,false,false,false,true] i = true := by decide +kernel
lemma pass2 : ∀ i, run ![false,false,false,true,false] i = true := by decide +kernel
lemma pass3 : ∀ i, run ![false,false,false,true,true] i = true := by decide +kernel
end Prism.Warp.Basis
