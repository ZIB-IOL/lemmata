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
lemma pass24 : ∀ i, run ![true,true,false,false,false] i = true := by decide +kernel
lemma pass25 : ∀ i, run ![true,true,false,false,true] i = true := by decide +kernel
lemma pass26 : ∀ i, run ![true,true,false,true,false] i = true := by decide +kernel
lemma pass27 : ∀ i, run ![true,true,false,true,true] i = true := by decide +kernel
end Prism.Warp.Basis
