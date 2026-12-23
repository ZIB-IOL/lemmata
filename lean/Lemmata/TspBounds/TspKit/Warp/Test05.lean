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
lemma pass20 : ∀ i, run ![true,false,true,false,false] i = true := by decide +kernel
lemma pass21 : ∀ i, run ![true,false,true,false,true] i = true := by decide +kernel
lemma pass22 : ∀ i, run ![true,false,true,true,false] i = true := by decide +kernel
lemma pass23 : ∀ i, run ![true,false,true,true,true] i = true := by decide +kernel
end Prism.Warp.Basis
