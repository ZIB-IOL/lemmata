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
lemma pass8 : ∀ i, run ![false,true,false,false,false] i = true := by decide +kernel
lemma pass9 : ∀ i, run ![false,true,false,false,true] i = true := by decide +kernel
lemma pass10 : ∀ i, run ![false,true,false,true,false] i = true := by decide +kernel
lemma pass11 : ∀ i, run ![false,true,false,true,true] i = true := by decide +kernel
end Prism.Warp.Basis
