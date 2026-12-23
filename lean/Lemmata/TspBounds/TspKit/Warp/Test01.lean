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
lemma pass4 : ∀ i, run ![false,false,true,false,false] i = true := by decide +kernel
lemma pass5 : ∀ i, run ![false,false,true,false,true] i = true := by decide +kernel
lemma pass6 : ∀ i, run ![false,false,true,true,false] i = true := by decide +kernel
lemma pass7 : ∀ i, run ![false,false,true,true,true] i = true := by decide +kernel
end Prism.Warp.Basis
