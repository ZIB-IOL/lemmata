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
lemma pass12 : ∀ i, run ![false,true,true,false,false] i = true := by decide +kernel
lemma pass13 : ∀ i, run ![false,true,true,false,true] i = true := by decide +kernel
lemma pass14 : ∀ i, run ![false,true,true,true,false] i = true := by decide +kernel
lemma pass15 : ∀ i, run ![false,true,true,true,true] i = true := by decide +kernel
end Prism.Warp.Basis
