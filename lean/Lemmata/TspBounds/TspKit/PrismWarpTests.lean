module

public import Lemmata.TspBounds.TspKit.Warp.Test00
public import Lemmata.TspBounds.TspKit.Warp.Test01
public import Lemmata.TspBounds.TspKit.Warp.Test02
public import Lemmata.TspBounds.TspKit.Warp.Test03
public import Lemmata.TspBounds.TspKit.Warp.Test04
public import Lemmata.TspBounds.TspKit.Warp.Test05
public import Lemmata.TspBounds.TspKit.Warp.Test06
public import Lemmata.TspBounds.TspKit.Warp.Test07

@[expose] public section

namespace Lemmata.TspBounds

/-! Produced by Envelope/testgen.py. -/
namespace Prism.Warp.Basis
open Tensor
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 8192

theorem done (d : Signs) : ∀ i, run d i = true := by
  have he : d = ![d 0,d 1,d 2,d 3,d 4] := by funext i;fin_cases i <;> rfl
  rw [he]
  cases d 0 <;> cases d 1 <;> cases d 2 <;> cases d 3 <;> cases d 4
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31
end Prism.Warp.Basis
