module

public import Lemmata.TspBounds.TspKit.Ten.DotData

@[expose] public section

namespace Lemmata.TspBounds

namespace Prism.Tensor.Pack.Ten.Dot
open TspKit.FiniteCheck
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem piece0 : between 0 190 passes = true := by decide +kernel
private theorem piece190 : between 190 380 passes = true := by decide +kernel
private theorem piece380 : between 380 570 passes = true := by decide +kernel
private theorem piece570 : between 570 760 passes = true := by decide +kernel
private theorem piece760 : between 760 950 passes = true := by decide +kernel
private theorem piece950 : between 950 1140 passes = true := by decide +kernel
private theorem piece1140 : between 1140 1330 passes = true := by decide +kernel
private theorem piece1330 : between 1330 1520 passes = true := by decide +kernel
private theorem piece1520 : between 1520 1710 passes = true := by decide +kernel
private theorem piece1710 : between 1710 1716 passes = true := by decide +kernel
theorem rows_ok : Holds 0 1716 passes :=
  TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece0) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece190) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece380) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece570) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece760) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece950) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece1140) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece1330) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece1520) (TspKit.FiniteCheck.slice piece1710)))))))))
end Prism.Tensor.Pack.Ten.Dot
