module

public import Lemmata.TspBounds.TspKit.Ten.DotData

@[expose] public section

namespace Lemmata.TspBounds

namespace Prism.Tensor.Pack.Ten.Dot
open TspKit.FiniteCheck
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem piece0 : between 0 2 (fun a => every 8 (checkR a)) = true := by decide +kernel
private theorem piece2 : between 2 4 (fun a => every 8 (checkR a)) = true := by decide +kernel
private theorem piece4 : between 4 6 (fun a => every 8 (checkR a)) = true := by decide +kernel
private theorem piece6 : between 6 8 (fun a => every 8 (checkR a)) = true := by decide +kernel
theorem right_ok : Holds 0 8 (fun a => every 8 (checkR a)) :=
  TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece0) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece2) (TspKit.FiniteCheck.join (TspKit.FiniteCheck.slice piece4) (TspKit.FiniteCheck.slice piece6)))
theorem lhs_ok : every 330 checkL = true := by decide +kernel
end Prism.Tensor.Pack.Ten.Dot
