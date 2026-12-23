module

public import Lemmata.TspBounds.TspKit.PrismWalshTests

@[expose] public section

namespace Lemmata.TspBounds

/-! All 12,288 upper tests and 768 lower tests on the packet. -/
namespace Prism.Strata.Walsh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem ok0 : accept 0 = true := by decide +kernel
theorem ok1 : accept 1 = true := by decide +kernel
theorem ok2 : accept 2 = true := by decide +kernel
theorem ok3 : accept 3 = true := by decide +kernel
theorem ok4 : accept 4 = true := by decide +kernel
theorem ok5 : accept 5 = true := by decide +kernel

theorem checked (i) : accept i = true := by
  fin_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5

end Prism.Strata.Walsh
