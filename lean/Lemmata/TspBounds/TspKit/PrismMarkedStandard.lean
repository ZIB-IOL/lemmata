module

public import Lemmata.TspBounds.TspKit.PrismMarkedTransfer
public import Lemmata.TspBounds.TspKit.PrismStrataCharts
public import Lemmata.TspBounds.TspKit.PrismStrataBudget

@[expose] public section

namespace Lemmata.TspBounds

/-! Common LP and real SDP formulation bounds for the true optimum
over tours. This endpoint uses the junction test and the six
verified covers of the label space. -/
noncomputable section
namespace Prism.Strata.Marked
open TspKit

theorem covered : Covered := fun w => enough w

theorem allows : AllowsMarked markedSaving := by
  unfold AllowsMarked target
  linarith only [marked_slack]

theorem symmetric_metric_tsp :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      TspKit.Output N c 1.03504016 :=
  of_marked covered allows marked_budget

end Prism.Strata.Marked
