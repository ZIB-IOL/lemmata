module

public import Lemmata.TspBounds.TspKit.Ten.Scalar
public import Lemmata.TspBounds.TspKit.Ten.DotRead
public import Lemmata.TspBounds.TspKit.Ten.Plans
public import Lemmata.TspBounds.TspKit.PrismAligned

@[expose] public section

namespace Lemmata.TspBounds

/-! The shared price tree, checked table and conditional certificate
give the same label dichotomy used by the marked prism. -/
namespace Prism.Strata
theorem enough {L : Type} [Fintype L] [Nonempty L] (w : L → Scalar.Label) : Enough w :=
  Shared.sufficient Shared.allPlans Tensor.Pack.Quad.Fixed.aligned Tensor.Pack.Ten.Dot.fees w
end Prism.Strata
