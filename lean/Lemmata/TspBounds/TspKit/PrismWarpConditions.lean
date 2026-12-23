module

public import Lemmata.TspBounds.TspKit.PrismWarpCompare
public import Lemmata.TspBounds.TspKit.PrismWarpTests
public import Lemmata.TspBounds.TspKit.PrismWarpGrid

@[expose] public section

namespace Lemmata.TspBounds

/-! All 46,656 pairs of coefficient comparisons and the application
of the shifted moment to the same polynomial certificate. -/
namespace Prism.Warp
open Tensor.Pack Tensor.Pack.Quad
theorem conditions : Conditions := Basis.of_tests Basis.done

theorem of_prices {W D target} (h : Aligned W) (e : Valid D) (hp : PriceBound target) :
    ListBound target := scalar_many conditions h e hp

end Prism.Warp
