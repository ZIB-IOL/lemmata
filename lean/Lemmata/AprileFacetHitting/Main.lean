module

public import Lemmata.AprileFacetHitting.ChainShore
public import Lemmata.AprileFacetHitting.CycleGluing
public import Lemmata.AprileFacetHitting.FractionalPyramid
public import Lemmata.AprileFacetHitting.Torus
public import Lemmata.AprileFacetHitting.Pyramid

@[expose] public section

namespace Lemmata.AprileFacetHitting

open scoped Classical

-- DOCS_BEGIN_MAIN
/-- The integral and fractional lower bounds for the selected subtour rows of a square grid.
The floor factors count independent bands and gates per band. -/
theorem square_tree_bounds (n : ℕ) (hn : 4 ≤ n)
    (C : Finset (TreesOf (PlanarSteinerXC.grid n))) (a : TreesOf (PlanarSteinerXC.grid n) → ℝ)
    (hC : Hits (fun (w : Choices ((n-1)/5) ((n-4)/3)) (T : TreesOf (PlanarSteinerXC.grid n)) =>
      Tight T.1 (gridShore w)) C)
    (ha : FractionalCover (fun (w : Choices ((n-1)/5) ((n-4)/3)) (T : TreesOf (PlanarSteinerXC.grid n)) =>
      Tight T.1 (gridShore w)) a) :
    2^(((n-1)/5)*((n-4)/3)) ≤ C.card ∧ (2 : ℝ)^(((n-1)/5)*((n-4)/3)) ≤ ∑ T, a T :=
  ⟨rectangle_integral (by omega) (by omega) C hC, square_fractional n hn a ha⟩
-- DOCS_END_MAIN

end Lemmata.AprileFacetHitting
