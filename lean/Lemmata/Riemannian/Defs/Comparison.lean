module

public import Lemmata.Riemannian.Defs.Constants
public import Lemmata.Riemannian.Defs.Space

@[expose] public section

/-!
# The comparison inequalities

Curvature enters the entries on Riemannian optimization through three inequalities for the
function `y ↦ d(y, p)² / 2`, whose gradient at `y` is `-logMap y p`.

* `CosineUpper M κ`: the cosine inequality of Zhang and Sra for a lower bound `κ` on the
  curvature.
* `CosineLower M κ`: the reverse cosine inequality for an upper bound `κ` on the curvature.
* `HessianBound M κmin κmax`: the bound on the transported logarithm that both bounds give.

On a uniquely geodesic Riemannian manifold with sectional curvature in `[κmin, κmax]` the first
is a consequence of Toponogov's theorem, and the other two of the comparison theorem for the
Hessian of the distance function. They are hypotheses of the theorems that use them.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v

variable (M : Type u) [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **The upper cosine inequality** for a lower bound `κ` on the curvature: for all points
`x`, `y`, `p`,
`2 ⟪logMap x y, logMap x p⟫ ≤ ζ_{d(x,p)} d(x,y)² + d(x,p)² - d(y,p)²`.
In Euclidean space this is the law of cosines, with equality and `ζ = 1`. -/
def CosineUpper (κ : ℝ) : Prop :=
  ∀ x y p : M, 2 * ⟪logMap x y, logMap x p⟫ ≤
    zeta κ (dist x p) * dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2

/-- **The lower cosine inequality** for an upper bound `κ` on the curvature: for all points
`x`, `y`, `p` and every `D` that bounds the distance from `p` to the points of the geodesic from
`x` to `y`, with `D √κ < π` if `κ > 0`,
`δ_D d(x,y)² + d(x,p)² - d(y,p)² ≤ 2 ⟪logMap x y, logMap x p⟫`. -/
def CosineLower (κ : ℝ) : Prop :=
  ∀ x y p : M, ∀ D : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) →
    (0 < κ → D * √κ < Real.pi) →
      delta κ D * dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2 ≤
        2 * ⟪logMap x y, logMap x p⟫

/-- **The Hessian bound** for curvature in `[κmin, κmax]`: for all points `x`, `y`, `p` and every
`D` that bounds the distance from `p` to the points of the geodesic from `x` to `y`, with
`D √κmax < π` if `κmax > 0`,
`‖transport y x (logMap y p) - logMap x p + ((ζ_D + δ_D)/2) • logMap x y‖ ≤ ((ζ_D - δ_D)/2) d(x,y)`.
It says that along the geodesic the gradient `-logMap · p` of `d(·, p)² / 2` changes like that of
a function whose Hessian lies between `δ_D` and `ζ_D`. -/
def HessianBound (κmin κmax : ℝ) : Prop :=
  ∀ x y p : M, ∀ D : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) →
    (0 < κmax → D * √κmax < Real.pi) →
      ‖transport y x (logMap y p) - logMap x p +
          ((zeta κmin D + delta κmax D) / 2) • logMap x y‖ ≤
        (zeta κmin D - delta κmax D) / 2 * dist x y

/-- **Curvature bounds**: the three comparison inequalities for curvature in `[κmin, κmax]`. -/
def CurvatureBounds (κmin κmax : ℝ) : Prop :=
  CosineUpper M κmin ∧ CosineLower M κmax ∧ HessianBound M κmin κmax

end Lemmata.Riemannian
