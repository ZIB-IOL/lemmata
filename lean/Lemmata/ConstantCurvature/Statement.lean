module

public import Lemmata.ConstantCurvature.Defs.Geodesics

@[expose] public section

/-!
# Statements: hyperbolic space

The statements about the hyperboloid model: its points, the tangent frame, the distance, the
logarithm, the exponential map, the geodesics, the parallel transport and the law of cosines;
and the three comparison inequalities of the core for hyperbolic space. The instances that make
`Hyperbolic V` a metric space, a geodesic space in the sense of the core and a space with an
exponential map are in `Defs`.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace
open Lemmata.Riemannian

universe u

/-- **The points of the hyperboloid.** The vector of a point `x` satisfies `mink x x = -1` and
has a positive time coordinate; every such vector of `ℝ × V` is the vector of a point; and a
point is determined by its vector. -/
def HyperboloidPoints : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
    (∀ x : Hyperbolic V, mink x.vec x.vec = -1 ∧ 0 < x.vec.1) ∧
    (∀ ξ : ℝ × V, mink ξ ξ = -1 → 0 < ξ.1 → ∃ x : Hyperbolic V, x.vec = ξ) ∧
    Function.Injective (Hyperbolic.vec : Hyperbolic V → ℝ × V)

/-- **The reverse Cauchy–Schwarz inequality.** Two points have Minkowski product at most `-1`,
with equality only for equal points. -/
def ReverseCauchySchwarz : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    mink x.vec y.vec ≤ -1 ∧ (mink x.vec y.vec = -1 ↔ x = y)

/-- **The tangent frame.** The map `push x` takes `V` into the tangent space at `x`, the vectors
`ξ` with `mink x ξ = 0`; `pull x` is its inverse there; and on the tangent space `pull x` turns
the Minkowski form into the inner product of `V`. -/
def TangentFrame : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : Hyperbolic V),
    (∀ w : V, mink x.vec (x.push w) = 0 ∧ x.pull (x.push w) = w) ∧
    (∀ ξ : ℝ × V, mink x.vec ξ = 0 → x.push (x.pull ξ) = ξ) ∧
    (∀ ξ η : ℝ × V, mink x.vec ξ = 0 → mink x.vec η = 0 → ⟪x.pull ξ, x.pull η⟫ = mink ξ η)

/-- **The distance**: `cosh d(x, y) = -mink x y`. -/
def HyperbolicDistance : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    Real.cosh (dist x y) = -mink x.vec y.vec

/-- **The logarithm.** The ambient logarithm of `y` at `x` is tangent at `x` and has the square
`d(x, y)²`; the logarithm of the geodesic space is its image under `pull x`; and
`y = cosh d · x + (sinh d / d) · log_x y` with `d = d(x, y)`. -/
def HyperbolicLogarithm : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    mink x.vec (x.ambLog y) = 0 ∧ mink (x.ambLog y) (x.ambLog y) = dist x y ^ 2 ∧
    logMap x y = x.pull (x.ambLog y) ∧
    y.vec = Real.cosh (dist x y) • x.vec + (Real.sinh (dist x y) / dist x y) • x.ambLog y

/-- **The exponential map.** The point `exp_x w` is `cosh ‖w‖ · x + (sinh ‖w‖ / ‖w‖) · push x w`,
it has distance `‖w‖` from `x`, and the exponential map inverts the logarithm. -/
def HyperbolicExponential : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : Hyperbolic V) (w : V),
    (expMap x w).vec = Real.cosh ‖w‖ • x.vec + (Real.sinh ‖w‖ / ‖w‖) • x.push w ∧
    dist x (expMap x w) = ‖w‖ ∧ ∀ y : Hyperbolic V, expMap x (logMap x y) = y

/-- **The points of a geodesic.** For `x ≠ y` and `t ≥ 0`, with `d = d(x, y)`, the point at the
parameter `t` of the geodesic from `x` to `y` is
`(sinh ((1 - t) d) / sinh d) · x + (sinh (t d) / sinh d) · y`. -/
def HyperbolicGeodesic : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    dist x y ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      (geodesic x y t).vec =
        (Real.sinh ((1 - t) * dist x y) / Real.sinh (dist x y)) • x.vec +
          (Real.sinh (t * dist x y) / Real.sinh (dist x y)) • y.vec

/-- **Parallel transport.** The transport of the geodesic space is the ambient transport
`ξ ↦ ξ + (mink y ξ / (1 - mink x y)) (x + y)` between `push x` and `pull y`. The ambient
transport has values in the tangent space at `y`, preserves the Minkowski form on the tangent
space at `x`, fixes the vectors orthogonal to `y`, and takes the logarithm of `y` at `x` to minus
the logarithm of `x` at `y`. -/
def HyperbolicTransport : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    (∀ w : V, transport x y w = y.pull (x.ambTransport y (x.push w))) ∧
    (∀ ξ : ℝ × V, mink y.vec (x.ambTransport y ξ) = 0) ∧
    (∀ ξ η : ℝ × V, mink x.vec ξ = 0 → mink x.vec η = 0 →
      mink (x.ambTransport y ξ) (x.ambTransport y η) = mink ξ η) ∧
    (∀ ξ : ℝ × V, mink y.vec ξ = 0 → x.ambTransport y ξ = ξ) ∧
    x.ambTransport y (x.ambLog y) = -y.ambLog x

/-- **The hyperbolic law of cosines.** For three points `x`, `y`, `p`,
`cosh d(y, p) = cosh d(x, y) cosh d(x, p) - (sinh d(x, y) / d(x, y)) (sinh d(x, p) / d(x, p))
⟪log_x y, log_x p⟫`. The inner product of the logarithms is `d(x, y) d(x, p)` times the cosine of
the angle at `x`. -/
def HyperbolicLawOfCosines : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y p : Hyperbolic V),
    Real.cosh (dist y p) = Real.cosh (dist x y) * Real.cosh (dist x p) -
      Real.sinh (dist x y) / dist x y * (Real.sinh (dist x p) / dist x p) *
        ⟪logMap x y, logMap x p⟫

/-! ### The comparison inequalities -/

/-- **The trigonometric distance bound** in the hyperbolic plane of curvature `κ < 0`. Let `a`,
`b`, `c` be the sides of a triangle and `k` the cosine of the angle between the sides `a` and
`b`, so that the law of cosines
`cosh (√|κ| c) = cosh (√|κ| a) cosh (√|κ| b) - sinh (√|κ| a) sinh (√|κ| b) k` holds. Then
`a² + b² - 2 a b k ≤ c² ≤ ζ_b a² + b² - 2 a b k`. The upper bound is Lemma 18 and Corollary 19
of Zhang and Sra; the lower bound is the comparison with the Euclidean plane. -/
def TrigonometricDistanceBound : Prop :=
  ∀ (κ a b c k : ℝ), κ < 0 → 0 ≤ a → 0 ≤ b → 0 ≤ c → -1 ≤ k → k ≤ 1 →
    Real.cosh (√(-κ) * c) = Real.cosh (√(-κ) * a) * Real.cosh (√(-κ) * b) -
      Real.sinh (√(-κ) * a) * Real.sinh (√(-κ) * b) * k →
    a ^ 2 + b ^ 2 - 2 * a * b * k ≤ c ^ 2 ∧
      c ^ 2 ≤ zeta κ b * a ^ 2 + b ^ 2 - 2 * a * b * k

/-- **Hyperbolic space satisfies the upper cosine inequality** of the core for the curvature
`-1`: `2 ⟪log_x y, log_x p⟫ ≤ ζ_{d(x, p)} d(x, y)² + d(x, p)² - d(y, p)²` with
`ζ_r = r coth r`. -/
def HyperbolicCosineUpper : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], CosineUpper (Hyperbolic V) (-1)

/-- **Hyperbolic space satisfies the lower cosine inequality** of the core for the curvature
`-1`: `d(x, y)² + d(x, p)² - d(y, p)² ≤ 2 ⟪log_x y, log_x p⟫`. -/
def HyperbolicCosineLower : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], CosineLower (Hyperbolic V) (-1)

/-- **Hyperbolic space satisfies the Hessian bound** of the core for the curvature bounds `-1`
and `-1`: if `D` bounds the distance from `p` along the geodesic from `x` to `y`, then
`‖Γ_y^x log_y p - log_x p + ((ζ_D + 1) / 2) log_x y‖ ≤ ((ζ_D - 1) / 2) d(x, y)`. -/
def HyperbolicHessianBound : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
    HessianBound (Hyperbolic V) (-1) (-1)

/-- **The curvature bounds of hyperbolic space.** Hyperbolic space satisfies the three
comparison inequalities for every pair of curvature bounds `κmin ≤ -1 ≤ κmax`. -/
def HyperbolicCurvatureBounds : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (κmin κmax : ℝ),
    κmin ≤ -1 → -1 ≤ κmax → CurvatureBounds (Hyperbolic V) κmin κmax

end Lemmata.ConstantCurvature
