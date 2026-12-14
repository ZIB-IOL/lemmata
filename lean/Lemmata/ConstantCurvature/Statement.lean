module

public import Lemmata.ConstantCurvature.Defs.Geodesics
public import Lemmata.ConstantCurvature.Defs.Scaled

@[expose] public section

/-!
# Statements: spaces of constant curvature

The statements about the hyperboloid model: its points, the tangent frame, the distance, the
logarithm, the exponential map, the geodesics, the parallel transport and the law of cosines;
the three comparison inequalities of the core for hyperbolic space; and the scaling of a
geodesic space, which gives the hyperbolic spaces of every negative curvature. The instances
that make `Hyperbolic V` and `Scaled s M` metric spaces, geodesic spaces in the sense of the
core and spaces with an exponential map are in `Defs`.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace
open Lemmata.Riemannian

universe u v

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

/-! ### Scaling -/

/-- **The scaled space.** In `Scaled s M` the distance is `s` times the distance of `M`, the
logarithm is `s` times the logarithm of `M`, and the points of geodesics and the transport are
those of `M`. -/
def ScaledSpec : Prop :=
  ∀ {s : ℝ} [Fact (0 < s)] {M : Type u} [MetricSpace M] {T : M → Type v}
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    (x y : Scaled s M) (t : ℝ) (a : T x.point),
    dist x y = s * dist x.point y.point ∧ logMap x y = s • logMap x.point y.point ∧
    (geodesic x y t).point = geodesic x.point y.point t ∧
    transport x y a = transport x.point y.point a

/-- **The exponential map of the scaled space**: `exp_x a` is the point `exp_x (a / s)` of
`M`. -/
def ScaledExponential : Prop :=
  ∀ {s : ℝ} [Fact (0 < s)] {M : Type u} [MetricSpace M] {T : M → Type v}
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    [HasExpMap M T] (x : Scaled s M) (a : T x.point),
    (expMap x a).point = expMap x.point (s⁻¹ • a)

/-- **The constants of the scaled space**: `ζ` and `δ` for the curvature `κ / s²` at the
distance `r` are `ζ` and `δ` for the curvature `κ` at the distance `r / s`. -/
def ScaledConstants : Prop :=
  ∀ (s κ r : ℝ), 0 < s →
    zeta (κ / s ^ 2) r = zeta κ (r / s) ∧ delta (κ / s ^ 2) r = delta κ (r / s)

/-- **Scaling divides the curvature bounds by `s²`.** Each of the three comparison inequalities
for `M` and the curvature bounds `κmin`, `κmax` gives the same inequality for `Scaled s M` and
the bounds `κmin / s²`, `κmax / s²`. -/
def ScaledCurvature : Prop :=
  ∀ {s : ℝ} [Fact (0 < s)] {M : Type u} [MetricSpace M] {T : M → Type v}
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    (κmin κmax : ℝ),
    (CosineUpper M κmin → CosineUpper (Scaled s M) (κmin / s ^ 2)) ∧
    (CosineLower M κmax → CosineLower (Scaled s M) (κmax / s ^ 2)) ∧
    (HessianBound M κmin κmax → HessianBound (Scaled s M) (κmin / s ^ 2) (κmax / s ^ 2)) ∧
    (CurvatureBounds M κmin κmax →
      CurvatureBounds (Scaled s M) (κmin / s ^ 2) (κmax / s ^ 2))

/-- **Hyperbolic space of curvature `-1 / s²`.** The hyperbolic space scaled by `s` satisfies
the three comparison inequalities for all curvature bounds `κmin ≤ -1 / s² ≤ κmax`. -/
def HyperbolicCurvature : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : ℝ) [Fact (0 < s)]
    (κmin κmax : ℝ), κmin ≤ -(1 / s ^ 2) → -(1 / s ^ 2) ≤ κmax →
      CurvatureBounds (Scaled s (Hyperbolic V)) κmin κmax

/-- **A model space for every nonpositive curvature.** For every real inner product space `V`
and every `κ ≤ 0` there is a geodesic space with an exponential map, with the tangent space `V`
at every point, that satisfies the three comparison inequalities for the curvature bounds `κ`
and `κ`. -/
def ExistsModelSpace : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (κ : ℝ), κ ≤ 0 →
    ∃ (M : Type u) (_ : MetricSpace M) (_ : GeodesicSpace M (fun _ => V))
      (_ : HasExpMap M (fun _ => V)), CurvatureBounds M κ κ

/-- **Products.** The product of two hyperbolic spaces, of the curvatures `-1 / s²` and
`-1 / s'²`, and the product of a hyperbolic space with a Euclidean space satisfy the three
comparison inequalities for all curvature bounds `κmin`, `κmax` with `κmin` at most the
curvatures of the factors and `κmax ≥ 0`. -/
def HyperbolicProduct : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type v}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (s s' : ℝ) [Fact (0 < s)] [Fact (0 < s')]
    (κmin κmax : ℝ), κmin ≤ -(1 / s ^ 2) → κmin ≤ -(1 / s' ^ 2) → 0 ≤ κmax →
      CurvatureBounds (GProd (Scaled s (Hyperbolic V)) (Scaled s' (Hyperbolic W))) κmin κmax ∧
      CurvatureBounds (GProd (Scaled s (Hyperbolic V)) W) κmin κmax

end Lemmata.ConstantCurvature
