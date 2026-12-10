module

public import Lemmata.Riemannian.Defs.Comparison
public import Lemmata.Riemannian.Defs.Euclidean
public import Lemmata.Riemannian.Defs.Functions
public import Lemmata.Riemannian.Defs.Exponential
public import Lemmata.Riemannian.Defs.Saddle

@[expose] public section

/-!
# The results of the core, as statements without proofs

One proposition per result, about the objects of `Defs/`. `Main.lean` proves them; nothing here
depends on a proof.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v u' v'

/-! ### The geometric constants -/

/-- **Bounds for `ζ`.** For `r ≥ 0`: `ζ_r ≥ 1` and `r √|κ| ≤ ζ_r ≤ 1 + r √|κ|`. -/
def ZetaBounds : Prop :=
  ∀ κ r : ℝ, 0 ≤ r → 1 ≤ zeta κ r ∧ r * √(-κ) ≤ zeta κ r ∧ zeta κ r ≤ 1 + r * √(-κ)

/-- **`ζ` is increasing** in the distance. -/
def ZetaMonotone : Prop :=
  ∀ κ r s : ℝ, 0 ≤ r → r ≤ s → zeta κ r ≤ zeta κ s

/-- **Bounds for `δ`.** For `0 ≤ r ≤ s` with `s √κ < π` if `κ > 0`: `δ_s ≤ δ_r ≤ 1`. -/
def DeltaBounds : Prop :=
  ∀ κ r s : ℝ, 0 ≤ r → r ≤ s → (0 < κ → s * √κ < Real.pi) →
    delta κ s ≤ delta κ r ∧ delta κ r ≤ 1

/-- **The constants without curvature.** `ζ = 1` for `κ ≥ 0`, `δ = 1` for `κ ≤ 0`, and both are
`1` at distance zero. -/
def ConstantsFlat : Prop :=
  ∀ κ r : ℝ, (0 ≤ κ → zeta κ r = 1) ∧ (κ ≤ 0 → delta κ r = 1) ∧ zeta κ 0 = 1 ∧ delta κ 0 = 1

/-! ### Geodesics -/

/-- **The ends of a geodesic.** -/
def GeodesicEndpoints : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (x y : M),
    geodesic x y 0 = x ∧ geodesic x y 1 = y

/-- **Distances along a geodesic.** For `s, t ∈ [0, 1]`,
`d(γ(s), γ(t)) = |s - t| d(x, y)`. -/
def GeodesicDist : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (x y : M) (s t : ℝ),
    s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      dist (geodesic x y s) (geodesic x y t) = |s - t| * dist x y

/-- **The reversed geodesic and the parts of a geodesic.** For `s, t ∈ [0, 1]`, the geodesic from
`y` to `x` at `1 - t` is the geodesic from `x` to `y` at `t`, and the geodesic from `x` to the
point at parameter `t` is the first part of the geodesic from `x` to `y`. -/
def GeodesicParts : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (x y : M) (s t : ℝ),
    s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      geodesic y x (1 - t) = geodesic x y t ∧
        geodesic x (geodesic x y t) s = geodesic x y (s * t)

/-- **The logarithms at a point of a geodesic.** At the point `z` at parameter `t ∈ [0, 1]` of
the geodesic from `x` to `y`, with the transported velocity `v = transport x z (logMap x y)`:
`logMap z x = -t • v` and `logMap z y = (1 - t) • v`. -/
def LogMapAtGeodesic : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (x y : M) (t : ℝ),
    t ∈ Set.Icc (0 : ℝ) 1 →
      logMap (geodesic x y t) x = -(t • transport x (geodesic x y t) (logMap x y)) ∧
        logMap (geodesic x y t) y = (1 - t) • transport x (geodesic x y t) (logMap x y)

/-- **The transport back is the adjoint of the transport.** -/
def TransportAdjoint : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (x y : M) (u : T x) (w : T y),
    ⟪transport x y u, w⟫ = ⟪u, transport y x w⟫

/-! ### Euclidean space -/

/-- **Euclidean space has curvature zero.** In a real inner product space the three comparison
inequalities hold with `κmin = κmax = 0`. -/
def EuclideanCurvatureBounds : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], CurvatureBounds E 0 0

/-! ### Nonpositive curvature -/

/-- **The lower cosine inequality for `κ ≤ 0`**, without a bound on the distances. -/
def CosineLowerNonpos : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ x y p : M, dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2 ≤ 2 * ⟪logMap x y, logMap x p⟫

/-- **The squared distance is strongly convex along geodesics**, for `κ ≤ 0`: for `t ∈ [0, 1]`,
`d(p, γ(t))² ≤ (1 - t) d(p, x)² + t d(p, y)² - t (1 - t) d(x, y)²`. In particular
`d(p, γ(t)) ≤ max (d(p, x)) (d(p, y))`: balls are geodesically convex. -/
def SqDistGeodesic : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ (x y p : M) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      dist p (geodesic x y t) ^ 2 ≤
          (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - t * (1 - t) * dist x y ^ 2 ∧
        dist p (geodesic x y t) ≤ max (dist p x) (dist p y)

/-- **The logarithm does not increase distances**, for `κ ≤ 0`. -/
def LogMapNonexpansive : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ z x y : M, ‖logMap z x - logMap z y‖ ≤ dist x y

/-! ### Moving hyperplanes and quadratics -/

/-- **Moving hyperplanes, lower bound.** If `D` bounds the distances from `p` along the geodesic
from `x` to `y`, then `δ_D d(x,y)² ≤ ⟪logMap x y, logMap x p⟫ + ⟪logMap y x, logMap y p⟫`. -/
def MovingHyperplanesLower : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ →
    ∀ (x y p : M) (D : ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) →
      (0 < κ → D * √κ < Real.pi) →
        delta κ D * dist x y ^ 2 ≤
          ⟪logMap x y, logMap x p⟫ + ⟪logMap y x, logMap y p⟫

/-- **Moving hyperplanes, upper bound.** If `d(x, p) ≤ D` and `d(y, p) ≤ D`, then
`⟪logMap x y, logMap x p⟫ + ⟪logMap y x, logMap y p⟫ ≤ ζ_D d(x,y)²`. -/
def MovingHyperplanesUpper : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (x y p : M) (D : ℝ), dist x p ≤ D → dist y p ≤ D →
      ⟪logMap x y, logMap x p⟫ + ⟪logMap y x, logMap y p⟫ ≤ zeta κ D * dist x y ^ 2

/-- **Moving quadratics, upper bound.** Let `logMap x y = r • zx` with `0 ≤ r ≤ 1`, let
`zy = transport x y zx + logMap y x`, and let `ξ` be at least `ζ` at the distances `d(x, p)` and
`d(y, p)`. Then
`‖zy - logMap y p‖² + (ξ - 1) ‖zy‖² ≤ ‖zx - logMap x p‖² + (ξ - 1) ‖zx‖²`. -/
def MovingQuadraticsUpper : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (x y p : M) (zx : T x) (r ξ : ℝ), r ∈ Set.Icc (0 : ℝ) 1 → logMap x y = r • zx →
      zeta κ (dist x p) ≤ ξ → zeta κ (dist y p) ≤ ξ →
        ‖transport x y zx + logMap y x - logMap y p‖ ^ 2 +
            (ξ - 1) * ‖transport x y zx + logMap y x‖ ^ 2 ≤
          ‖zx - logMap x p‖ ^ 2 + (ξ - 1) * ‖zx‖ ^ 2

/-- **Moving quadratics, lower bound.** In the same situation, if `D` bounds the distances from
`p` along the geodesic from `x` to `y`, then
`‖zx - logMap x p‖² + (δ_D - 1) ‖zx‖² ≤ ‖zy - logMap y p‖² + (δ_D - 1) ‖zy‖²`. -/
def MovingQuadraticsLower : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ →
    ∀ (x y p : M) (zx : T x) (r D : ℝ), r ∈ Set.Icc (0 : ℝ) 1 → logMap x y = r • zx →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) → (0 < κ → D * √κ < Real.pi) →
        ‖zx - logMap x p‖ ^ 2 + (delta κ D - 1) * ‖zx‖ ^ 2 ≤
          ‖transport x y zx + logMap y x - logMap y p‖ ^ 2 +
            (delta κ D - 1) * ‖transport x y zx + logMap y x‖ ^ 2

/-- **Moving quadratics for transported vectors, upper bound.** Let `logMap x y = r • zx` with
`0 ≤ r < 1`, `zy = transport x y zx + logMap y x` and `ay = transport x y ax`. If `D` bounds the
distances from `p` along the geodesic from `x` to `y` and `ξ ≥ ζ_D`, then
`‖zy + ay - logMap y p‖² + (ξ - 1) ‖zy + ay‖² ≤ ‖zx + ax - logMap x p‖² + (ξ - 1) ‖zx + ax‖² +
((ξ - δ_D)/2) (r/(1 - r)) ‖ax‖²`. -/
def MovingQuadraticsInexactUpper : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    HessianBound M κmin κmax →
    ∀ (x y p : M) (zx ax : T x) (r ξ D : ℝ), r ∈ Set.Ico (0 : ℝ) 1 → logMap x y = r • zx →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) →
      (0 < κmax → D * √κmax < Real.pi) → zeta κmin D ≤ ξ →
        ‖transport x y zx + logMap y x + transport x y ax - logMap y p‖ ^ 2 +
            (ξ - 1) * ‖transport x y zx + logMap y x + transport x y ax‖ ^ 2 ≤
          ‖zx + ax - logMap x p‖ ^ 2 + (ξ - 1) * ‖zx + ax‖ ^ 2 +
            (ξ - delta κmax D) / 2 * (r / (1 - r)) * ‖ax‖ ^ 2

/-- **Moving quadratics for transported vectors, lower bound.** In the same situation, with the
lower cosine inequality:
`‖zx + ax - logMap x p‖² + (δ_D - 1) ‖zx + ax‖² - ((ξ - δ_D)/2) (r/(1 - r)) ‖ax‖² ≤
‖zy + ay - logMap y p‖² + (δ_D - 1) ‖zy + ay‖²`. -/
def MovingQuadraticsInexactLower : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineLower M κmax →
    HessianBound M κmin κmax →
    ∀ (x y p : M) (zx ax : T x) (r ξ D : ℝ), r ∈ Set.Ico (0 : ℝ) 1 → logMap x y = r • zx →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) →
      (0 < κmax → D * √κmax < Real.pi) → zeta κmin D ≤ ξ →
        ‖zx + ax - logMap x p‖ ^ 2 + (delta κmax D - 1) * ‖zx + ax‖ ^ 2 -
            (ξ - delta κmax D) / 2 * (r / (1 - r)) * ‖ax‖ ^ 2 ≤
          ‖transport x y zx + logMap y x + transport x y ax - logMap y p‖ ^ 2 +
            (delta κmax D - 1) * ‖transport x y zx + logMap y x + transport x y ax‖ ^ 2

/-- **The transported logarithm is Lipschitz**, for `κmax ≤ 0`: if `D` bounds the distances from
`p` along the geodesic from `x` to `y`, then
`‖transport y x (logMap y p) - logMap x p‖ ≤ ζ_D d(x, y)`. -/
def TransportLogMapLipschitz : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ),
    HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ (x y p : M) (D : ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) →
      ‖transport y x (logMap y p) - logMap x p‖ ≤ zeta κmin D * dist x y

/-- **The transported logarithm is Lipschitz, with the distances at the ends.** For
`κmax ≤ 0`, with the lower cosine inequality and the Hessian bound,
`‖transport y x (logMap y p) - logMap x p‖ ≤ ζ_D d(x, y)` for `D = max (d(x, p)) (d(y, p))`. -/
def TransportLogMapLipschitzHadamard : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ),
    CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ x y p : M, ‖transport y x (logMap y p) - logMap x p‖ ≤
      zeta κmin (max (dist x p) (dist y p)) * dist x y

/-! ### More on the constants and on geodesics -/

/-- **Scaling of `ζ`.** For `c ≥ 1` and `r ≥ 0`, `ζ_{c r} ≤ c ζ_r`; for `κ < 0` and `r > 0`,
`ζ_r < 1 + r √|κ|`. -/
def ZetaScaling : Prop :=
  ∀ κ c r : ℝ, (1 ≤ c → 0 ≤ r → zeta κ (c * r) ≤ c * zeta κ r) ∧
    (κ < 0 → 0 < r → zeta κ r < 1 + r * √(-κ))

/-- **Intermediate distances along a geodesic.** If `d(x, p) ≤ ρ ≤ d(y, p)`, some point of the
geodesic from `x` to `y` has distance `ρ` from `p`. -/
def GeodesicIntermediate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (x y p : M) (ρ : ℝ),
    dist x p ≤ ρ → ρ ≤ dist y p → ∃ s ∈ Set.Icc (0 : ℝ) 1, dist (geodesic x y s) p = ρ

/-- **The quadrilateral inequality**, for `κ ≤ 0`:
`d(a, c)² + d(b, d)² ≤ d(a, b)² + d(b, c)² + d(c, d)² + d(d, a)²`. -/
def QuadrilateralInequality : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ a b c d : M, dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2

/-- **The constants and the curvature bound.** For `r ≥ 0`: `ζ` is decreasing in the lower
curvature bound, and `δ` is decreasing in the upper curvature bound (with `r √κ' < π` if
`κ' > 0`). -/
def ConstantsCurvature : Prop :=
  ∀ κ κ' r : ℝ, κ ≤ κ' → 0 ≤ r →
    zeta κ' r ≤ zeta κ r ∧ ((0 < κ' → r * √κ' < Real.pi) → delta κ' r ≤ delta κ r)

/-- **Weaker curvature bounds.** A geodesic space with curvature in `[κmin, κmax]` has curvature
in every larger interval `[κmin', κmax']`; each of the three comparison inequalities is
monotone in this sense. -/
def CurvatureBoundsMono : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax κmin' κmax' : ℝ),
    κmin' ≤ κmin → κmax ≤ κmax' →
      (CosineUpper M κmin → CosineUpper M κmin') ∧
      (CosineLower M κmax → CosineLower M κmax') ∧
      (HessianBound M κmin κmax → HessianBound M κmin' κmax') ∧
      (CurvatureBounds M κmin κmax → CurvatureBounds M κmin' κmax')

/-! ### Sets and functions -/

/-- **Balls are geodesically convex**, for `κ ≤ 0`. -/
def ClosedBallGConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ (p : M) (r : ℝ), GConvexSet (Metric.closedBall p r)

/-- **The first-order inequality gives convexity along geodesics.** On a geodesically convex
set, a function that satisfies the first-order inequality with modulus `μ` is strongly
geodesically convex with modulus `μ`. -/
def FirstOrderConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (μ : ℝ), GConvexSet X → StronglyGConvexOn X f grad μ →
    StronglyGeodesicallyConvexOn X f μ

/-- **The squared distance is smooth.** Under the upper cosine inequality, `y ↦ d(y, p)² / 2`
with the gradient `-logMap y p` is `ζ_D`-smooth on the ball of radius `D` around `p`. -/
def SqDistSmooth : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (p : M) (D : ℝ), GSmoothOn (Metric.closedBall p D) (fun y => dist y p ^ 2 / 2)
      (fun y => -logMap y p) (zeta κ D)

/-- **The squared distance is strongly convex.** Under the lower cosine inequality,
`y ↦ d(y, p)² / 2` with the gradient `-logMap y p` is strongly convex with modulus `δ_D` on a
set whose geodesics stay within distance `D` of `p`; for `κ ≤ 0` the modulus is `1` on every
set. -/
def SqDistStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ →
    ∀ (p : M) (X : Set M),
      (∀ D : ℝ, (∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) →
        (0 < κ → D * √κ < Real.pi) →
        StronglyGConvexOn X (fun y => dist y p ^ 2 / 2) (fun y => -logMap y p) (delta κ D)) ∧
      (κ ≤ 0 → StronglyGConvexOn X (fun y => dist y p ^ 2 / 2) (fun y => -logMap y p) 1)

/-- **Sums.** The sum of two functions that satisfy the first-order inequalities with moduli `μ`
and `ν` satisfies it with `μ + ν`, and the sum of an `L`-smooth and a `K`-smooth function is
`(L + K)`-smooth; the gradients add. -/
def SumRules : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f g : M → ℝ)
    (gf gg : ∀ x, T x) (a b : ℝ),
    (StronglyGConvexOn X f gf a → StronglyGConvexOn X g gg b →
      StronglyGConvexOn X (fun x => f x + g x) (fun x => gf x + gg x) (a + b)) ∧
    (GSmoothOn X f gf a → GSmoothOn X g gg b →
      GSmoothOn X (fun x => f x + g x) (fun x => gf x + gg x) (a + b))

/-- **Multiples.** For `c ≥ 0`, the function `c f` with the gradient `c • grad` satisfies the
first-order inequality with modulus `c μ` if `f` does with `μ`, and it is `c L`-smooth if `f` is
`L`-smooth. -/
def ScaleRules : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (a c : ℝ), 0 ≤ c →
    (StronglyGConvexOn X f grad a →
      StronglyGConvexOn X (fun x => c * f x) (fun x => c • grad x) (c * a)) ∧
    (GSmoothOn X f grad a → GSmoothOn X (fun x => c * f x) (fun x => c • grad x) (c * a))

/-- **A point with gradient zero.** If `grad xs = 0` at a point `xs ∈ X`, then for `y ∈ X`:
`f(xs) + (μ/2) d(xs, y)² ≤ f(y)` for a strongly convex function, and
`f(y) ≤ f(xs) + (L/2) d(xs, y)²` for a smooth function. -/
def ZeroGradient : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (c : ℝ) (xs y : M), xs ∈ X → y ∈ X → grad xs = 0 →
    (StronglyGConvexOn X f grad c → f xs + c / 2 * dist xs y ^ 2 ≤ f y) ∧
    (GSmoothOn X f grad c → f y ≤ f xs + c / 2 * dist xs y ^ 2)

/-- **Gradient domination.** For a strongly convex function with modulus `μ > 0` and
`x, y ∈ X`, `f(x) - f(y) ≤ ‖grad x‖² / (2μ)`. -/
def GradientDomination : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (μ : ℝ), StronglyGConvexOn X f grad μ → 0 < μ →
    ∀ x ∈ X, ∀ y ∈ X, f x - f y ≤ ‖grad x‖ ^ 2 / (2 * μ)

/-- **First-order optimality.** At a minimizer `xs` of a smooth function over a geodesically
convex set `X`, `⟪grad xs, logMap xs y⟫ ≥ 0` for all `y ∈ X`. -/
def FirstOrderOptimality : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (L : ℝ) (xs : M), GConvexSet X → GSmoothOn X f grad L → xs ∈ X →
    (∀ y ∈ X, f xs ≤ f y) → ∀ y ∈ X, 0 ≤ ⟪grad xs, logMap xs y⟫

/-- **Quadratic growth at a minimizer.** If `f` is strongly geodesically convex with modulus `μ`
on the geodesically convex set `X` and `xs` minimizes `f` over `X`, then
`f(xs) + (μ/2) d(xs, y)² ≤ f(y)` for all `y ∈ X`. -/
def QuadraticGrowth : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ) (μ : ℝ)
    (xs : M), GConvexSet X → StronglyGeodesicallyConvexOn X f μ → xs ∈ X →
    (∀ y ∈ X, f xs ≤ f y) → ∀ y ∈ X, f xs + μ / 2 * dist xs y ^ 2 ≤ f y

/-- **Descent of a gradient step.** If `logMap x x' = -η • grad x` and `f` is `L`-smooth on a
set that contains `x` and `x'`, then `f(x') ≤ f(x) - η (1 - L η / 2) ‖grad x‖²`. -/
def GradientStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (L η : ℝ) (x x' : M), GSmoothOn X f grad L → x ∈ X → x' ∈ X →
    logMap x x' = -(η • grad x) → f x' ≤ f x - η * (1 - L * η / 2) * ‖grad x‖ ^ 2

/-- **Strong monotonicity of the gradient.** For a strongly convex function with modulus `μ`
and `x, y ∈ X`: `μ d(x, y)² ≤ ⟪transport y x (grad y) - grad x, logMap x y⟫`, and therefore
`μ d(x, y) ≤ ‖transport y x (grad y) - grad x‖`. -/
def GradientMonotone : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (μ : ℝ), StronglyGConvexOn X f grad μ → ∀ x ∈ X, ∀ y ∈ X,
      μ * dist x y ^ 2 ≤ ⟪transport y x (grad y) - grad x, logMap x y⟫ ∧
        μ * dist x y ≤ ‖transport y x (grad y) - grad x‖

/-- **A Lipschitz gradient gives smoothness.** On a geodesically convex set, a function that
satisfies the first-order inequality with some modulus `μ`, which may be negative, and whose
gradient is `L`-Lipschitz is `L`-smooth. -/
def LipschitzGradSmooth : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (L μ : ℝ), GConvexSet X → StronglyGConvexOn X f grad μ →
    GLipschitzGradOn X grad L → GSmoothOn X f grad L

/-- **The gradient is determined in the interior.** Let `f` be convex on `X` with the field `g`
and smooth with the field `g'`. If `X` contains points in the direction `g x - g' x` at
arbitrarily small distances from `x ∈ X`, then `g x = g' x`. -/
def GradientUnique : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (g g' : ∀ x, T x) (L : ℝ), GConvexOn X f g → GSmoothOn X f g' L → ∀ x ∈ X,
      (∀ ε > 0, ∃ t ∈ Set.Ioc (0 : ℝ) ε, ∃ y ∈ X, logMap x y = t • (g x - g' x)) →
      g x = g' x

/-- **Jensen's inequality for geodesic averages.** For a geodesically convex function on a
geodesically convex set, positive weights and points `x 0, …, x t` of the set, the geodesic
average `x̄_t` lies in the set and
`(w 0 + … + w t) f(x̄_t) ≤ w 0 f(x 0) + … + w t f(x t)`. -/
def GeodesicAverageJensen : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (w : ℕ → ℝ) (x : ℕ → M), GConvexSet X → GeodesicallyConvexOn X f → (∀ i, 0 < w i) →
    ∀ t : ℕ, (∀ i ≤ t, x i ∈ X) → geodesicAverage w x t ∈ X ∧
      (∑ i ∈ Finset.range (t + 1), w i) * f (geodesicAverage w x t) ≤
        ∑ i ∈ Finset.range (t + 1), w i * f (x i)

/-- **Uniform geodesic averages.** With all weights `1` and points `x 0, …, x t` of the set,
`(t + 1) f(x̄_t) ≤ f(x 0) + … + f(x t)`. -/
def GeodesicAverageUniform : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (x : ℕ → M), GConvexSet X → GeodesicallyConvexOn X f →
    ∀ t : ℕ, (∀ i ≤ t, x i ∈ X) →
      ((t : ℝ) + 1) * f (geodesicAverage (fun _ => 1) x t) ≤
        ∑ i ∈ Finset.range (t + 1), f (x i)

/-! ### Proximal points and projections -/

/-- **A proximal point is not farther than a minimizer.** If `p` is a proximal point of `z` and
`zs ∈ X` has `f(zs) ≤ f(p)`, then `d(p, z) ≤ d(zs, z)`. -/
def ProxFejer : Prop :=
  ∀ {M : Type u} [MetricSpace M] (X : Set M) (f : M → ℝ) (η : ℝ) (z p zs : M), 0 < η →
    IsProximalPoint X f η z p → zs ∈ X → f zs ≤ f p → dist p z ≤ dist zs z

/-- **The optimality condition of the proximal problem.** Under the upper cosine inequality, if
`f` is strongly geodesically convex with modulus `μ` on the geodesically convex set `X` and `p`
is a proximal point of `z`, then `η⁻¹ • logMap p z` is a subgradient of `f` at `p` with modulus
`μ`. -/
def ProxOptimality : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (X : Set M) (f : M → ℝ) (μ η : ℝ) (z p : M), GConvexSet X →
      StronglyGeodesicallyConvexOn X f μ → 0 < η → IsProximalPoint X f η z p →
      IsSubgradientOn X f μ p (η⁻¹ • logMap p z)

/-- **The optimality condition gives a proximal point.** Under the lower cosine inequality, let
`η⁻¹ • logMap p z` be a subgradient of `f` at `p ∈ X`, and let `D` bound the distances from `z`
along the geodesic from `p` to `y ∈ X`. Then
`f(p) + d(p, z)²/(2η) + (δ_D/(2η)) d(p, y)² ≤ f(y) + d(y, z)²/(2η)`. -/
def ProxOfSubgradient : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ →
    ∀ (X : Set M) (f : M → ℝ) (η D : ℝ) (z p y : M), 0 < η →
      IsSubgradientOn X f 0 p (η⁻¹ • logMap p z) → y ∈ X →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic p y t) ≤ D) → (0 < κ → D * √κ < Real.pi) →
      f p + dist p z ^ 2 / (2 * η) + delta κ D / (2 * η) * dist p y ^ 2 ≤
        f y + dist y z ^ 2 / (2 * η)

/-- **The proximal map does not increase distances**, for `κ ≤ 0`: if `η⁻¹ • logMap px x` and
`η⁻¹ • logMap py y` are subgradients of `f` at `px, py ∈ X`, then `d(px, py) ≤ d(x, y)`. -/
def ProxNonexpansive : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (η : ℝ) (x y px py : M), 0 < η → px ∈ X → py ∈ X →
      IsSubgradientOn X f 0 px (η⁻¹ • logMap px x) →
      IsSubgradientOn X f 0 py (η⁻¹ • logMap py y) → dist px py ≤ dist x y

/-- **Proximal points of two points**, for `κmax ≤ 0`: if `f` is geodesically convex on the
geodesically convex set `X`, and `px`, `py` are proximal points of `x`, `y`, then
`d(px, py) ≤ d(x, y)`. -/
def ProxNonexpansivePoints : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (η : ℝ) (x y px py : M), GConvexSet X →
      GeodesicallyConvexOn X f → 0 < η → IsProximalPoint X f η x px →
      IsProximalPoint X f η y py → dist px py ≤ dist x y

/-- **The projection makes an obtuse angle with the set.** Under the upper cosine inequality,
if `p` is a point of the geodesically convex set `X` nearest to `x`, then
`⟪logMap p x, logMap p y⟫ ≤ 0` for all `y ∈ X`. -/
def ProjectionObtuse : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (X : Set M) (x p : M), GConvexSet X → IsProjection X x p →
      ∀ y ∈ X, ⟪logMap p x, logMap p y⟫ ≤ 0

/-- **The projection for `κmax ≤ 0`.** If `p` is a point of the geodesically convex set `X`
nearest to `x`, then `d(p, y)² + d(p, x)² ≤ d(x, y)²` for all `y ∈ X`; in particular
`d(p, y) ≤ d(x, y)`, and `p` is the only nearest point. -/
def ProjectionNonexpansive : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (x p : M), GConvexSet X → IsProjection X x p →
      (∀ y ∈ X, dist p y ^ 2 + dist p x ^ 2 ≤ dist x y ^ 2 ∧ dist p y ≤ dist x y) ∧
        ∀ q, IsProjection X x q → q = p

/-! ### The exponential map -/

/-- **The exponential map.** In a space with an exponential map, `expMap x` is the inverse of
`logMap x`, it maps a vector of length `r` to a point at distance `r`, and the geodesic from `x`
to `y` is `t ↦ expMap x (t • logMap x y)`. -/
def ExpMapSpec : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (x y : M) (w : T x)
    (t : ℝ), logMap x (expMap x w) = w ∧ expMap x (logMap x y) = y ∧
      dist x (expMap x w) = ‖w‖ ∧
        (t ∈ Set.Icc (0 : ℝ) 1 → geodesic x y t = expMap x (t • logMap x y))

/-- **Runs exist.** In a space with an exponential map, for every rule `V` that prescribes the
logarithm of the next point there is a sequence from every starting point with
`logMap (x t) (x (t + 1)) = V t (x t)`. -/
def ExpMapRuns : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T]
    (V : ℕ → ∀ x : M, T x) (x₀ : M),
    ∃ x : ℕ → M, x 0 = x₀ ∧ ∀ t, logMap (x t) (x (t + 1)) = V t (x t)

/-- **The gradient is unique in the interior.** In a space with an exponential map, if `f` is
convex on `X` with the field `g` and smooth with the field `g'`, then `g x = g' x` for every
interior point `x` of `X`. -/
def GradientUniqueInterior : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (X : Set M)
    (f : M → ℝ) (g g' : ∀ x, T x) (L : ℝ), GConvexOn X f g → GSmoothOn X f g' L →
    ∀ x ∈ interior X, g x = g' x

/-- **The transported logarithm is Lipschitz, for any curvature bounds.** If `D` bounds the
distances from `p` along the geodesic from `x` to `y`, with `D √κmax < π` if `κmax > 0`, then
`‖transport y x (logMap y p) - logMap x p‖ ≤ max ζ_D (-δ_D) d(x, y)`. -/
def TransportLogMapLipschitzGeneral : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ),
    HessianBound M κmin κmax →
    ∀ (x y p : M) (D : ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) →
      (0 < κmax → D * √κmax < Real.pi) →
      ‖transport y x (logMap y p) - logMap x p‖ ≤
        max (zeta κmin D) (-delta κmax D) * dist x y

/-! ### Products -/

/-- **The product of two geodesic spaces.** In `GProd M N` the squared distance and the inner
product are the sums over the two components, and the logarithm, the points of geodesics and
the transport are taken in each component. -/
def ProductSpec : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (z w : GProd M N) (a b : ProdTangent T S z) (t : ℝ),
    dist z w ^ 2 = dist z.fst w.fst ^ 2 + dist z.snd w.snd ^ 2 ∧
      ⟪a, b⟫ = ⟪a.fst, b.fst⟫ + ⟪a.snd, b.snd⟫ ∧
      (logMap z w).fst = logMap z.fst w.fst ∧ (logMap z w).snd = logMap z.snd w.snd ∧
      (geodesic z w t).fst = geodesic z.fst w.fst t ∧
      (geodesic z w t).snd = geodesic z.snd w.snd t ∧
      (transport z w a).fst = transport z.fst w.fst a.fst ∧
      (transport z w a).snd = transport z.snd w.snd a.snd

/-- **Curvature bounds of a product.** Each of the three comparison inequalities holds in the
product of two geodesic spaces if it holds in both factors, for the same curvature bounds. -/
def ProductCurvature : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ),
    (CosineUpper M κmin → CosineUpper N κmin → CosineUpper (GProd M N) κmin) ∧
    (CosineLower M κmax → CosineLower N κmax → CosineLower (GProd M N) κmax) ∧
    (HessianBound M κmin κmax → HessianBound N κmin κmax →
      HessianBound (GProd M N) κmin κmax) ∧
    (CurvatureBounds M κmin κmax → CurvatureBounds N κmin κmax →
      CurvatureBounds (GProd M N) κmin κmax)

/-- **Sets and averages in a product.** The product of two geodesically convex sets is
geodesically convex, and the components of a geodesic average in the product are the geodesic
averages of the components. -/
def ProductSets : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (X : Set M) (Y : Set N) (w : ℕ → ℝ) (z : ℕ → GProd M N) (t : ℕ),
    (GConvexSet X → GConvexSet Y → GConvexSet (prodSet X Y)) ∧
      (geodesicAverage w z t).fst = geodesicAverage w (fun i => (z i).fst) t ∧
      (geodesicAverage w z t).snd = geodesicAverage w (fun i => (z i).snd) t

/-! ### Saddle functions -/

/-- **Saddle points and `ε`-saddle points.** A saddle point is exactly a `0`-saddle point. -/
def SaddlePointIff : Prop :=
  ∀ {M : Type u} {N : Type u'} (X : Set M) (Y : Set N) (f : M → N → ℝ) (xs : M) (ys : N),
    IsSaddlePointOn X Y f xs ys ↔ IsApproxSaddlePointOn X Y f 0 xs ys

/-- **The gap inequality.** For a saddle subgradient `w` with modulus `μ` at `z` and a point `c`
of `X × Y`: `f(z.fst, c.snd) - f(c.fst, z.snd) + (μ/2) d(z, c)² ≤ ⟪-w, logMap z c⟫`. -/
def SaddleGap : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (X : Set M) (Y : Set N) (f : M → N → ℝ) (μ : ℝ) (z c : GProd M N)
    (w : ProdTangent T S z), IsSaddleSubgradientOn X Y f μ z w → c ∈ prodSet X Y →
      f z.fst c.snd - f c.fst z.snd + μ / 2 * dist z c ^ 2 ≤ ⟪-w, logMap z c⟫

/-- **A saddle proximal point is not farther than a saddle point.** If `p` is a saddle proximal
point of `z` and `zs` is a saddle point of `f` on `X × Y`, then `d(p, z) ≤ d(zs, z)`. -/
def SaddleProxFejer : Prop :=
  ∀ {M : Type u} [MetricSpace M] {N : Type u'} [MetricSpace N] (X : Set M) (Y : Set N)
    (f : M → N → ℝ) (η : ℝ) (z p zs : GProd M N), 0 < η → IsSaddleProximalPoint X Y f η z p →
    IsSaddlePointOn X Y f zs.fst zs.snd → dist p z ≤ dist zs z

/-- **The optimality condition of a saddle proximal point.** Under the upper cosine inequality
in both factors, let `f` be convex-concave on the product of the geodesically convex sets `X`
and `Y`, and let `p` be a saddle proximal point of `z`. Then `η⁻¹ • logMap p z` is a saddle
subgradient at `p`, and `⟪logMap p z, logMap p zs⟫ ≤ 0` for every saddle point `zs`. -/
def SaddleProxOptimality : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κ κ' : ℝ), CosineUpper M κ → CosineUpper N κ' →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (η : ℝ) (z p : GProd M N), GConvexSet X →
      GConvexSet Y → ConvexConcaveOn X Y f → 0 < η → IsSaddleProximalPoint X Y f η z p →
      IsSaddleSubgradientOn X Y f 0 p (η⁻¹ • logMap p z) ∧
        ∀ zs : GProd M N, IsSaddlePointOn X Y f zs.fst zs.snd →
          ⟪logMap p z, logMap p zs⟫ ≤ 0

/-- **Jensen's inequality for geodesic averages in two variables.** For a convex-concave
function on the product of two geodesically convex sets, points `z 0, …, z t` of `X × Y` and a
point `c` of `X × Y`, the uniform geodesic average `z̄` lies in `X × Y` and
`(t + 1) (f(z̄.fst, c.snd) - f(c.fst, z̄.snd)) ≤
Σ_{i ≤ t} (f((z i).fst, c.snd) - f(c.fst, (z i).snd))`. -/
def SaddleJensen : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (X : Set M) (Y : Set N) (f : M → N → ℝ) (z : ℕ → GProd M N)
    (c : GProd M N) (t : ℕ), GConvexSet X → GConvexSet Y → ConvexConcaveOn X Y f →
      (∀ i ≤ t, z i ∈ prodSet X Y) → c ∈ prodSet X Y →
      geodesicAverage (fun _ => (1 : ℝ)) z t ∈ prodSet X Y ∧
        ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) z t).fst c.snd -
            f c.fst (geodesicAverage (fun _ => 1) z t).snd) ≤
          ∑ i ∈ Finset.range (t + 1), (f (z i).fst c.snd - f c.fst (z i).snd)

/-! ### Two bounds for sequences -/

/-- **A product bound.** For `c > 1`,
`∏_{t ≤ T} 1 / (1 - (t + c)⁻²) = c (c + T) / ((c - 1) (c + T + 1)) ≤ c / (c - 1)`. -/
def ProductBound : Prop :=
  ∀ (c : ℝ) (T : ℕ), 1 < c →
    ∏ t ∈ Finset.range (T + 1), (1 - (((t : ℝ) + c) ^ 2)⁻¹)⁻¹ =
        c * (c + T) / ((c - 1) * (c + T + 1)) ∧
      ∏ t ∈ Finset.range (T + 1), (1 - (((t : ℝ) + c) ^ 2)⁻¹)⁻¹ ≤ c / (c - 1)

/-- **A sum bound.** `∑_{t < T} (t + 2)⁻² ≤ 1`. -/
def SumBound : Prop :=
  ∀ T : ℕ, ∑ t ∈ Finset.range T, (((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1

end Lemmata.Riemannian
