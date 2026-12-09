module

public import Lemmata.Riemannian.Defs.Comparison
public import Lemmata.Riemannian.Defs.Euclidean

@[expose] public section

/-!
# The results of the core, as statements without proofs

One proposition per result, about the objects of `Defs/`. `Main.lean` proves them; nothing here
depends on a proof.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v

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

end Lemmata.Riemannian
